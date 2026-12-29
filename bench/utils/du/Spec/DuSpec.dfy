include "DuSchema.dfy"
include "../../../core/CliText.dfy"
include "../../../core/Emission.dfy"
include "../../../core/Decimal.dfy"
include "../../../core/Sequences.dfy"

module DuSpec {
  import BenchIO
  import C = IOContract
  import CliText
  import Decimal
  import Sequences
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened Emission
  import opened DuSchema

  const HelpText: string := @"Usage: du [OPTION]... [FILE]...
  or:  du [OPTION]... --files0-from=F
Summarize device usage of the set of FILEs, recursively for directories.

Mandatory arguments to long options are mandatory for short options too.
  -0, --null
         end each output line with NUL, not newline
  -a, --all
         write counts for all files, not just directories
  -A, --apparent-size
         print apparent sizes rather than device usage;
         although the apparent size is usually smaller, it may be
         larger due to holes in ('sparse') files,
         internal fragmentation, indirect blocks, etc.
  -B, --block-size=SIZE
         scale sizes by SIZE before printing them; See SIZE format below;
         E.g., '-BM' prints sizes in units of 1,048,576 bytes
  -b, --bytes
         equivalent to '--apparent-size --block-size=1'
  -c, --total
         produce a grand total
  -D, --dereference-args
         dereference only symlinks that are listed on the command line
  -d, --max-depth=N
         print the total for a directory (or file, with --all)
         only if it is N or fewer levels below the command
         line argument;  --max-depth=0 is the same as --summarize
      --files0-from=F
         summarize device usage of the NUL-terminated file names
         specified in file F;  if F is -, read names from standard input
  -H
         equivalent to --dereference-args (-D)
  -h, --human-readable
         print sizes in human readable format (e.g., 1K 234M 2G)
      --inodes
         list inode usage information instead of block usage
  -k
         like --block-size=1K
  -L, --dereference
         dereference all symbolic links
  -l, --count-links
         count sizes many times if hard linked
  -m
         like --block-size=1M
  -P, --no-dereference
         don't follow any symbolic links (this is the default)
  -S, --separate-dirs
         for directories do not include size of subdirectories
      --si
         like -h, but use powers of 1000 not 1024
  -s, --summarize
         display only a total for each argument
  -t, --threshold=SIZE
         exclude entries smaller than SIZE if positive,
         or entries greater than SIZE if negative
      --time
         show time of the last modification of any file in the directory,
         or any of its subdirectories
      --time=WORD
         show time as WORD instead of modification time:
         atime, access, use, ctime or status
      --time-style=STYLE
         time/date format with --time; see TIME_STYLE below
  -X, --exclude-from=FILE
         exclude files that match any pattern in FILE
      --exclude=PATTERN
         exclude files that match PATTERN
  -x, --one-file-system
         skip directories on different file systems
      --help
         display this help and exit
      --version
         output version information and exit

Display values are in units of the first available SIZE from --block-size,
and the DU_BLOCK_SIZE, BLOCK_SIZE and BLOCKSIZE environment variables.
Otherwise, units default to 1024 bytes (or 512 if POSIXLY_CORRECT is set).

The SIZE argument is an integer and optional unit (example: 10K is 10*1024).
Units are K,M,G,T,P,E,Z,Y,R,Q (powers of 1024) or KB,MB,... (powers of 1000).
Binary prefixes can be used, too: KiB=K, MiB=M, and so on.

The --time-style STYLE argument can be full-iso, long-iso, iso, or +FORMAT.
FORMAT is interpreted like in date(1).
Also the TIME_STYLE environment variable sets the default style to use.

Report bugs to: bug-coreutils@gnu.org
GNU coreutils home page: <https://www.gnu.org/software/coreutils/>
General help using GNU software: <https://www.gnu.org/gethelp/>
Report any translation bugs to <https://translationproject.org/team/>
Full documentation <https://www.gnu.org/software/coreutils/du>
or available locally via: info '(coreutils) du invocation'
"

  const VersionText: string := @"du (GNU coreutils) 9.10.13-2cf49
Copyright (C) 2026 Free Software Foundation, Inc.
License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.
This is free software: you are free to change and redistribute it.
There is NO WARRANTY, to the extent permitted by law.

Written by Torbjorn Granlund, David MacKenzie, Paul Eggert,
and Jim Meyering.
"

  const OnWriteError := OutputFailure("du: write error", 1, AtOnce)

  // ---- SIZE of --block-size, as gnulib human_options and xstrtoumax read it

  // How GNU takes a SIZE.
  datatype SizeReading =
    | NotASize    // refused: neither a number nor a suffix, or the size 0
    | BadSuffix   // refused: something follows that is not a suffix
    | TooLarge    // refused: 2^64 bytes or more
    | ByteUnit    // sizes are printed in bytes
    | OtherUnit   // sizes are scaled, rounded up or written with a unit

  predicate Refusal(reading: SizeReading)
  {
    reading.NotASize? || reading.BadSuffix? || reading.TooLarge?
  }

  const Limit: nat := 0x1_0000_0000_0000_0000

  // What isspace accepts.
  const Blanks: string := " \t\n\U{B}\U{C}\r"
  const HexDigits: string := "0123456789abcdefABCDEF"

  // As many characters of `digits` as `text` has from `from` on end at `to`.
  ghost predicate Run(text: string, from: nat, to: nat, digits: string)
  {
    from <= to <= |text| && (forall i | from <= i < to :: text[i] in digits) &&
    (to < |text| ==> text[to] !in digits)
  }

  // The base of a number, the digits of that base and where its digits start.
  datatype Radix = Radix(base: nat, digits: string, start: nat)

  // The radix of a number at `at`. "0x" and "0b" count only before a digit of their base.
  function RadixAt(text: string, at: nat): (radix: Radix)
    requires at < |text|
    ensures at <= radix.start <= |text| && 0 < radix.base
  {
    if at + 2 < |text| && text[at] == '0' && text[at + 1] in "xX" && text[at + 2] in HexDigits then
      Radix(16, HexDigits, at + 2)
    else if at + 2 < |text| && text[at] == '0' && text[at + 1] in "bB" && text[at + 2] in "01" then
      Radix(2, "01", at + 2)
    else if text[at] == '0' then Radix(8, "01234567", at)
    else Radix(10, "0123456789", at)
  }

  function DigitValue(digit: char): nat
  {
    if '0' <= digit <= '9' then digit as int - '0' as int
    else if 'a' <= digit <= 'f' then digit as int - 'a' as int + 10
    else if 'A' <= digit <= 'F' then digit as int - 'A' as int + 10
    else 0
  }

  // The value of a numeral.
  function ValueOf(digits: string, base: nat): nat
  {
    if digits == "" then 0
    else ValueOf(digits[..|digits| - 1], base) * base + DigitValue(digits[|digits| - 1])
  }

  // The number at the start of a text and what follows it.
  datatype Lead = NoNumber | Number(value: nat, rest: string)

  // The number whose first digit is at `at`.
  ghost predicate NumberAt(text: string, at: nat, lead: Lead)
    requires at < |text|
  {
    var radix := RadixAt(text, at);
    exists end: nat {:trigger Run(text, radix.start, end, radix.digits)} ::
      Run(text, radix.start, end, radix.digits) &&
      lead == Number(ValueOf(text[radix.start..end], radix.base), text[end..])
  }

  // Blanks and one '+' may stand before the digits. A text without a digit that starts with a suffix letter
  // stands for 1 of that unit.
  ghost predicate LeadingNumber(text: string, lead: Lead)
  {
    exists blank: nat {:trigger Run(text, 0, blank, Blanks)} ::
      Run(text, 0, blank, Blanks) &&
      var at := if blank < |text| && text[blank] == '+' then blank + 1 else blank;
      if at < |text| && text[at] in "0123456789" then NumberAt(text, at, lead)
      else if text != "" && text[0] in "eEgGkKmMpPtTyYzZ" then lead == Number(1, text)
      else lead == NoNumber
  }

  // The power of the unit that a suffix letter stands for, 0 for any other character.
  function Power(letter: char): nat
  {
    if letter in "kK" then 1
    else if letter in "mM" then 2
    else if letter in "gG" then 3
    else if letter in "tT" then 4
    else if letter == 'P' then 5
    else if letter == 'E' then 6
    else if letter == 'Z' then 7
    else if letter == 'Y' then 8
    else 0
  }

  function Pow(base: nat, exponent: nat): nat
  {
    if exponent == 0 then 1 else base * Pow(base, exponent - 1)
  }

  // How much of `rest`, which starts with a suffix letter, is the suffix: "iB" after the letter keeps the
  // unit of 1024, "B" and "D" make it 1000.
  function SuffixLength(rest: string): nat
  {
    if |rest| >= 3 && rest[1] == 'i' && rest[2] == 'B' then 3
    else if |rest| >= 2 && rest[1] in "BD" then 2
    else 1
  }

  // The size 0 is refused first, then text after the size.
  function Judge(size: nat, trailing: bool): SizeReading
  {
    if size == 0 then NotASize
    else if trailing then BadSuffix
    else if size >= Limit then TooLarge
    else if size == 1 then ByteUnit
    else OtherUnit
  }

  // The size that a number and what follows it stand for.
  function Verdict(value: nat, rest: string): SizeReading
  {
    if rest == "" then Judge(value, false)
    else if Power(rest[0]) == 0 then Judge(value, true)
    else
      var unit: nat := if SuffixLength(rest) == 2 then 1000 else 1024;
      Judge(value * Pow(unit, Power(rest[0])), SuffixLength(rest) < |rest|)
  }

  // GNU takes `text`, after one leading quote, as "human-readable" or "si", which may be shortened, or else as
  // a number with an optional suffix.
  ghost predicate SizeOf(text: string, reading: SizeReading)
  {
    var size := if text != "" && text[0] == '\'' then text[1..] else text;
    if size != "" && (size <= "human-readable" || size <= "si") then reading == OtherUnit
    else
      exists lead: Lead ::
        LeadingNumber(size, lead) &&
        reading == match lead case NoNumber => NotASize case Number(value, rest) => Verdict(value, rest)
  }

  function SizeErrorText(reading: SizeReading, option: string, size: string): Bytes
    requires Refusal(reading)
  {
    match reading
    case NotASize => Utf8.Encode("du: invalid " + option + " argument '" + size + "'\n")
    case BadSuffix => Utf8.Encode("du: invalid suffix in " + option + " argument '" + size + "'\n")
    case TooLarge => Utf8.Encode("du: " + option + " argument '" + size + "' too large\n")
  }

  // ---- The command line

  ghost predicate Refused(given: Given)
  {
    given.SizeGiven? && exists reading: SizeReading :: SizeOf(given.size, reading) && Refusal(reading)
  }

  // The last --bytes or --block-size asks for sizes in bytes.
  ghost predicate InBytes(given: seq<Given>)
  {
    exists last: nat ::
      last < |given| && !given[last].BadOption? && (forall i | last < i < |given| :: given[i].BadOption?) &&
      (given[last].BytesGiven? || SizeOf(given[last].size, ByteUnit))
  }

  // The lines of the command-line errors, one after another.
  function ErrorLines(given: seq<Given>): Bytes
  {
    Sequences.Concat<RawByte>(
      seq<Bytes>(|given|, i requires 0 <= i < |given| =>
        if given[i].BadOption? then CliText.OptionErrorText("du", given[i].error) else []))
  }

  // ---- One FILE

  // du drops all but one of the slashes that end a FILE, except in "//".
  ghost predicate Named(operand: string, name: string)
  {
    if operand == "//" then name == operand
    else
      exists cut: nat ::
        cut <= |operand| && (forall i | cut <= i < |operand| :: operand[i] == '/') &&
        (cut == 0 || operand[cut - 1] != '/') &&
        name == operand[..cut] + (if cut < |operand| then "/" else "")
  }

  // The answer of some status call on `path` in the file system `fs`, which does not follow a final symbolic
  // link.
  ghost predicate StatusOf(
    observations: StatusTimeObservations, failures: NativeFailureRequest -> int, fs: FileSystem,
    path: Path, answer: IOResult<FileStatus>)
  {
    exists ordinal: nat, next: nat ::
      C.GetFileStatusSpec(observations, failures, ordinal, next, fs, path, false,
                          answer.Ok?, C.ResultValue(answer, DEFAULT_FILE_STATUS), C.ResultErrno(answer))
  }

  // Only regular files and symbolic links have an apparent size.
  function ApparentSize(status: FileStatus): nat
  {
    if status.kind.RegularKind? || status.kind.SymlinkKind? then status.storage.size else 0
  }

  // GNU counts a file once: an earlier FILE was this file, by the same or another name.
  predicate CountedBefore(operands: seq<string>, answers: seq<IOResult<FileStatus>>, i: nat)
    requires i < |answers| <= |operands|
  {
    answers[i].Ok? &&
    exists j | 0 <= j < i :: operands[j] != "" && answers[j].Ok? && answers[j].v.hostKey == answers[i].v.hostKey
  }

  function CannotText(quoted: Bytes, reason: string): Bytes
  {
    "du: cannot access " + quoted + ": " + Utf8.Encode(reason) + "\n"
  }

  // The one write that a FILE causes: its line, a diagnostic, or nothing for a file that was counted. A
  // directory is left out of the benchmark.
  ghost function FilePart(operand: string, name: string, answer: IOResult<FileStatus>, counted: bool): Part
  {
    if operand == "" then Diag("du: invalid zero-length file name\n")
    else
      match answer
      case Err(_) =>
        Diag(CannotText(C.QuoteafPathResult(name), C.CLocaleErrnoTextResult(C.ResultErrno(answer))))
      case Ok(status) =>
        if status.kind.DirectoryKind? then
          Diag(CliText.NotSupportedText("du", "directory " + C.QuoteafPathResult(name)))
        else if counted then Out([])
        else Out(Utf8.Encode(Decimal.NatText(ApparentSize(status)) + "\t" + name + "\n"))
  }

  // The FILE at `i`, the name under which du looks at it, the answer about it and the write that it causes.
  ghost predicate FileListed(
    operands: seq<string>, names: seq<string>, answers: seq<IOResult<FileStatus>>, i: nat,
    observations: StatusTimeObservations, failures: NativeFailureRequest -> int, fs: FileSystem, part: Part)
    requires i < |answers| <= |operands| && |names| == |answers|
  {
    Named(operands[i], names[i]) &&
    (operands[i] != "" ==> StatusOf(observations, failures, fs, names[i], answers[i])) &&
    part == FilePart(operands[i], names[i], answers[i], CountedBefore(operands, answers, i))
  }

  // Every FILE causes one write, in the order of the command line. A diagnostic sets the exit status 1.
  ghost predicate Listed(
    operands: seq<string>, observations: StatusTimeObservations, failures: NativeFailureRequest -> int,
    fs: FileSystem, report: Report)
  {
    exists names: seq<string>, answers: seq<IOResult<FileStatus>> ::
      |names| == |answers| == |report.parts| == |operands| &&
      (forall i | 0 <= i < |operands| ::
         FileListed(operands, names, answers, i, observations, failures, fs, report.parts[i])) &&
      report.exit == (if exists i | 0 <= i < |report.parts| :: report.parts[i].Diag? then 1 else 0)
  }

  // ---- The run

  // The first refused SIZE ends the run where it stands. Else --help or --version prints its text, after the
  // errors that were read before it. Else any error ends the run, and only sizes in bytes are supported.
  twostate predicate PreparedSpec(raw: DuCmdRaw, io: BenchIO.IO, report: Report)
    reads io.statusObservationsRegion
  {
    if exists i | 0 <= i < |raw.given| :: Refused(raw.given[i]) then
      exists stop: nat, reading: SizeReading ::
        stop < |raw.given| && (forall i | 0 <= i < stop :: !Refused(raw.given[i])) &&
        raw.given[stop].SizeGiven? && SizeOf(raw.given[stop].size, reading) && Refusal(reading) &&
        report == Rejected(
          ErrorLines(raw.given[..stop]) +
          SizeErrorText(reading, raw.given[stop].option, raw.given[stop].size), 1)
    else
      var errors := ErrorLines(raw.given);
      match raw.mode
      case ModeHelp => report == Report([Diag(errors), Out(Utf8.Encode(HelpText))], 0)
      case ModeVersion => report == Report([Diag(errors), Out(Utf8.Encode(VersionText))], 0)
      case ModeRun =>
        if errors != [] then report == Rejected(errors + CliText.TryHelpText("du"), 1)
        else if !raw.apparentSize then
          report == Rejected(CliText.NotSupportedText("du", "disk usage without '--bytes'"), 1)
        else if !InBytes(raw.given) then
          report == Rejected(CliText.NotSupportedText("du", "a unit other than one byte"), 1)
        else
          Listed(if raw.operands == [] then ["."] else raw.operands, io.statusObservations(),
                 old(io.trustedNativeFailures()), old(io.fs()), report)
  }

  twostate predicate Spec(raw: DuCmdRaw, io: BenchIO.IO, exit: int)
    reads io.statusObservationsRegion, io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  }
}
