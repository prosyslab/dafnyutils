include "LsSchema.dfy"
include "LsTime.dfy"
include "../../../core/CliText.dfy"
include "../../../core/Emission.dfy"
include "../../../core/Sequences.dfy"
include "../../../core/StringEscaping.dfy"

module LsSpec {
  import BenchIO
  import C = IOContract
  import Errno = Errnos
  import CliText
  import CliTypes
  import Decimal
  import Sequences
  import Utf8 = Utf8Semantics
  import Quote = StringEscaping
  import opened BenchWorld
  import opened Emission
  import opened LsSchema
  import opened LsTime

  const HelpText: string := @"Usage: ls [OPTION]... [FILE]...
List information about the FILEs (the current directory by default).
Sort entries alphabetically if none of -cftuvSUX nor --sort is specified.

Mandatory arguments to long options are mandatory for short options too.
  -a, --all
         do not ignore entries starting with .
  -A, --almost-all
         do not list implied . and ..
      --author
         with -l, print the author of each file
  -b, --escape
         print C-style escapes for nongraphic characters
      --block-size=SIZE
         with -l, scale sizes by SIZE when printing them;
         e.g., '--block-size=M'; see SIZE format below
  -B, --ignore-backups
         do not list implied entries ending with ~
  -c
         with -lt: sort by, and show, ctime
           (time of last change of file status information);
         with -l: show ctime and sort by name;
         otherwise: sort by ctime, newest first
  -C
         list entries by columns
      --color[=WHEN]
         color the output WHEN; more info below
  -d, --directory
         list directories themselves, not their contents
  -D, --dired
         generate output designed for Emacs' dired mode
  -f
         same as -a -U
  -F, --classify[=WHEN]
         append indicator (one of */=>@|) to entries WHEN
      --file-type
         like -F, except do not append '*'
      --format=WORD
         across,horizontal (-x), commas (-m), long (-l),
         single-column (-1), verbose (-l), vertical (-C)
      --full-time
         like -l --time-style=full-iso
  -g
         like -l, but do not list owner
      --group-directories-first
         group directories before files
  -G, --no-group
         in a long listing, don't print group names
  -h, --human-readable
         with -l and -s, print sizes like 1K 234M 2G etc.
      --si
         likewise, but use powers of 1000 not 1024
  -H, --dereference-command-line
         follow symbolic links listed on the command line
      --dereference-command-line-symlink-to-dir
         follow each command line symbolic link that points to a directory
      --hide=PATTERN
         do not list implied entries matching shell PATTERN
         (overridden by -a or -A)
      --hyperlink[=WHEN]
         hyperlink file names WHEN
      --indicator-style=WORD
         append indicator with style WORD to entry names:
           none (default), slash (-p), file-type (--file-type), classify (-F)
  -i, --inode
         print the index number of each file
  -I, --ignore=PATTERN
         do not list implied entries matching shell PATTERN
  -k, --kibibytes
         default to 1024-byte blocks for file system usage;
         used only with -s and per directory totals
  -l
         use a long listing format
  -L, --dereference
         when showing file information for a symbolic link,
         show information for the file the link references
         rather than for the link itself
  -m
         fill width with a comma separated list of entries
  -n, --numeric-uid-gid
         like -l, but list numeric user and group IDs
  -N, --literal
         print entry names without quoting
  -o
         like -l, but do not list group information
  -p, --indicator-style=slash
         append / indicator to directories
  -q, --hide-control-chars
         print ? instead of nongraphic characters
      --show-control-chars
         show nongraphic characters as-is;
         the default, unless program is 'ls' and output is a terminal
  -Q, --quote-name
         enclose entry names in double quotes
      --quoting-style=WORD
         use quoting style WORD for entry names:
           literal, locale, shell, shell-always,
           shell-escape, shell-escape-always, c, escape
         (overrides QUOTING_STYLE environment variable)
  -r, --reverse
         reverse order while sorting
  -R, --recursive
         list subdirectories recursively
  -s, --size
         print the allocated size of each file, in blocks
  -S
         sort by file size, largest first
      --sort=WORD
         change default 'name' sort to WORD:
           none (-U), size (-S), time (-t),
           version (-v), extension (-X), name, width
      --time=WORD
         select which timestamp used to display or sort;
           access time (-u): atime, access, use;
           metadata change time (-c): ctime, status;
           modified time (default): mtime, modification;
           birth time: birth, creation;
         with -l, WORD determines which time to show;
         with --sort=time, sort by WORD (newest first)
      --time-style=TIME_STYLE
         time/date format with -l; see TIME_STYLE below
  -t
         sort by time, newest first; see --time
  -T, --tabsize=COLS
         assume tab stops at each COLS instead of 8
  -u
         with -lt: sort by, and show, access time;
         with -l: show access time and sort by name;
         otherwise: sort by access time, newest first
  -U
         do not sort directory entries
  -v
         natural sort of (version) numbers within text
  -w, --width=COLS
         set output width to COLS.  0 means no limit
  -x
         list entries by lines instead of by columns
  -X
         sort alphabetically by entry extension
  -Z, --context
         print any security context of each file
      --zero
         end each output line with NUL, not newline
  -1
         list one file per line
      --help
         display this help and exit
      --version
         output version information and exit

The SIZE argument is an integer and optional unit (example: 10K is 10*1024).
Units are K,M,G,T,P,E,Z,Y,R,Q (powers of 1024) or KB,MB,... (powers of 1000).
Binary prefixes can be used, too: KiB=K, MiB=M, and so on.

The TIME_STYLE argument can be full-iso, long-iso, iso, locale, or +FORMAT.
FORMAT is interpreted like in date(1).  If FORMAT is FORMAT1<newline>FORMAT2,
then FORMAT1 applies to non-recent files and FORMAT2 to recent files.
TIME_STYLE prefixed with 'posix-' takes effect only outside the POSIX locale.
Also the TIME_STYLE environment variable sets the default style to use.

The WHEN argument defaults to 'always' and can also be 'auto' or 'never'.

Using color to distinguish file types is disabled both by default and
with --color=never.  With --color=auto, ls emits color codes only when
standard output is connected to a terminal.  The LS_COLORS environment
variable can change the settings.  Use the dircolors(1) command to set it.

Exit status:
 0  if OK,
 1  if minor problems (e.g., cannot access subdirectory),
 2  if serious trouble (e.g., cannot access command-line argument).

Report bugs to: bug-coreutils@gnu.org
GNU coreutils home page: <https://www.gnu.org/software/coreutils/>
General help using GNU software: <https://www.gnu.org/gethelp/>
Report any translation bugs to <https://translationproject.org/team/>
Full documentation <https://www.gnu.org/software/coreutils/ls>
or available locally via: info '(coreutils) ls invocation'
"

  const VersionText: string := @"ls (GNU coreutils) 9.10.13-2cf49
Copyright (C) 2026 Free Software Foundation, Inc.
License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.
This is free software: you are free to change and redistribute it.
There is NO WARRANTY, to the extent permitted by law.

Written by Richard M. Stallman and David MacKenzie.
"

  const OnWriteError := OutputFailure("ls: write error", 2, AtExit)

  // ---- SIZE, as gnulib human_options and xstrtoumax read it for --block-size and LS_BLOCK_SIZE

  datatype Fault = NotASize | BadSuffix | TooLarge

  // How GNU takes a SIZE: blocks of `block` bytes, printed with `unit` after each number; sizes scaled
  // for reading by people; or refused. `kept` is what GNU keeps of a refused SIZE from the environment.
  datatype SizeReading = Scale(block: nat, unit: string) | HumanReadable | Unusable(fault: Fault, kept: nat)

  const Limit: nat := 0x1_0000_0000_0000_0000

  // What isspace accepts.
  const Blanks: string := " \t\n\U{B}\U{C}\r"
  const HexDigits: string := "0123456789abcdefABCDEF"
  const SuffixLetters: string := "eEgGkKmMpPtTyYzZ"

  // As many characters of `digits` as `text` has from `from` on end at `to`.
  ghost predicate MaximalRun(text: string, from: nat, to: nat, digits: string)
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
    exists end: nat {:trigger MaximalRun(text, radix.start, end, radix.digits)} ::
      MaximalRun(text, radix.start, end, radix.digits) &&
      lead == Number(ValueOf(text[radix.start..end], radix.base), text[end..])
  }

  // Blanks and one '+' may stand before the digits. A text without a digit that starts with a suffix letter
  // stands for 1 of that unit.
  ghost predicate LeadingNumber(text: string, lead: Lead)
  {
    exists blank: nat {:trigger MaximalRun(text, 0, blank, Blanks)} ::
      MaximalRun(text, 0, blank, Blanks) &&
      var at := if blank < |text| && text[blank] == '+' then blank + 1 else blank;
      if at < |text| && text[at] in "0123456789" then NumberAt(text, at, lead)
      else if text != "" && text[0] in SuffixLetters then lead == Number(1, text)
      else lead == NoNumber
  }

  // The power of the unit that a suffix letter stands for, 0 for any other character.
  function Power(letter: char): (power: nat)
    ensures power <= 8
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

  // The unit that GNU prints after each size if SIZE has no number, as "K", "kB" or "KiB".
  function UnitText(size: string): string
  {
    if size == "" || Power(size[0]) == 0 then ""
    else
      var letter := "KMGTPEZY"[Power(size[0]) - 1];
      if |size| >= 3 && size[1] == 'i' && size[2] == 'B' then [letter, 'i', 'B']
      else if |size| >= 2 && size[1] == 'B' then (if letter == 'K' then "kB" else [letter, 'B'])
      else [letter]
  }

  function Judge(size: nat, trailing: bool, unit: string): SizeReading
  {
    var kept := if size < Limit then size else Limit - 1;
    if size == 0 then Unusable(NotASize, 0)
    else if trailing then Unusable(BadSuffix, kept)
    else if size >= Limit then Unusable(TooLarge, kept)
    else Scale(size, unit)
  }

  // The size that a number and what follows it stand for.
  function Verdict(value: nat, rest: string, unit: string): SizeReading
  {
    if rest == "" then Judge(value, false, unit)
    else if Power(rest[0]) == 0 then Judge(value, true, unit)
    else
      var base: nat := if SuffixLength(rest) == 2 then 1000 else 1024;
      Judge(value * Pow(base, Power(rest[0])), SuffixLength(rest) < |rest|, unit)
  }

  // GNU takes `text`, after one leading quote, as "human-readable" or "si", which may be shortened, or else as
  // a number with an optional suffix.
  ghost predicate SizeOf(text: string, reading: SizeReading)
  {
    var size := if text != "" && text[0] == '\'' then text[1..] else text;
    if size != "" && (size <= "human-readable" || size <= "si") then reading == HumanReadable
    else
      exists lead: Lead ::
        LeadingNumber(size, lead) &&
        reading ==
        match lead case NoNumber => Unusable(NotASize, 0) case Number(value, rest) => Verdict(value, rest, UnitText(size))
  }

  // ---- What ends the run while the options are read

  const TimeWords: seq<(string, TimeField)> :=
    [("atime", Accessed), ("access", Accessed), ("use", Accessed), ("ctime", Changed), ("status", Changed),
     ("mtime", Modified), ("modification", Modified), ("birth", Born), ("creation", Born)]

  ghost predicate Refused(given: Given)
  {
    match given
    case SizeGiven(size) => exists reading: SizeReading :: SizeOf(size, reading) && reading.Unusable?
    case WordGiven(word) => !CliText.MatchWord(word, TimeWords).WordMatched?
    case LetterGiven(_) => false
  }

  function SizeErrorText(fault: Fault, size: string): Bytes
  {
    match fault
    case NotASize => Utf8.Encode("ls: invalid --block-size argument '" + size + "'\n")
    case BadSuffix => Utf8.Encode("ls: invalid suffix in --block-size argument '" + size + "'\n")
    case TooLarge => Utf8.Encode("ls: --block-size argument '" + size + "' too large\n")
  }

  // The report of the refused value that GNU meets first.
  ghost predicate Refusal(given: Given, report: Report)
  {
    match given
    case SizeGiven(size) =>
      exists reading: SizeReading ::
        SizeOf(size, reading) && reading.Unusable? && report == Rejected(SizeErrorText(reading.fault, size), 2)
    case WordGiven(word) => report == Rejected(CliText.InvalidWordText("ls", "--time", word, TimeWords), 1)
    case LetterGiven(_) => false
  }

  // ---- The settings of a run

  datatype SortKey = NameKey | SizeKey | TimeKey

  // Which symbolic links ls follows: none, those of the operands, those of operands that name directories,
  // or every one.
  datatype Follow = FollowNone | FollowOperands | FollowDirectoryOperands | FollowEvery

  // Blocks of `block` bytes, with `unit` after each number.
  datatype Units = Units(block: nat, unit: string)

  datatype Settings = Settings(
    hidden: Hidden, long: bool, blocks: bool, key: SortKey, reverse: bool, field: TimeField, follow: Follow,
    recursive: bool, headers: bool, units: Units, fileUnits: Units, time: TimeForm, now: int)

  function FieldOf(given: Given): TimeField
    requires !given.SizeGiven?
  {
    match given
    case LetterGiven(field) => field
    case WordGiven(word) =>
      var found := CliText.MatchWord(word, TimeWords);
      if found.WordMatched? then found.meaning else Modified
  }

  // The last -u, -c or --time chooses the time; without one it is the modification time.
  ghost predicate ChosenField(givens: seq<Given>, explicit: bool, field: TimeField)
  {
    if !explicit then field == Modified && forall i | 0 <= i < |givens| :: givens[i].SizeGiven?
    else
      exists last: nat ::
        last < |givens| && !givens[last].SizeGiven? && (forall i | last < i < |givens| :: givens[i].SizeGiven?) &&
        field == FieldOf(givens[last])
  }

  // Without -S or -t, a time that was asked for also orders the names, unless the long format shows it.
  function KeyFor(raw: LsCmdRaw, explicit: bool): SortKey
  {
    match raw.sort
    case BySize => SizeKey
    case ByTime => TimeKey
    case NoSortOption => if !raw.long && explicit then TimeKey else NameKey
  }

  function FollowFor(raw: LsCmdRaw): Follow
  {
    match raw.dereference
    case FollowAllLinks => FollowEvery
    case FollowOperandLinks => FollowOperands
    case NoDereferenceOption => if raw.directories || raw.long then FollowNone else FollowDirectoryOperands
  }

  // The block size of the environment: LS_BLOCK_SIZE, or else BLOCK_SIZE, or else BLOCKSIZE.
  function SizeVariable(env: map<string, string>): CliTypes.OptionalString
  {
    if "LS_BLOCK_SIZE" in env then CliTypes.Some(env["LS_BLOCK_SIZE"])
    else if "BLOCK_SIZE" in env then CliTypes.Some(env["BLOCK_SIZE"])
    else if "BLOCKSIZE" in env then CliTypes.Some(env["BLOCKSIZE"])
    else CliTypes.None
  }

  // The units of the block counts and of the file sizes; `people` asks for sizes scaled for reading. The last
  // --block-size decides both. Otherwise the environment decides, without complaint: a refused value keeps
  // what GNU read of it, and only LS_BLOCK_SIZE and BLOCK_SIZE scale file sizes too.
  ghost predicate ChosenUnits(
    givens: seq<Given>, env: map<string, string>, units: Units, fileUnits: Units, people: bool)
  {
    var default: nat := if "POSIXLY_CORRECT" in env then 512 else 1024;
    if exists i | 0 <= i < |givens| :: givens[i].SizeGiven? then
      exists last: nat, reading: SizeReading ::
        last < |givens| && givens[last].SizeGiven? && (forall i | last < i < |givens| :: !givens[i].SizeGiven?) &&
        SizeOf(givens[last].size, reading) &&
        people == reading.HumanReadable? && fileUnits == units &&
        units == (if reading.Scale? then Units(reading.block, reading.unit) else Units(default, ""))
    else
      match SizeVariable(env)
      case None => !people && units == Units(default, "") && fileUnits == Units(1, "")
      case Some(value) =>
        exists reading: SizeReading ::
          SizeOf(value, reading) && people == reading.HumanReadable? &&
          units ==
          (match reading
           case Scale(block, unit) => Units(block, unit)
           case HumanReadable => Units(default, "")
           case Unusable(_, kept) => Units(if kept == 0 then default else kept, "")) &&
          fileUnits == (if "LS_BLOCK_SIZE" in env || "BLOCK_SIZE" in env then units else Units(1, ""))
  }

  // ---- The time style of a long listing

  const StyleWords: seq<(string, TimeForm)> :=
    [("full-iso", FullIsoForm), ("long-iso", LongIsoForm), ("iso", IsoForm), ("locale", LocaleForm)]

  datatype StyleReading = Form(form: TimeForm) | OtherFormat | UnknownStyle

  // The C locale ignores a style that starts with "posix-".
  function ReadStyle(style: string): StyleReading
  {
    if "posix-" <= style then Form(LocaleForm)
    else if style != "" && style[0] == '+' then (if style == "+%s" then Form(EpochForm) else OtherFormat)
    else
      var found := CliText.MatchWord(style, StyleWords);
      if found.WordMatched? then Form(found.meaning) else UnknownStyle
  }

  // --time-style, or else TIME_STYLE, or else the default of the locale.
  function StyleText(raw: LsCmdRaw, env: map<string, string>): string
  {
    if raw.style.Some? then raw.style.value
    else if "TIME_STYLE" in env then env["TIME_STYLE"]
    else "locale"
  }

  function StyleReport(style: string): Report
    requires !ReadStyle(style).Form?
  {
    if ReadStyle(style).OtherFormat? then
      Rejected(CliText.NotSupportedText("ls", "time style " + Quote.SpecLocaleQuoteBytes(Utf8.Encode(style))), 2)
    else
      var problem := if CliText.MatchWord(style, StyleWords).WordAmbiguous? then "ambiguous" else "invalid";
      Rejected(Utf8.Encode("ls: " + problem + " argument ") + Quote.SpecLocaleQuoteBytes(Utf8.Encode(style)) +
               Utf8.Encode(" for 'time style'\n" +
                           "Valid arguments are:\n" +
                           "  - [posix-]full-iso\n" +
                           "  - [posix-]long-iso\n" +
                           "  - [posix-]iso\n" +
                           "  - [posix-]locale\n" +
                           "  - +FORMAT (e.g., +%H:%M) for a 'date'-style format\n") +
               CliText.TryHelpText("ls"), 2)
  }

  // ---- One name

  // What the run looks at. `start` is the working directory, with or without a name, and the directories
  // that are open at the start.
  datatype Context = Context(
    ghost fs: FileSystem, ghost statuses: StatusTimeObservations, ghost failures: NativeFailureRequest -> int,
    ghost directories: DirectoryObservations, ghost start: CwdContext)

  datatype Look =
    | Unasked                                               // no status call: the name and its type suffice
    | Stated(status: FileStatus, target: CliTypes.OptionalString)  // the status and, in a long listing, a link's target
    | Unavailable(err: int)                                 // the status call failed

  datatype Entry = Entry(name: string, kind: DirectoryEntryKind, look: Look)

  // A name as a directory gives it.
  datatype Item = Item(name: string, kind: DirectoryEntryKind)

  // A state of the run while ls holds no directory open: that of the start, except that the directories
  // that ls has opened may stay known.
  ghost predicate During(context: Context, state: CwdContext)
  {
    C.Extends(context.start.topology, state.topology) &&
    state == context.start.(topology := state.topology, ordinal := state.ordinal)
  }

  // The answer of some status call of the run. A relative path starts at the working directory.
  ghost predicate StatusOf(context: Context, path: Path, follow: bool, answer: IOResult<FileStatus>)
  {
    exists state: CwdContext, ordinal: nat, next: nat ::
      During(context, state) &&
      C.GetFileStatusAtCwdSpec(
        context.statuses, context.failures, ordinal, next, context.fs, state, path, follow, answer.Ok?,
        C.ResultValue(answer, DEFAULT_FILE_STATUS), C.ResultErrno(answer))
  }

  // The answer of some readlink call of the run.
  ghost predicate LinkOf(context: Context, path: Path, link: IOResult<Path>)
  {
    exists state: CwdContext ::
      During(context, state) && C.ReadLinkAtCwdSpec(context.fs, state, context.failures, path, link)
  }

  // The status of an operand. By default ls follows a link only if it names a directory, and keeps an error
  // that does not say that the target is missing or a loop.
  ghost predicate OperandStatus(context: Context, settings: Settings, path: Path, answer: IOResult<FileStatus>)
  {
    match settings.follow
    case FollowEvery => StatusOf(context, path, true, answer)
    case FollowOperands => StatusOf(context, path, true, answer)
    case FollowNone => StatusOf(context, path, false, answer)
    case FollowDirectoryOperands =>
      exists followed: IOResult<FileStatus> ::
        StatusOf(context, path, true, followed) &&
        if (followed.Ok? && followed.v.kind == DirectoryKind) ||
           (followed.Err? && C.ResultErrno(followed) !in {Errno.ENOENT, Errno.ELOOP})
        then answer == followed
        else StatusOf(context, path, false, answer)
  }

  ghost function Quoted(path: Path): Bytes
  {
    Quote.SpecQuoteAfBytes(Utf8.Encode(path))
  }

  ghost function CannotText(what: string, path: Path, err: int): Bytes
  {
    Utf8.Encode("ls: " + what + " ") + Quoted(path) + Utf8.Encode(": " + C.CLocaleErrnoTextResult(err) + "\n")
  }

  // What ls keeps of the name `name` after the status call on `path` answered `answer`, and what it reports.
  ghost predicate Taken(
    context: Context, settings: Settings, path: Path, name: string, kind: DirectoryEntryKind,
    answer: IOResult<FileStatus>, entry: Entry, diags: seq<Part>)
  {
    entry.name == name && entry.kind == kind &&
    match answer
    case Err(_) =>
      entry.look == Unavailable(C.ResultErrno(answer)) &&
      diags == [Diag(CannotText("cannot access", path, C.ResultErrno(answer)))]
    case Ok(status) =>
      if settings.long && status.kind == SymlinkKind then
        exists link: IOResult<Path> ::
          LinkOf(context, path, link) &&
          if link.Ok? then entry.look == Stated(status, CliTypes.Some(link.v)) && diags == []
          else
            entry.look == Stated(status, CliTypes.None) &&
            diags == [Diag(CannotText("cannot read symbolic link", path, C.ResultErrno(link)))]
      else entry.look == Stated(status, CliTypes.None) && diags == []
  }

  ghost predicate OperandTaken(context: Context, settings: Settings, operand: string, entry: Entry, diags: seq<Part>)
  {
    exists answer: IOResult<FileStatus> ::
      OperandStatus(context, settings, operand, answer) &&
      Taken(context, settings, operand, operand, UnknownDirentKind, answer, entry, diags)
  }

  // Whether a name in a directory needs a status call; the directory already says its type.
  predicate NeedsStatus(settings: Settings, kind: DirectoryEntryKind)
  {
    settings.long || settings.blocks || settings.key != NameKey ||
    (settings.recursive &&
     (kind == UnknownDirentKind || (kind == SymlinkDirentKind && settings.follow == FollowEvery)))
  }

  // The path of a name in a directory, as ls gives it to the status call.
  function Attach(dir: Path, name: string): Path
  {
    if dir == "." then name
    else if dir != "" && dir[|dir| - 1] == '/' then dir + name
    else dir + "/" + name
  }

  ghost predicate Member(
    context: Context, settings: Settings, dir: Path, item: Item, entry: Entry, diags: seq<Part>)
  {
    if NeedsStatus(settings, item.kind) then
      exists answer: IOResult<FileStatus> ::
        StatusOf(context, Attach(dir, item.name), settings.follow == FollowEvery, answer) &&
        Taken(context, settings, Attach(dir, item.name), item.name, item.kind, answer, entry, diags)
    else entry == Entry(item.name, item.kind, Unasked) && diags == []
  }

  predicate Visible(hidden: Hidden, name: string)
  {
    match hidden
    case ShowAll => true
    case AlmostAll => name != "." && name != ".."
    case HideDotFiles => name == "" || name[0] != '.'
  }

  function Kept(hidden: Hidden, items: seq<Item>): seq<Item>
  {
    if items == [] then []
    else
      var item := items[|items| - 1];
      Kept(hidden, items[..|items| - 1]) + (if Visible(hidden, item.name) then [item] else [])
  }

  predicate NamesDirectory(entry: Entry)
  {
    if entry.look.Stated? then entry.look.status.kind == DirectoryKind else entry.kind == DirectoryDirentKind
  }

  // The operands that a status call found.
  function Found(entries: seq<Entry>): seq<Entry>
  {
    if entries == [] then []
    else
      var entry := entries[|entries| - 1];
      Found(entries[..|entries| - 1]) + (if entry.look.Unavailable? then [] else [entry])
  }

  function Directories(entries: seq<Entry>): seq<Entry>
  {
    if entries == [] then []
    else
      var entry := entries[|entries| - 1];
      Directories(entries[..|entries| - 1]) + (if NamesDirectory(entry) then [entry] else [])
  }

  function Others(entries: seq<Entry>): seq<Entry>
  {
    if entries == [] then []
    else
      var entry := entries[|entries| - 1];
      Others(entries[..|entries| - 1]) + (if NamesDirectory(entry) then [] else [entry])
  }

  // The directories that -R enters.
  function Subdirectories(entries: seq<Entry>): seq<Entry>
  {
    if entries == [] then []
    else
      var entry := entries[|entries| - 1];
      Subdirectories(entries[..|entries| - 1]) +
      (if NamesDirectory(entry) && entry.name != "." && entry.name != ".." then [entry] else [])
  }

  // ---- The order

  // The order of the C locale.
  ghost predicate NameLess(left: string, right: string)
  {
    exists same: nat {:trigger left[..same]} ::
      same <= |left| && same < |right| && left[..same] == right[..same] &&
      (same < |left| ==> left[same] < right[same])
  }

  function Seconds(field: TimeField, times: FileTimes): int
  {
    match field
    case Accessed => times.atimeSec
    case Changed => times.ctimeSec
    case _ => times.mtimeSec
  }

  function Nanoseconds(field: TimeField, times: FileTimes): int
  {
    match field
    case Accessed => times.atimeNsec
    case Changed => times.ctimeNsec
    case _ => times.mtimeNsec
  }

  // What -S and -t order by, larger first. A name without a status counts as 0.
  function Weight(settings: Settings, entry: Entry): (int, int)
  {
    if !entry.look.Stated? then (0, 0)
    else
      var status := entry.look.status;
      match settings.key
      case NameKey => (0, 0)
      case SizeKey => (status.storage.size, 0)
      case TimeKey => (Seconds(settings.field, status.times), Nanoseconds(settings.field, status.times))
  }

  ghost predicate Earlier(settings: Settings, left: Entry, right: Entry)
  {
    var a := Weight(settings, left);
    var b := Weight(settings, right);
    a.0 > b.0 || (a.0 == b.0 && (a.1 > b.1 || (a.1 == b.1 && NameLess(left.name, right.name))))
  }

  ghost predicate Precedes(settings: Settings, left: Entry, right: Entry)
  {
    if settings.reverse then Earlier(settings, right, left) else Earlier(settings, left, right)
  }

  // `output` holds the entries of `input` in the order of the listing.
  ghost predicate Arranged(settings: Settings, input: seq<Entry>, output: seq<Entry>)
  {
    multiset(output) == multiset(input) &&
    forall i, j | 0 <= i < j < |output| :: !Precedes(settings, output[j], output[i])
  }

  // ---- The lines

  function Larger(a: nat, b: nat): nat
  {
    if a < b then b else a
  }

  function Rounded(value: nat, block: nat): nat
  {
    if block == 0 then value else (value + block - 1) / block
  }

  function SizeText(units: Units, bytes: nat): string
  {
    Decimal.NatText(Rounded(bytes, units.block)) + units.unit
  }

  function Statuses(entries: seq<Entry>): seq<FileStatus>
  {
    if entries == [] then []
    else
      var entry := entries[|entries| - 1];
      Statuses(entries[..|entries| - 1]) + (if entry.look.Stated? then [entry.look.status] else [])
  }

  datatype Widths = Widths(blocks: nat, links: nat, owner: nat, group: nat, size: nat)

  // The columns are as wide as the widest value of the names listed together.
  ghost function WidthsOf(settings: Settings, statuses: seq<FileStatus>): Widths
  {
    if statuses == [] then Widths(0, 0, 0, 0, 0)
    else
      var widths := WidthsOf(settings, statuses[..|statuses| - 1]);
      var status := statuses[|statuses| - 1];
      Widths(
        Larger(widths.blocks, |SizeText(settings.units, status.storage.allocatedBlocks * 512)|),
        Larger(widths.links, |Decimal.NatText(status.linkCount)|),
        Larger(widths.owner, |Decimal.NatText(status.ownership.uid)|),
        Larger(widths.group, |Decimal.NatText(status.ownership.gid)|),
        Larger(widths.size, |SizeText(settings.fileUnits, status.storage.size)|))
  }

  function TypeLetter(kind: FileKind): char
  {
    match kind
    case RegularKind => '-'
    case DirectoryKind => 'd'
    case SymlinkKind => 'l'
    case BlockDeviceKind => 'b'
    case CharacterDeviceKind => 'c'
    case FifoKind => 'p'
    case SocketKind => 's'
  }

  function EntryLetter(kind: DirectoryEntryKind): char
  {
    match kind
    case UnknownDirentKind => '?'
    case RegularDirentKind => '-'
    case DirectoryDirentKind => 'd'
    case SymlinkDirentKind => 'l'
    case FifoDirentKind => 'p'
    case BlockDeviceDirentKind => 'b'
    case CharacterDeviceDirentKind => 'c'
    case SocketDirentKind => 's'
  }

  function Permission(mode: bv32, bit: bv32, present: char): char
  {
    if mode & bit != 0 then present else '-'
  }

  // The execute column, which also shows the set-id or sticky bit.
  function Execute(mode: bv32, bit: bv32, special: bv32, set_: char, unset: char): char
  {
    if mode & special == 0 then Permission(mode, bit, 'x') else if mode & bit != 0 then set_ else unset
  }

  function ModeText(status: FileStatus): string
  {
    var mode := status.mode;
    [TypeLetter(status.kind),
     Permission(mode, 256, 'r'), Permission(mode, 128, 'w'), Execute(mode, 64, 2048, 's', 'S'),
     Permission(mode, 32, 'r'), Permission(mode, 16, 'w'), Execute(mode, 8, 1024, 's', 'S'),
     Permission(mode, 4, 'r'), Permission(mode, 2, 'w'), Execute(mode, 1, 512, 't', 'T')]
  }

  // The block column of -s.
  function BlocksColumn(settings: Settings, widths: Widths, text: string): string
  {
    if settings.blocks then Right(text, widths.blocks) + " " else ""
  }

  // The columns of the long format before the name.
  function StatusColumns(settings: Settings, widths: Widths, status: FileStatus, time: string): string
  {
    ModeText(status) + " " + Right(Decimal.NatText(status.linkCount), widths.links) + " " +
    Right(Decimal.NatText(status.ownership.uid), widths.owner) + " " +
    Right(Decimal.NatText(status.ownership.gid), widths.group) + " " +
    Right(SizeText(settings.fileUnits, status.storage.size), widths.size) + " " + time + " "
  }

  function UnknownColumns(settings: Settings, widths: Widths, kind: DirectoryEntryKind): string
  {
    [EntryLetter(kind)] + "????????? " + Right("?", widths.links) + " " + Left("?", widths.owner) + " " +
    Left("?", widths.group) + " " + Right("?", widths.size) + " " + Right("?", ExpectedWidth(settings.time)) + " "
  }

  // The write for one name, which `path` names in a diagnostic.
  ghost predicate Line(settings: Settings, widths: Widths, path: Path, entry: Entry, part: Part)
  {
    match entry.look
    case Unasked => part == Out(Utf8.Encode(BlocksColumn(settings, widths, "?") + entry.name + "\n"))
    case Unavailable(_) =>
      part == Out(Utf8.Encode(
                    BlocksColumn(settings, widths, "?") +
                    (if settings.long then UnknownColumns(settings, widths, entry.kind) else "") + entry.name + "\n"))
    case Stated(status, target) =>
      var blocks := BlocksColumn(settings, widths, SizeText(settings.units, status.storage.allocatedBlocks * 512));
      if !settings.long then part == Out(Utf8.Encode(blocks + entry.name + "\n"))
      else if status.kind in {CharacterDeviceKind, BlockDeviceKind} then
        part == Diag(CliText.NotSupportedText("ls", "device numbers of " + Quoted(path)))
      else
        exists time: string ::
          TimeShown(
            settings.time, Seconds(settings.field, status.times), Nanoseconds(settings.field, status.times),
            settings.now, time) &&
          part == Out(Utf8.Encode(
                        blocks + StatusColumns(settings, widths, status, time) + entry.name +
                        (if target.Some? then " -> " + target.value else "") + "\n"))
  }

  ghost predicate Lines(settings: Settings, widths: Widths, dir: Path, entries: seq<Entry>, parts: seq<Part>)
  {
    |parts| == |entries| &&
    forall i | 0 <= i < |entries| :: Line(settings, widths, Attach(dir, entries[i].name), entries[i], parts[i])
  }

  function BlockSum(statuses: seq<FileStatus>): nat
  {
    if statuses == [] then 0
    else BlockSum(statuses[..|statuses| - 1]) + statuses[|statuses| - 1].storage.allocatedBlocks
  }

  function TotalLine(settings: Settings, statuses: seq<FileStatus>): seq<Part>
  {
    if settings.long || settings.blocks then
      [Out(Utf8.Encode("total " + SizeText(settings.units, BlockSum(statuses) * 512) + "\n"))]
    else []
  }

  // ---- Directories

  // What one directory prints, under its header if it has one.
  datatype Block = Block(header: CliTypes.OptionalString, parts: seq<Part>)

  // A directory that ls looked at, with the directories that it entered from there.
  datatype Tree = Tree(blocks: seq<Block>, worst: nat, children: seq<Tree>)

  predicate Headed(blocks: seq<Block>)
  {
    exists i | 0 <= i < |blocks| :: blocks[i].header.Some?
  }

  function BlockParts(block: Block, headed: bool): seq<Part>
  {
    (match block.header
     case None => []
     case Some(path) => [Out(Utf8.Encode((if headed then "\n" else "") + path + ":\n"))]) + block.parts
  }

  // A blank line separates a header from the header before it.
  ghost function Flatten(blocks: seq<Block>): seq<Part>
  {
    if blocks == [] then []
    else
      var earlier := blocks[..|blocks| - 1];
      Flatten(earlier) + BlockParts(blocks[|blocks| - 1], Headed(earlier))
  }

  function AllBlocks(trees: seq<Tree>): seq<Block>
  {
    if trees == [] then [] else AllBlocks(trees[..|trees| - 1]) + trees[|trees| - 1].blocks
  }

  function AllWorst(trees: seq<Tree>): nat
  {
    if trees == [] then 0 else Larger(AllWorst(trees[..|trees| - 1]), trees[|trees| - 1].worst)
  }

  predicate AnyDiagnostic(parts: seq<Part>)
  {
    exists i | 0 <= i < |parts| :: parts[i].Diag?
  }

  function Stopped(diagnostic: Bytes, worst: nat): Tree
  {
    Tree([Block(CliTypes.None, [Diag(diagnostic)])], worst, [])
  }

  // The open of the directory `path`. On success `handle` is open in the state `held`.
  ghost predicate Opened(
    context: Context, path: Path, dots: bool, held: CwdContext, ok: bool, handle: int, err: int)
  {
    exists state: CwdContext ::
      During(context, state) &&
      C.OpenDirAtCwdSpec(context.fs, state, context.failures, held, path, dots, ok, handle, err)
  }

  // One readdir or closedir of the open directory `handle`.
  ghost predicate Step(
    context: Context, operation: DirectoryOperation, handle: int, before: CwdContext, response: DirectoryResponse,
    after: CwdContext)
  {
    exists cursor: nat ::
      C.ContextOperationSpec(
        context.fs, before, context.directories, operation, handle, 0, "", cursor, cursor, response, after)
  }

  // One read of the open directory `handle` that gave `item`.
  ghost predicate Gave(context: Context, handle: int, before: CwdContext, item: Item, after: CwdContext)
  {
    exists response: DirectoryResponse ::
      Step(context, DirectoryReadNext, handle, before, response, after) &&
      response.err == 0 && response.read.DirectoryItem? && item == Item(response.read.name, response.read.kind)
  }

  // The names that reading the directory held open in `held` gives until it ends or fails, and the close that
  // follows. Only the count of calls may have moved since the open.
  ghost predicate Reading(
    context: Context, handle: int, held: CwdContext, items: seq<Item>, readError: int, closeError: int)
  {
    exists states: seq<CwdContext> ::
      |states| == |items| + 1 && states[0] == held.(ordinal := states[0].ordinal) &&
      (forall k | 0 <= k < |items| :: Gave(context, handle, states[k], items[k], states[k + 1])) &&
      exists final: DirectoryResponse, last: CwdContext, answer: DirectoryResponse, closed: CwdContext ::
        Step(context, DirectoryReadNext, handle, states[|items|], final, last) && readError == final.err &&
        (final.err == 0 ==> final.read == DirectoryEnd) &&
        Step(context, DirectoryClose, handle, last, answer, closed) && closeError == answer.err
  }

  ghost function Trouble(path: Path, readError: int, closeError: int): seq<Part>
  {
    (if readError == 0 then [] else [Diag(CannotText("reading directory", path, readError))]) +
    (if closeError == 0 then [] else [Diag(CannotText("closing directory", path, closeError))])
  }

  // The status of the open directory, by which -R knows the directories above it.
  ghost predicate HandleStatus(context: Context, held: CwdContext, handle: int, answer: IOResult<FileStatus>)
  {
    exists ordinal: nat, next: nat ::
      C.GetOpenDirectoryCapabilityStatusSpec(
        context.statuses, context.failures, ordinal, next, context.fs, held, handle, answer.Ok?,
        C.ResultValue(answer, DEFAULT_FILE_STATUS), C.ResultErrno(answer))
  }

  // Only slashes follow the first `cut` characters of `dir`.
  predicate EndsAt(dir: Path, cut: nat)
  {
    cut <= |dir| && (cut == 0 || dir[cut - 1] != '/') && forall i | cut <= i < |dir| :: dir[i] == '/'
  }

  // ls drops the slashes at the end of a directory before it adds a name, unless there is nothing else.
  ghost predicate Joined(dir: Path, name: string, path: Path)
  {
    exists cut: nat {:trigger EndsAt(dir, cut)} ::
      EndsAt(dir, cut) && path == if cut == 0 then dir + name else dir[..cut] + "/" + name
  }

  // What ls does with a directory. `operand` marks one of the command line, whose failures are serious, and
  // `ancestors` holds the directories above it.
  ghost predicate Listed(
    context: Context, settings: Settings, path: Path, operand: bool, ancestors: set<HostInodeKey>, tree: Tree)
    decreases tree, 1
  {
    var serious := if operand then 2 else 1;
    var dots := settings.hidden == ShowAll;
    exists held: CwdContext, ok: bool, handle: int, err: int
      {:trigger Opened(context, path, dots, held, ok, handle, err)} ::
      Opened(context, path, dots, held, ok, handle, err) &&
      if !ok then tree == Stopped(CannotText("cannot open directory", path, err), serious)
      else if !settings.recursive then Entered(context, settings, path, operand, ancestors, handle, held, tree)
      else
        exists answer: IOResult<FileStatus> ::
          HandleStatus(context, held, handle, answer) &&
          if answer.Err? then
            tree == Stopped(CannotText("cannot determine device and inode of", path, C.ResultErrno(answer)), serious)
          else if answer.v.hostKey in ancestors then
            tree == Stopped(Utf8.Encode("ls: ") + Quote.SpecQuoteFBytes(Utf8.Encode(path)) +
                            Utf8.Encode(": not listing already-listed directory\n"), 2)
          else
            Entered(context, settings, path, operand, ancestors + {answer.v.hostKey}, handle, held, tree)
  }

  // The listing of an open directory: the errors of its names in the order of the reads, then those of the
  // directory, the total and one line for each name, and with -R its subdirectories in the order of the lines.
  ghost predicate Entered(
    context: Context, settings: Settings, path: Path, operand: bool, ancestors: set<HostInodeKey>, handle: int,
    held: CwdContext, tree: Tree)
    decreases tree, 0
  {
    exists items: seq<Item>, readError: int, closeError: int, entries: seq<Entry>, diags: seq<seq<Part>>,
      shown: seq<Entry>, lines: seq<Part> ::
      Reading(context, handle, held, items, readError, closeError) &&
      var kept := Kept(settings.hidden, items);
      |entries| == |kept| && |diags| == |kept| &&
      (forall i | 0 <= i < |kept| :: Member(context, settings, path, kept[i], entries[i], diags[i])) &&
      Arranged(settings, entries, shown) &&
      Lines(settings, WidthsOf(settings, Statuses(entries)), path, shown, lines) &&
      var below := if settings.recursive then Subdirectories(shown) else [];
      |tree.children| == |below| &&
      (forall k | 0 <= k < |below| :: Child(context, settings, path, below[k].name, ancestors, tree.children[k])) &&
      tree.blocks ==
      [Block(if settings.headers then CliTypes.Some(path) else CliTypes.None,
             Sequences.Concat(diags) + Trouble(path, readError, closeError) +
             TotalLine(settings, Statuses(entries)) + lines)] + AllBlocks(tree.children) &&
      tree.worst ==
      Larger(
        Larger(if AnyDiagnostic(Sequences.Concat(diags)) then 1 else 0, if AnyDiagnostic(lines) then 2 else 0),
        Larger(if readError == 0 && closeError == 0 then 0 else if operand then 2 else 1, AllWorst(tree.children)))
  }

  // What -R does with the subdirectory `name` of `dir`.
  ghost predicate Child(
    context: Context, settings: Settings, dir: Path, name: string, ancestors: set<HostInodeKey>, tree: Tree)
    decreases tree, 2
  {
    exists path: Path :: Joined(dir, name, path) && Listed(context, settings, path, false, ancestors, tree)
  }

  // ---- The operands

  // Every operand has been looked at, in order; diags[i] is what ls said about operands[i].
  ghost predicate LookedAt(
    context: Context, settings: Settings, operands: seq<string>, seen: seq<Entry>, diags: seq<seq<Part>>)
  {
    |seen| == |operands| && |diags| == |operands| &&
    forall i | 0 <= i < |operands| :: OperandTaken(context, settings, operands[i], seen[i], diags[i])
  }

  // The operands that are not directories are listed together and then each directory. The columns of the first
  // group are as wide as the values of all operands. -d lists directories with the others.
  ghost predicate Grouped(
    context: Context, settings: Settings, directories: bool, count: nat, seen: seq<Entry>, diags: seq<seq<Part>>,
    shown: seq<Entry>, report: Report)
  {
    var files := if directories then shown else Others(shown);
    var folders := if directories then [] else Directories(shown);
    var below := settings.(headers := settings.recursive || !(files == [] && count <= 1 && |folders| == 1));
    exists lines: seq<Part>, trees: seq<Tree>
      {:trigger Lines(settings, WidthsOf(settings, Statuses(seen)), ".", files, lines), AllBlocks(trees)} ::
      Lines(settings, WidthsOf(settings, Statuses(seen)), ".", files, lines) &&
      |trees| == |folders| &&
      (forall k | 0 <= k < |folders| :: Listed(context, below, folders[k].name, true, {}, trees[k])) &&
      report ==
      Report(Sequences.Concat(diags) + lines +
             (if files != [] && folders != [] then [Out("\n")] else []) + Flatten(AllBlocks(trees)),
             Larger(if AnyDiagnostic(Sequences.Concat(diags)) then 2 else 0,
                    Larger(if AnyDiagnostic(lines) then 2 else 0, AllWorst(trees))))
  }

  // ls with operands, or with -d.
  ghost predicate Listing(
    context: Context, settings: Settings, directories: bool, operands: seq<string>, count: nat, report: Report)
  {
    exists seen: seq<Entry>, diags: seq<seq<Part>>, shown: seq<Entry>
      {:trigger LookedAt(context, settings, operands, seen, diags), Arranged(settings, Found(seen), shown)} ::
      LookedAt(context, settings, operands, seen, diags) && Arranged(settings, Found(seen), shown) &&
      Grouped(context, settings, directories, count, seen, diags, shown, report)
  }

  // Without operands, ls opens "." and does not ask for its status first, unless -d is given.
  ghost predicate Run(context: Context, raw: LsCmdRaw, env: map<string, string>, now: int, report: Report)
  {
    var style := ReadStyle(StyleText(raw, env));
    if raw.long && !style.Form? then report == StyleReport(StyleText(raw, env))
    else
      exists explicit: bool, field: TimeField ::
        ChosenField(raw.given, explicit, field) &&
        var key := KeyFor(raw, explicit);
        if field == Born && (raw.long || key == TimeKey) then
          report == Rejected(CliText.NotSupportedText("ls", "birth time"), 2)
        else
          exists units: Units, fileUnits: Units, people: bool ::
            ChosenUnits(raw.given, env, units, fileUnits, people) &&
            if people && (raw.long || raw.blocks) then
              report == Rejected(CliText.NotSupportedText("ls", "human-readable sizes"), 2)
            else
              var settings := Settings(
                                raw.hidden, raw.long, raw.blocks, key, raw.reverse, field, FollowFor(raw), raw.recursive,
                                raw.recursive, units, fileUnits, if style.Form? then style.form else LocaleForm, now);
              if raw.operands == [] && !raw.directories then
                exists tree: Tree ::
                  Listed(context, settings, ".", true, {}, tree) && report == Report(Flatten(tree.blocks), tree.worst)
              else
                Listing(context, settings, raw.directories, if raw.operands == [] then ["."] else raw.operands,
                        |raw.operands|, report)
  }

  // A refused value ends the run where GNU reads it; then --help, --version or a usage error.
  twostate predicate PreparedSpec(raw: LsCmdRaw, io: BenchIO.IO, report: Report)
    reads io.statusObservationsRegion
  {
    if exists i | 0 <= i < |raw.given| :: Refused(raw.given[i]) then
      exists i: nat ::
        i < |raw.given| && (forall j | 0 <= j < i :: !Refused(raw.given[j])) && Refused(raw.given[i]) &&
        Refusal(raw.given[i], report)
    else
      match raw.mode
      case ModeHelp => report == Printed(Utf8.Encode(HelpText), 0)
      case ModeVersion => report == Printed(Utf8.Encode(VersionText), 0)
      case ModeUsageError(error) =>
        report == Rejected(CliText.OptionErrorText("ls", error) + CliText.TryHelpText("ls"), 2)
      case ModeRun =>
        Run(Context(old(io.fs()), io.statusObservations(), old(io.trustedNativeFailures()),
                    old(io.directoryObservations()), old(io.cwdContext())),
            raw, old(io.env()), old(io.now()), report)
  }

  twostate predicate Spec(raw: LsCmdRaw, io: BenchIO.IO, exit: int)
    reads io.statusObservationsRegion, io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  }
}
