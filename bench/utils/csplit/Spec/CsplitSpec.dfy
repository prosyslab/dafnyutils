include "CsplitSchema.dfy"
include "../../../core/CliText.dfy"
include "../../../core/Decimal.dfy"
include "../../../core/Emission.dfy"
include "../../../core/InputFiles.dfy"
include "../../../core/Sequences.dfy"

// csplit with line-number patterns: the pieces of the input, the files that a run leaves and what it prints.
module CsplitSpec {
  import BenchIO
  import C = IOContract
  import CliText
  import Decimal
  import Errnos
  import Result = Results
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened CsplitSchema
  import opened Emission
  import opened InputFiles
  import opened Sequences

  const HelpText: string := "Usage: csplit [OPTION]... FILE PATTERN...\n"
                            + "Output pieces of FILE separated by PATTERN(s) to files 'xx00', 'xx01', ...,\n"
                            + "and output byte counts of each piece to standard output.\n"
                            + "\n"
                            + "Read standard input if FILE is -\n"
                            + "\n"
                            + "Mandatory arguments to long options are mandatory for short options too.\n"
                            + "  -b, --suffix-format=FORMAT\n"
                            + "         use sprintf FORMAT instead of %02d\n"
                            + "  -f, --prefix=PREFIX\n"
                            + "         use PREFIX instead of 'xx'\n"
                            + "  -k, --keep-files\n"
                            + "         do not remove output files on errors\n"
                            + "      --suppress-matched\n"
                            + "         suppress the lines matching PATTERN\n"
                            + "  -n, --digits=DIGITS\n"
                            + "         use specified number of digits instead of 2\n"
                            + "  -s, --quiet, --silent\n"
                            + "         do not print counts of output file sizes\n"
                            + "  -z, --elide-empty-files\n"
                            + "         suppress empty output files\n"
                            + "      --help\n"
                            + "         display this help and exit\n"
                            + "      --version\n"
                            + "         output version information and exit\n"
                            + "\n"
                            + "Each PATTERN may be:\n"
                            + "  INTEGER            copy up to but not including specified line number\n"
                            + "  /REGEXP/[OFFSET]   copy up to but not including a matching line\n"
                            + "  %REGEXP%[OFFSET]   skip to, but not including a matching line\n"
                            + "  {INTEGER}          repeat the previous pattern specified number of times\n"
                            + "  {*}                repeat the previous pattern as many times as possible\n"
                            + "\n"
                            + "A line OFFSET is an integer optionally preceded by '+' or '-'\n"
                            + "\n"
                            + "Report bugs to: bug-coreutils@gnu.org\n"
                            + "GNU coreutils home page: <https://www.gnu.org/software/coreutils/>\n"
                            + "General help using GNU software: <https://www.gnu.org/gethelp/>\n"
                            + "Report any translation bugs to <https://translationproject.org/team/>\n"
                            + "Full documentation <https://www.gnu.org/software/coreutils/csplit>\n"
                            + "or available locally via: info '(coreutils) csplit invocation'\n"

  const VersionText: string := "csplit (GNU coreutils) 9.10.13-2cf49\n"
                               + "Copyright (C) 2026 Free Software Foundation, Inc.\n"
                               + "License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.\n"
                               + "This is free software: you are free to change and redistribute it.\n"
                               + "There is NO WARRANTY, to the extent permitted by law.\n"
                               + "\n"
                               + "Written by Stuart Kemp and David MacKenzie.\n"

  const OnWriteError := OutputFailure("csplit: write error", 1, AtExit)

  // What GNU reads at once: all of a regular file of at most this size is in memory after the first read.
  const FirstRead: nat := 8190

  // GNU writes a piece through a buffer of this size.
  const Block: nat := 4096

  // Command line

  function UsageText(line: Bytes): Bytes
  {
    "csplit: " + line + "\n" + CliText.TryHelpText("csplit")
  }

  function MissingInputText(): Bytes
  {
    UsageText("missing operand")
  }

  function MissingPatternText(quoted: Bytes): Bytes
  {
    UsageText("missing operand after " + quoted)
  }

  // Numbers, as strtoimax and strtoumax read a whole argument

  predicate Blank(ch: char)
  {
    ch == ' ' || '\t' <= ch <= '\r'
  }

  predicate Digit(ch: char)
  {
    '0' <= ch <= '9'
  }

  // `text` is blanks, then `sign`, then the digits.
  ghost predicate Numeral(text: string, sign: string, digits: string)
  {
    (sign == "" || sign == "+" || sign == "-") && digits != "" && (forall c | c in digits :: Digit(c)) &&
    exists blanks: string :: (forall c | c in blanks :: Blank(c)) && text == blanks + sign + digits
  }

  ghost predicate IsNumeral(text: string)
  {
    exists sign: string, digits: string :: Numeral(text, sign, digits)
  }

  function DigitsValue(digits: string): int
    requires forall c | c in digits :: Digit(c)
  {
    if digits == "" then 0
    else 10 * DigitsValue(digits[..|digits| - 1]) + (digits[|digits| - 1] as int - '0' as int)
  }

  // The values of -n that GNU accepts: 0 to INT_MAX.
  ghost predicate DigitsAccepted(text: string)
  {
    exists sign: string, digits: string ::
      Numeral(text, sign, digits) && DigitsValue(digits) <= if sign == "-" then 0 else 2147483647
  }

  function InvalidDigitsText(quoted: Bytes, outOfRange: bool): Bytes
  {
    "csplit: invalid number: " + quoted +
    (if outOfRange then ": Value too large for defined data type" else "") + "\n"
  }

  // The first -n that GNU refuses ends the run.
  ghost predicate BadDigits(given: seq<DigitsGiven>, report: Report)
  {
    exists k | 0 <= k < |given| ::
      (forall j | 0 <= j < k :: DigitsAccepted(given[j].text)) && !DigitsAccepted(given[k].text) &&
      exists numeral: bool ::
        (numeral <==> IsNumeral(given[k].text)) &&
        report == Rejected(InvalidDigitsText(C.QuoteArgumentResult(Utf8.Encode(given[k].text)), numeral), 1)
  }

  // The line number that a PATTERN gives: a number without a minus sign, up to INTMAX_MAX.
  ghost predicate LineNumber(text: string, n: nat)
  {
    exists sign: string, digits: string ::
      Numeral(text, sign, digits) && sign != "-" && n == DigitsValue(digits) && n <= 9223372036854775807
  }

  // Patterns

  // A PATTERN that the benchmark leaves out: a regular expression, or a repeat count after another PATTERN.
  predicate LeftOut(patterns: seq<string>, k: nat)
    requires k < |patterns|
  {
    var pattern := patterns[k];
    pattern != "" && (pattern[0] == '/' || pattern[0] == '%' || (pattern[0] == '{' && 0 < k))
  }

  // The quoted form of an argument, as quote() prints it.
  ghost function Quoted(text: string): Bytes
  {
    C.QuoteArgumentResult(Utf8.Encode(text))
  }

  function LeftOutText(quoted: Bytes): Bytes
  {
    CliText.NotSupportedText("csplit", "pattern " + quoted)
  }

  function InvalidPatternText(quoted: Bytes): Bytes
  {
    "csplit: " + quoted + ": invalid pattern\n"
  }

  function ZeroLineText(pattern: string): Bytes
  {
    "csplit: " + Utf8.Encode(pattern) + ": line number must be greater than zero\n"
  }

  function SmallerLineText(quoted: Bytes, previous: nat): Bytes
  {
    "csplit: line number " + quoted +
    " is smaller than preceding line number, " + Utf8.Encode(Decimal.NatText(previous)) + "\n"
  }

  function SameLineText(quoted: Bytes): Bytes
  {
    "csplit: warning: line number " + quoted +
    " is the same as preceding line number\n"
  }

  // PATTERN `k` is a line number that is not smaller than the one before it.
  ghost predicate Accepted(patterns: seq<string>, numbers: seq<nat>, k: nat)
    requires k < |numbers| <= |patterns|
  {
    !LeftOut(patterns, k) && LineNumber(patterns[k], numbers[k]) && numbers[k] > 0 &&
    (k == 0 || numbers[k - 1] <= numbers[k])
  }

  // Why the PATTERN after the accepted ones is not accepted.
  ghost predicate Refused(patterns: seq<string>, numbers: seq<nat>, fault: Bytes)
    requires |numbers| < |patterns|
  {
    var k := |numbers|;
    var pattern := patterns[k];
    if LeftOut(patterns, k) then fault == LeftOutText(Quoted(pattern))
    else if forall n: nat :: !LineNumber(pattern, n) then fault == InvalidPatternText(Quoted(pattern))
    else exists n: nat ::
           LineNumber(pattern, n) &&
           if n == 0 then fault == ZeroLineText(pattern)
           else 0 < k && n < numbers[k - 1] && fault == SmallerLineText(Quoted(pattern), numbers[k - 1])
  }

  // GNU reads the PATTERNs in order and ends at the first one that it does not accept, with `fault`.
  ghost predicate PatternsRead(patterns: seq<string>, numbers: seq<nat>, fault: Bytes)
  {
    |numbers| <= |patterns| &&
    (forall k: nat {:trigger Accepted(patterns, numbers, k)} | k < |numbers| :: Accepted(patterns, numbers, k)) &&
    if |numbers| == |patterns| then fault == [] else Refused(patterns, numbers, fault)
  }

  // GNU warns about each accepted line number that is the same as the one before it.
  ghost predicate Warned(patterns: seq<string>, numbers: seq<nat>, warnings: Bytes)
    requires |numbers| <= |patterns|
  {
    exists lines: seq<Bytes> ::
      |lines| == |numbers| && warnings == Concat(lines) &&
      forall k: nat {:trigger lines[k]} | k < |numbers| ::
        lines[k] == if 0 < k && numbers[k] == numbers[k - 1] then SameLineText(Quoted(patterns[k])) else []
  }

  // Pieces

  // Line `line` starts at `offset`. An offset at the end of the data means that there is no such line.
  ghost predicate LineOffset(data: Bytes, line: nat, offset: nat)
  {
    if line <= 1 then offset == 0
    else if multiset(data)['\n'] < line - 1 then offset == |data|
    else 0 < offset <= |data| && data[offset - 1] == '\n' && multiset(data[..offset])['\n'] == line - 1
  }

  ghost predicate LineExists(data: Bytes, line: nat)
  {
    exists offset: nat :: offset < |data| && LineOffset(data, line, offset)
  }

  // Whether every line number names a line, or the first one that does not.
  datatype Missing = AllFound | NoLine(line: nat)

  // The pieces of the data. Piece k ends where line numbers[k] starts. If there is no such line, piece k takes the
  // rest of the data and is the last one.
  ghost predicate Split(data: Bytes, numbers: seq<nat>, pieces: seq<Bytes>, missing: Missing)
  {
    0 < |pieces| <= |numbers| + 1 &&
    (exists cuts: seq<nat> {:trigger CutsAt(data, numbers, pieces, cuts)} :: CutsAt(data, numbers, pieces, cuts)) &&
    match missing
    case AllFound => |pieces| == |numbers| + 1
    case NoLine(line) => |pieces| <= |numbers| && line == numbers[|pieces| - 1] && LineOffset(data, line, |data|)
  }

  // Piece k is the data from cuts[k] to cuts[k + 1], which is where line numbers[k] starts for every piece but the
  // last one.
  ghost predicate CutsAt(data: Bytes, numbers: seq<nat>, pieces: seq<Bytes>, cuts: seq<nat>)
  {
    0 < |pieces| <= |numbers| + 1 && |cuts| == |pieces| + 1 && cuts[0] == 0 && cuts[|pieces|] == |data| &&
    (forall k: nat {:trigger pieces[k]} | k < |pieces| ::
       cuts[k] <= cuts[k + 1] <= |data| && pieces[k] == data[cuts[k]..cuts[k + 1]]) &&
    forall k: nat {:trigger numbers[k]} | k < |pieces| - 1 ::
      LineOffset(data, numbers[k], cuts[k + 1]) && cuts[k + 1] < |data|
  }

  // Input

  function InputOf(operand: string): Input
  {
    if operand == "-" then Stdin else File(operand)
  }

  function OpenErrorText(quoted: Bytes, reason: string): Bytes
  {
    "csplit: cannot open " + quoted + " for reading: " + Utf8.Encode(reason) + "\n"
  }

  function ReadErrorText(reason: string): Bytes
  {
    "csplit: read error: " + Utf8.Encode(reason) + "\n"
  }

  // A FILE that was opened, or standard input, failed to deliver its end: GNU never takes a last line without
  // newline.
  predicate Broke(input: Input, read: IOResult<Bytes>)
  {
    read.Err? && (input.Stdin? || C.ReadResultStage(read) == ReadFailed)
  }

  // The bytes that GNU splits: all of them, or the complete lines of what a broken read delivered.
  ghost predicate Usable(input: Input, read: IOResult<Bytes>, text: Bytes)
  {
    var data := C.ReadResultData(read);
    if Broke(input, read) then
      |text| <= |data| && text == data[..|text|] && (text == [] || text[|text| - 1] == '\n') && '\n' !in data[|text|..]
    else text == data
  }

  // With a PATTERN that GNU does not accept, FILE is still opened first.
  ghost predicate Declined(
    fs: FileSystem, streams: TrustedStreamRequest -> TrustedStreamResult, stdin: InputState, input: Input,
    diagnostics: Bytes, report: Report)
  {
    var probed := if input.File? then C.ObservedOpenReadFileResultFields(fs, stdin, streams, input.path)
                  else Result.Ok([]);
    if input.File? && C.ReadResultStage(probed) == OpenFailed then
      report == Rejected(OpenErrorText(C.QuoteafPathResult(input.path), ErrorReason(probed.e)), 1)
    else report == Rejected(diagnostics, 1)
  }

  // Which files the input and the outputs are

  datatype Calls = Calls(times: StatusTimeObservations, failures: NativeFailureRequest -> int)

  // The status of `path` as one status call gives it.
  ghost predicate StatusOf(calls: Calls, fs: FileSystem, path: Path, found: bool, status: FileStatus, err: int)
  {
    exists ordinal: nat, next: nat ::
      C.GetFileStatusSpec(calls.times, calls.failures, ordinal, next, fs, path, true, found, status, err)
  }

  // The identity of the input file, if the system tells it.
  ghost predicate InputFile(
    calls: Calls, fs: FileSystem, stdinFile: IOResult<StandardFile>, input: Input, known: bool, key: HostInodeKey)
  {
    match input
    case Stdin => known == stdinFile.Ok? && (known ==> key == stdinFile.v.hostKey)
    case File(path) =>
      exists status: FileStatus, err: int ::
        StatusOf(calls, fs, path, known, status, err) && (known ==> key == status.hostKey)
  }

  // Whether the output `name` is the input file. Opening such an output truncates the input.
  ghost predicate IsInput(
    calls: Calls, fs: FileSystem, stdinFile: IOResult<StandardFile>, input: Input, name: Path, same: bool)
  {
    exists found: bool, status: FileStatus, err: int, known: bool, key: HostInodeKey ::
      StatusOf(calls, fs, name, found, status, err) && InputFile(calls, fs, stdinFile, input, known, key) &&
      same == (found && status.kind.RegularKind? && known && status.hostKey == key)
  }

  // What GNU gets from the input. If the first output is the input, it is empty when GNU reads it.
  ghost predicate Taken(
    fs: FileSystem, streams: TrustedStreamRequest -> TrustedStreamResult, input: Input, overwritten: bool,
    before: InputState, after: InputState, read: IOResult<Bytes>)
  {
    if overwritten then read == Result.Ok([]) && after == before
    else InputRead(input, fs, streams, before, after, read)
  }

  // GNU truncates the input when it creates an output that is the input. `clash` is the first later output that is,
  // or the number of pieces. An input of at most FirstRead bytes is in memory by then, so none is looked for.
  ghost predicate Clash(
    calls: Calls, fs: FileSystem, stdinFile: IOResult<StandardFile>, input: Input, size: nat, count: nat, clash: nat)
  {
    if size <= FirstRead then clash == count
    else
      1 <= clash <= count &&
      (forall j: nat {:trigger OutputName(j)} | 1 <= j < clash ::
         IsInput(calls, fs, stdinFile, input, OutputName(j), false)) &&
      (clash < count ==> IsInput(calls, fs, stdinFile, input, OutputName(clash), true))
  }

  // The sizes that GNU tries for one buffer: `first`, then half as much again each time.
  function BufferSize(first: nat, growth: nat): (size: nat)
    ensures first <= size
  {
    if growth == 0 then first else var smaller := BufferSize(first, growth - 1); smaller + smaller / 2
  }

  // A buffer of GNU starts at `start` with the `held` bytes from there that were read before. It takes the first size
  // with which it holds a newline or reaches the end of the data, and GNU has then read up to `end`.
  ghost predicate BufferRead(data: Bytes, start: nat, held: nat, end: nat)
  {
    var first := if held <= FirstRead then FirstRead + 1 else held + 1;
    exists growth: nat ::
      end == start + BufferSize(first, growth) - 1 && (|data| <= end || '\n' in data[start..end]) &&
      (growth == 0 ||
       var before := start + BufferSize(first, growth - 1) - 1; before < |data| && '\n' !in data[start..before])
  }

  // GNU starts each buffer after the last newline that it has read into the one before. One of its buffers starts at
  // `start` and reads up to `end`.
  ghost predicate Buffer(data: Bytes, start: nat, end: nat)
    decreases start
  {
    if start == 0 then BufferRead(data, 0, 0, end)
    else
      exists previous: nat, reached: nat | previous < start ::
        Buffer(data, previous, reached) && start <= reached < |data| && data[start - 1] == '\n' &&
        '\n' !in data[start..reached] && BufferRead(data, start, reached - start, end)
  }

  // GNU gets no more of an input that it has truncated. So it loses data with output `clash` unless the line that this
  // piece starts with is in the buffer that reaches the end of the data.
  ghost predicate Loses(data: Bytes, numbers: seq<nat>, count: nat, clash: nat, lost: bool)
  {
    if 0 < clash < count && clash <= |numbers| then
      var line := numbers[clash - 1];
      exists offset: nat, start: nat, end: nat {:trigger LineOffset(data, line, offset), Buffer(data, start, end)} ::
        LineOffset(data, line, offset) && Buffer(data, start, end) && |data| <= end && lost == (offset < start)
    else !lost
  }

  function ClashText(quoted: Bytes): Bytes
  {
    CliText.NotSupportedText("csplit", "an input that output file " + quoted + " overwrites while it is still read")
  }

  // Outputs

  function OutputName(index: nat): Path
  {
    "xx" + (if index < 10 then "0" else "") + Decimal.NatText(index)
  }

  function CountText(size: nat): Bytes
  {
    Utf8.Encode(Decimal.NatText(size)) + "\n"
  }

  // One count line on standard output for each piece.
  ghost predicate Counted(pieces: seq<Bytes>, counts: seq<Part>)
  {
    |counts| == |pieces| && forall i: nat {:trigger counts[i]} | i < |pieces| :: counts[i] == Out(CountText(|pieces[i]|))
  }

  // What the writes of the run depend on besides the files.
  datatype Writer = Writer(umask: bv32, now: int, credentials: ProcessCredentials,
                           trusted: TrustedFilesystemRequest -> TrustedFilesystemResult)

  // One output as GNU makes it: created or truncated, written and closed.
  datatype Write = Write(after: FileSystem, err: int, committed: nat, stage: FileWriteStage)

  ghost predicate WriteMade(writer: Writer, before: FileSystem, name: Path, data: Bytes, write: Write)
  {
    C.WriteFileSpec(before, writer.umask, writer.now, writer.credentials, writer.trusted, write.after, name, data,
                    write.err == 0, write.err, write.committed, write.stage)
  }

  // GNU writes the pieces in order and stops at the first one that fails.
  ghost predicate Written(writer: Writer, before: FileSystem, pieces: seq<Bytes>, writes: seq<Write>)
  {
    0 < |writes| <= |pieces| &&
    (forall i: nat {:trigger writes[i]} | i < |writes| ::
       WriteMade(writer, if i == 0 then before else writes[i - 1].after, OutputName(i), pieces[i], writes[i])) &&
    (forall i: nat {:trigger writes[i]} | i < |writes| - 1 :: writes[i].err == 0) &&
    (writes[|writes| - 1].err == 0 ==> |writes| == |pieces|)
  }

  // The bytes of a piece that are still in GNU's buffer when it closes the file: those after the last full block,
  // or a full block, unless a longer last line went out directly.
  function HeldForClose(piece: Bytes): nat
  {
    if |piece| % Block != 0 then |piece| % Block
    else if piece == [] || '\n' !in piece[(if |piece| <= Block then 0 else |piece| - Block - 1)..|piece| - 1] then 0
    else Block
  }

  // GNU sees the failure while it takes the piece in.
  predicate FailsEarly(piece: Bytes, write: Write)
  {
    write.stage == WriteFailed && write.committed + HeldForClose(piece) < |piece|
  }

  // `named` is the file name as it is, or quoted after "write error for".
  function PieceErrorText(named: Bytes, early: bool, reason: string): Bytes
  {
    "csplit: " + (if early then "write error for " else "") + named + ": " + Utf8.Encode(reason) + "\n"
  }

  function RemoveErrorText(name: Path, reason: string): Bytes
  {
    "csplit: " + Utf8.Encode(name) + ": " + Utf8.Encode(reason) + "\n"
  }

  // One removal after a failure, and its diagnostic. A file that is gone already is no error.
  ghost predicate Removal(
    writer: Writer, calls: Calls, before: FileSystem, name: Path, after: FileSystem, note: Part)
  {
    exists ok: bool, err: int ::
      C.DeletePathSpec(before, writer.now, calls.failures, after, name, ok, err) &&
      note == Diag(if ok || err == Errnos.ENOENT then [] else RemoveErrorText(name, C.CLocaleErrnoTextResult(err)))
  }

  // GNU removes the `created` outputs, the newest first.
  ghost predicate Removed(
    writer: Writer, calls: Calls, created: nat, before: FileSystem, after: FileSystem, notes: seq<Part>)
  {
    exists states: seq<FileSystem> ::
      |states| == created + 1 && states[0] == before && states[created] == after && |notes| == created &&
      forall j: nat {:trigger notes[j]} | j < created ::
        Removal(writer, calls, states[j], OutputName(created - 1 - j), states[j + 1], notes[j])
  }

  // The run

  // The number as GNU prints it again from its value.
  function OutOfRangeText(quoted: Bytes): Bytes
  {
    "csplit: " + quoted + ": line number out of range\n"
  }

  // GNU closes a piece before it sees that the next line is missing if the data has all the lines before it.
  // Otherwise it sees the end of the data while the last file is open.
  ghost predicate ClosedFirst(text: Bytes, missing: Missing)
  {
    missing.NoLine? && 1 < missing.line && LineExists(text, missing.line - 1)
  }

  // What GNU prints after the warnings, in print order: the count of each piece that it closed and what ends the
  // run. A missing line or a broken read is reported before the last count, unless that file was closed first.
  ghost predicate Printing(
    input: Input, read: IOResult<Bytes>, text: Bytes, pieces: seq<Bytes>, missing: Missing, writes: seq<Write>,
    counts: seq<Part>, parts: seq<Part>)
    requires 0 < |writes| <= |pieces|
  {
    var last := writes[|writes| - 1];
    var end := if Broke(input, read) then ReadErrorText(ErrorReason(read.e))
               else if missing.NoLine? then OutOfRangeText(Quoted(Decimal.NatText(missing.line))) else [];
    var closed := ClosedFirst(text, missing);
    if last.err != 0 then
      var early := FailsEarly(pieces[|writes| - 1], last);
      var name := OutputName(|writes| - 1);
      parts == counts +
      (if |writes| == |pieces| && last.stage != WriteOpenFailed && !early && !closed then [Diag(end)] else []) +
      [Diag(PieceErrorText(
              if early then C.QuoteafPathResult(name) else Utf8.Encode(name),
              early, C.CLocaleErrnoTextResult(last.err)))]
    else if Broke(input, read) then
      |counts| > 0 &&
      parts == if closed then counts + [Diag(end)] else counts[..|counts| - 1] + [Diag(end), counts[|counts| - 1]]
    else if missing.NoLine? then parts == [Diag(end)] + counts
    else parts == counts + (if read.Err? then [Diag(ReadErrorText(ErrorReason(read.e)))] else [])
  }

  // The pieces are written. After any failure GNU removes the files that it created.
  ghost predicate Produced(
    writer: Writer, calls: Calls, before: FileSystem, input: Input, read: IOResult<Bytes>, text: Bytes,
    pieces: seq<Bytes>, missing: Missing, warnings: Bytes, after: FileSystem, report: Report)
  {
    exists writes: seq<Write> {:trigger Written(writer, before, pieces, writes)} ::
      Written(writer, before, pieces, writes) &&
      var last := writes[|writes| - 1];
      var closed: nat := if last.err == 0 then |writes| else |writes| - 1;
      var failed := last.err != 0 || missing.NoLine? || read.Err?;
      var created: nat := if !failed then 0
                          else if last.err != 0 && last.stage == WriteOpenFailed then closed else |writes|;
      exists counts: seq<Part>, parts: seq<Part>, notes: seq<Part>
        {:trigger Printing(input, read, text, pieces, missing, writes, counts, parts),
        Removed(writer, calls, created, last.after, after, notes)} ::
        Counted(pieces[..closed], counts) &&
        Printing(input, read, text, pieces, missing, writes, counts, parts) &&
        Removed(writer, calls, created, last.after, after, notes) &&
        report == Report([Diag(warnings)] + parts + notes, if failed then 1 else 0)
  }

  // A run whose PATTERNs GNU accepts.
  ghost predicate SplitRun(
    writer: Writer, calls: Calls, streams: TrustedStreamRequest -> TrustedStreamResult,
    stdinFile: IOResult<StandardFile>, fs: FileSystem, before: InputState, input: Input, numbers: seq<nat>,
    warnings: Bytes, after: InputState, fs2: FileSystem, report: Report)
  {
    exists overwritten: bool, read: IOResult<Bytes>, taken: InputState ::
      IsInput(calls, fs, stdinFile, input, OutputName(0), overwritten) &&
      Taken(fs, streams, input, overwritten, before, taken, read) && after.bytes == taken.bytes &&
      var probed := if overwritten && input.File? then C.ObservedOpenReadFileResultFields(fs, before, streams, input.path)
                    else read;
      if input.File? && C.ReadResultStage(probed) == OpenFailed then
        fs2 == fs && report == Rejected(OpenErrorText(C.QuoteafPathResult(input.path), ErrorReason(probed.e)), 1)
      else
        exists text: Bytes, pieces: seq<Bytes>, missing: Missing, clash: nat, lost: bool ::
          Usable(input, read, text) && Split(text, numbers, pieces, missing) &&
          Clash(calls, fs, stdinFile, input, |C.ReadResultData(read)|, |pieces|, clash) &&
          Loses(text, numbers, |pieces|, clash, lost) &&
          if lost then
            fs2 == fs && report == Rejected(warnings + ClashText(C.QuoteafPathResult(OutputName(clash))), 1)
          else Produced(writer, calls, fs, input, read, text, pieces, missing, warnings, fs2, report)
  }

  twostate predicate PreparedSpec(raw: CsplitCmdRaw, io: BenchIO.IO, report: Report)
    reads io.fsRegion, io.stdinRegion
  {
    if exists given | given in raw.digits :: !DigitsAccepted(given.text) then
      io.fs() == old(io.fs()) && io.stdin() == old(io.stdin()) && BadDigits(raw.digits, report)
    else if !raw.mode.ModeRun? then
      io.fs() == old(io.fs()) && io.stdin() == old(io.stdin()) &&
      report == Printed(Utf8.Encode(if raw.mode.ModeHelp? then HelpText else VersionText), 0)
    else if raw.digits != [] then
      io.fs() == old(io.fs()) && io.stdin() == old(io.stdin()) &&
      report == Rejected(CliText.UnsupportedOptionText("csplit", raw.digits[0].option), 1)
    else if |raw.operands| < 2 then
      io.fs() == old(io.fs()) && io.stdin() == old(io.stdin()) &&
      report == Rejected(if raw.operands == [] then MissingInputText()
                         else MissingPatternText(Quoted(raw.operands[0])), 1)
    else
      var input := InputOf(raw.operands[0]);
      var patterns := raw.operands[1..];
      exists numbers: seq<nat>, fault: Bytes, warnings: Bytes ::
        PatternsRead(patterns, numbers, fault) && Warned(patterns, numbers, warnings) &&
        if fault != [] then
          io.fs() == old(io.fs()) && io.stdin().bytes == old(io.stdin()).bytes &&
          Declined(old(io.fs()), old(io.trustedStreams()), old(io.stdin()), input, warnings + fault, report)
        else
          SplitRun(
            Writer(old(io.umask()), old(io.now()), old(io.credentials()), old(io.trustedFilesystem())),
            Calls(io.statusObservations(), old(io.trustedNativeFailures())), old(io.trustedStreams()),
            C.ObservedStandardFileResultFields(
              old(io.stdin()), old(io.stdout()), old(io.stderr()), old(io.trustedStreams()), StandardInput),
            old(io.fs()), old(io.stdin()), input, numbers, warnings, io.stdin(), io.fs(), report)
  }

  twostate predicate Spec(raw: CsplitCmdRaw, io: BenchIO.IO, exit: int)
    reads io.fsRegion, io.stdinRegion, io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  }
}
