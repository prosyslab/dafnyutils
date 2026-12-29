include "PasteSchema.dfy"
include "../../../core/Emission.dfy"
include "../../../core/InputFiles.dfy"
include "../../../core/Sequences.dfy"
include "../../../core/StringEscaping.dfy"

module PasteSpec {
  import BenchIO
  import C = IOContract
  import Errnos
  import StringEscaping
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened PasteSchema
  import opened Emission
  import opened InputFiles
  import opened Sequences

  function HelpText(): Bytes
  {
    "Usage: paste [OPTION]... [FILE]...\n"
    + "Write lines consisting of the sequentially corresponding lines from\n"
    + "each FILE, separated by TABs, to standard output.\n"
    + "The newline of every line except the line from the last file\n"
    + "is replaced with a TAB.\n"
    + "\n"
    + "With no FILE, or when FILE is -, read standard input.\n"
    + "\n"
    + "Mandatory arguments to long options are mandatory for short options too.\n"
    + "  -d, --delimiters=LIST\n"
    + "         reuse characters from LIST instead of TABs;\n"
    + "         backslash escapes are supported\n"
    + "  -s, --serial\n"
    + "         paste one file at a time instead of in parallel; the newline of\n"
    + "         every line except the last line in each file is replaced with a TAB\n"
    + "  -z, --zero-terminated\n"
    + "         line delimiter is NUL, not newline\n"
    + "      --help\n"
    + "         display this help and exit\n"
    + "      --version\n"
    + "         output version information and exit\n"
    + "\n"
    + "Report bugs to: bug-coreutils@gnu.org\n"
    + "GNU coreutils home page: <https://www.gnu.org/software/coreutils/>\n"
    + "General help using GNU software: <https://www.gnu.org/gethelp/>\n"
    + "Report any translation bugs to <https://translationproject.org/team/>\n"
    + "Full documentation <https://www.gnu.org/software/coreutils/paste>\n"
    + "or available locally via: info '(coreutils) paste invocation'\n"
  }

  function VersionText(): Bytes
  {
    "paste (GNU coreutils) 9.10.13-2cf49\n"
    + "Copyright (C) 2026 Free Software Foundation, Inc.\n"
    + "License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.\n"
    + "This is free software: you are free to change and redistribute it.\n"
    + "There is NO WARRANTY, to the extent permitted by law.\n"
    + "\n"
    + "Written by David M. Ihnat and David MacKenzie.\n"
  }

  const OnWriteError := OutputFailure("paste: write error", 1, AtExit)

  // The delimiter list as GNU reads it. -d "" stands for "\0".
  function DelimiterList(raw: PasteCmdRaw): Bytes
  {
    Utf8.Encode(if raw.delimiters.None? then "\t" else if raw.delimiters.value == "" then "\\0" else raw.delimiters.value)
  }

  // One delimiter as it is written in the list: a byte, or a backslash and a byte.
  datatype Token = Plain(byte: RawByte) | Escape(byte: RawByte)

  function Written(token: Token): Bytes
  {
    if token.Plain? then [token.byte] else ['\\', token.byte]
  }

  // The bytes that a token puts between two fields. "\0" puts nothing there.
  function Delimiter(token: Token): Bytes
  {
    if token.Plain? then [token.byte]
    else
      match token.byte
      case '0' => []
      case 'n' => ['\n']
      case 't' => ['\t']
      case 'b' => [8 as char]
      case 'f' => [12 as char]
      case 'r' => ['\r']
      case 'v' => [11 as char]
      case _ => [token.byte]
  }

  function WrittenTokens(tokens: seq<Token>): seq<Bytes>
  {
    seq(|tokens|, i requires 0 <= i < |tokens| => Written(tokens[i]))
  }

  // `tokens` are the list from left to right. An `unfinished` list ends in a backslash that no byte follows.
  predicate Tokens(list: Bytes, tokens: seq<Token>, unfinished: bool)
  {
    (forall token | token in tokens :: token.Plain? ==> token.byte != '\\') &&
    list == Concat(WrittenTokens(tokens)) + (if unfinished then ['\\'] else [])
  }

  function Delimiters(tokens: seq<Token>): seq<Bytes>
  {
    seq(|tokens|, i requires 0 <= i < |tokens| => Delimiter(tokens[i]))
  }

  // GNU writes the list with C quoting if it holds a ':', a '"' or a byte that is not printable.
  function QuotedList(list: Bytes): Bytes
  {
    if exists i | 0 <= i < |list| :: list[i] == ':' || list[i] == '"' || !StringEscaping.SpecCPrintableByte(list[i])
    then StringEscaping.SpecDoubleQuote(list)
    else list
  }

  function UnfinishedListText(list: Bytes): Bytes
  {
    "paste: delimiter list ends with an unescaped backslash: " + QuotedList(list) + "\n"
  }

  function InputErrorText(input: Input, reason: string): Bytes
  {
    "paste: " + StringEscaping.SpecQuoteFBytes(if input.Stdin? then "-" else Utf8.Encode(input.path)) + ": " +
    Utf8.Encode(reason) + "\n"
  }

  const ClosedStdinText: Bytes := "paste: standard input is closed\n"

  ghost function Diagnostic(input: Input, result: IOResult<Bytes>): Bytes
  {
    if result.Err? then InputErrorText(input, ErrorReason(result.e)) else []
  }

  // The input could not be opened, so nothing of it was read.
  predicate OpenError(result: IOResult<Bytes>)
  {
    C.ReadResultStage(result) == FileReadStage.OpenFailed
  }

  // The standard input descriptor was closed when the program started.
  predicate Closed(stdinFile: IOResult<StandardFile>)
  {
    stdinFile.Err? && C.IOErrorErrno(stdinFile.e) == Errnos.EBADF
  }

  // GNU closes standard input at the end if it was an operand. That fails if the descriptor was never open.
  ghost function ClosingText(inputs: seq<Input>, stdinFile: IOResult<StandardFile>): Bytes
  {
    if Stdin in inputs && Closed(stdinFile)
    then InputErrorText(Stdin, C.CLocaleErrnoTextResult(Errnos.EBADF))
    else []
  }

  function Terminated(lines: seq<Bytes>, end: RawByte): seq<Bytes>
  {
    seq<Bytes>(|lines|, i requires 0 <= i < |lines| => lines[i] + [end])
  }

  // Each line of `data` without its terminator. GNU treats an unterminated last line like the others.
  predicate LinesOf(data: Bytes, end: RawByte, lines: seq<Bytes>)
  {
    (forall line | line in lines :: end !in line) &&
    Concat(Terminated(lines, end)) == data + (if data == [] || data[|data| - 1] == end then [] else [end])
  }

  // The "-" operands of a parallel run share standard input line by line. The one that has `first` others
  // before it, of `count` in all, gets the lines first, first + count, and so on.
  predicate Share(lines: seq<Bytes>, first: nat, count: nat, share: seq<Bytes>)
  {
    (forall k: nat | k < |share| :: first + k * count < |lines| && share[k] == lines[first + k * count]) &&
    |lines| <= first + |share| * count
  }

  // Each field after the delimiter that comes before it. The delimiters start again from the first when all
  // are used.
  function Spaced(fields: seq<Bytes>, delims: seq<Bytes>): seq<Bytes>
    requires delims != []
  {
    seq<Bytes>(|fields|, i requires 0 <= i < |fields| => (if i == 0 then [] else delims[(i - 1) % |delims|]) + fields[i])
  }

  // The fields with a delimiter between each two.
  function Joined(fields: seq<Bytes>, delims: seq<Bytes>): Bytes
    requires delims != []
  {
    Concat(Spaced(fields, delims))
  }

  // Output line `row` of a parallel run: line `row` of every input, or nothing for an input that has ended.
  ghost function Row(lines: seq<seq<Bytes>>, delims: seq<Bytes>, end: RawByte, row: nat): Bytes
    requires delims != []
  {
    Joined(seq(|lines|, i requires 0 <= i < |lines| => if row < |lines[i]| then lines[i][row] else []), delims) + [end]
  }

  // The diagnostic of each input that has `row` lines.
  ghost function Ending(
    inputs: seq<Input>, results: seq<IOResult<Bytes>>, lines: seq<seq<Bytes>>, row: nat
  ): seq<Bytes>
    requires |inputs| == |results| == |lines|
  {
    seq<Bytes>(|inputs|, i requires 0 <= i < |inputs| =>
      if |lines[i]| == row then Diagnostic(inputs[i], results[i]) else [])
  }

  // GNU reports a read error when the input ends, so after `row` output lines.
  ghost function ErrorsAt(
    inputs: seq<Input>, results: seq<IOResult<Bytes>>, lines: seq<seq<Bytes>>, row: nat
  ): Bytes
    requires |inputs| == |results| == |lines|
  {
    Concat(Ending(inputs, results, lines, row))
  }

  function ExitStatus(results: seq<IOResult<Bytes>>, closing: Bytes): int
  {
    if closing != [] || exists i | 0 <= i < |results| :: results[i].Err? then 1 else 0
  }

  // The report of a parallel run whose inputs have the lines `lines`. There is one output line for each line of
  // the longest input.
  ghost predicate MergedReport(
    inputs: seq<Input>, results: seq<IOResult<Bytes>>, lines: seq<seq<Bytes>>, delims: seq<Bytes>, end: RawByte,
    closing: Bytes, report: Report
  )
    requires |inputs| == |results| == |lines| && delims != []
  {
    exists rows: nat ::
      (forall i | 0 <= i < |lines| :: |lines[i]| <= rows) && (exists i | 0 <= i < |lines| :: |lines[i]| == rows) &&
      |report.parts| == 2 * rows + 1 &&
      (forall row: nat | row < rows ::
         report.parts[2 * row] == Diag(ErrorsAt(inputs, results, lines, row)) &&
         report.parts[2 * row + 1] == Out(Row(lines, delims, end, row))) &&
      report.parts[2 * rows] == Diag(ErrorsAt(inputs, results, lines, rows) + closing) &&
      report.exit == ExitStatus(results, closing)
  }

  // The report of -s: each input gives one output line, followed by its read error. An input that could not be
  // opened gives no line.
  ghost predicate SerialReport(
    inputs: seq<Input>, results: seq<IOResult<Bytes>>, lines: seq<seq<Bytes>>, delims: seq<Bytes>, end: RawByte,
    closing: Bytes, report: Report
  )
    requires |inputs| == |results| == |lines| && delims != []
  {
    |report.parts| == 2 * |inputs| + 1 &&
    (forall i: nat | i < |inputs| ::
       report.parts[2 * i] == Out(if OpenError(results[i]) then [] else Joined(lines[i], delims) + [end]) &&
       report.parts[2 * i + 1] == Diag(Diagnostic(inputs[i], results[i]))) &&
    report.parts[2 * |inputs|] == Diag(closing) &&
    report.exit == ExitStatus(results, closing)
  }

  // The FILE operands, in order.
  function FileInputs(inputs: seq<Input>): (files: seq<Input>)
  {
    if inputs == [] then []
    else FileInputs(inputs[..|inputs| - 1]) + (if inputs[|inputs| - 1].File? then [inputs[|inputs| - 1]] else [])
  } by method {
    files := [];
    for i := 0 to |inputs|
      invariant files == FileInputs(inputs[..i])
    {
      assert inputs[..i + 1][..i] == inputs[..i];
      if inputs[i].File? {
        files := files + [inputs[i]];
      }
    }
    assert inputs[..|inputs|] == inputs;
  }

  // The number of "-" operands before operand `i`.
  function StdinBefore(inputs: seq<Input>, i: nat): nat
    requires i <= |inputs|
  {
    multiset(inputs[..i])[Stdin]
  }

  // One stat of the FILE operand `file` says whether it names the stream behind standard input: the pipe, socket
  // or terminal that `stdinFile` reports.
  ghost predicate NamesStdinStream(
    statuses: StatusTimeObservations, failures: NativeFailureRequest -> int, fs: FileSystem,
    stdinFile: IOResult<StandardFile>, file: Input, onStdin: bool
  )
  {
    file.File? &&
    if stdinFile.Ok? && stdinFile.v.position.Unseekable? then
      exists ordinal: nat, ok: bool, status: FileStatus, err: int ::
        C.ObservedNativeFileStatusContractFields(statuses, failures, ordinal, fs, file.path, true, ok, status, err) &&
        onStdin == (ok && status.hostKey == stdinFile.v.hostKey)
    else !onStdin
  }

  // A FILE operand before standard input is read: a name of its stream is only opened, another file is read.
  ghost predicate FileOpened(
    file: Input, onStdin: bool, fs: FileSystem, streams: TrustedStreamRequest -> TrustedStreamResult,
    before: InputState, after: InputState, result: IOResult<Bytes>
  )
  {
    if onStdin then
      file.File? && after == C.InputAfterFileRead(before) &&
      result == C.ObservedOpenReadFileResultFields(fs, before, streams, file.path)
    else InputRead(file, fs, streams, before, after, result)
  }

  ghost predicate FilesOpened(
    files: seq<Input>, onStdin: seq<bool>, fs: FileSystem, streams: TrustedStreamRequest -> TrustedStreamResult,
    before: InputState, after: InputState, results: seq<IOResult<Bytes>>
  )
  {
    |results| == |files| == |onStdin| &&
    exists states: seq<InputState> ::
      |states| == |files| + 1 && states[0] == before && states[|files|] == after &&
      forall i: nat | i < |files| :: FileOpened(files[i], onStdin[i], fs, streams, states[i], states[i + 1], results[i])
  }

  // "-" and the names of its stream take from standard input, one read for each in operand order. `onStdin` and
  // `files` have one element for each FILE operand; `stdinReads` has one for each operand that reads that stream.
  ghost predicate InOperandOrder(
    inputs: seq<Input>, onStdin: seq<bool>, files: seq<IOResult<Bytes>>, stdinReads: seq<IOResult<Bytes>>,
    results: seq<IOResult<Bytes>>
  )
  {
    |results| == |inputs| && |onStdin| == |files| &&
    forall i: nat | i < |inputs| ::
      var dashes := StdinBefore(inputs, i);
      dashes <= i && i - dashes <= |files| &&
      var file := i - dashes;
      var turn := dashes + multiset(onStdin[..file])[true];
      if inputs[i].Stdin? || (file < |files| && onStdin[file]) then
        turn < |stdinReads| && results[i] == stdinReads[turn]
      else file < |files| && results[i] == files[file]
  }

  // What the "-" operands got.
  function DashTexts(inputs: seq<Input>, results: seq<IOResult<Bytes>>): seq<Bytes>
    requires |inputs| == |results|
  {
    seq(|inputs|, i requires 0 <= i < |inputs| => if inputs[i].Stdin? then C.ReadResultData(results[i]) else [])
  }

  // A parallel run whose FILE operands were all opened with the results `files`, and whose reads of standard input
  // gave `stdinReads`.
  ghost predicate Merged(
    raw: PasteCmdRaw, onStdin: seq<bool>, files: seq<IOResult<Bytes>>, stdinReads: seq<IOResult<Bytes>>,
    delims: seq<Bytes>, closing: Bytes, report: Report
  )
    requires delims != []
  {
    var inputs := InputsOf(raw.operands);
    var end: RawByte := if raw.zeroTerminated then '\0' else '\n';
    exists results: seq<IOResult<Bytes>>, shared: seq<Bytes>, lines: seq<seq<Bytes>> ::
      InOperandOrder(inputs, onStdin, files, stdinReads, results) &&
      LinesOf(Concat(DashTexts(inputs, results)), end, shared) &&
      |lines| == |inputs| &&
      (forall i: nat | i < |inputs| ::
         if inputs[i].Stdin? then Share(shared, StdinBefore(inputs, i), multiset(inputs)[Stdin], lines[i])
         else LinesOf(C.ReadResultData(results[i]), end, lines[i])) &&
      MergedReport(inputs, results, lines, delims, end, closing, report)
  }

  // GNU opens all FILE operands before it reads anything, so it reads nothing if one of them cannot be opened.
  // Beside "-", a FILE that names the stream of standard input takes from it in operand order.
  ghost predicate ParallelRun(
    raw: PasteCmdRaw, fs: FileSystem, streams: TrustedStreamRequest -> TrustedStreamResult,
    statuses: StatusTimeObservations, failures: NativeFailureRequest -> int, before: InputState,
    after: InputState, stdinFile: IOResult<StandardFile>, delims: seq<Bytes>, report: Report
  )
    requires delims != []
  {
    var inputs := InputsOf(raw.operands);
    var files := FileInputs(inputs);
    exists onStdin: seq<bool>, opens: seq<IOResult<Bytes>>, afterOpens: InputState ::
      |opens| <= |files| && |onStdin| == |opens| &&
      (forall k: nat | k < |opens| ::
         if Stdin in inputs then NamesStdinStream(statuses, failures, fs, stdinFile, files[k], onStdin[k])
         else !onStdin[k]) &&
      FilesOpened(files[..|opens|], onStdin, fs, streams, before, afterOpens, opens) &&
      (forall k: nat | k + 1 < |opens| :: !OpenError(opens[k])) &&
      if |opens| > 0 && OpenError(opens[|opens| - 1]) then
        after.bytes == before.bytes &&
        report == Rejected(Diagnostic(files[|opens| - 1], opens[|opens| - 1]), 1)
      else
        |opens| == |files| &&
        if files != [] && Stdin in inputs && Closed(stdinFile) then
          after.bytes == before.bytes && report == Rejected(ClosedStdinText, 1)
        else
          exists stdinReads: seq<IOResult<Bytes>>, read: InputState ::
            InputsRead(
              seq(multiset(inputs)[Stdin] + multiset(onStdin)[true], _ => Stdin), fs, streams, afterOpens, read,
              stdinReads) &&
            after.bytes == read.bytes &&
            Merged(raw, onStdin, opens, stdinReads, delims, ClosingText(inputs, stdinFile), report)
  }

  // -s reads one operand after another.
  ghost predicate SerialRun(
    raw: PasteCmdRaw, fs: FileSystem, streams: TrustedStreamRequest -> TrustedStreamResult, before: InputState,
    after: InputState, stdinFile: IOResult<StandardFile>, delims: seq<Bytes>, report: Report
  )
    requires delims != []
  {
    var inputs := InputsOf(raw.operands);
    var end: RawByte := if raw.zeroTerminated then '\0' else '\n';
    exists results: seq<IOResult<Bytes>>, read: InputState, lines: seq<seq<Bytes>> ::
      InputsRead(inputs, fs, streams, before, read, results) && after.bytes == read.bytes &&
      |lines| == |inputs| &&
      (forall i: nat | i < |inputs| :: LinesOf(C.ReadResultData(results[i]), end, lines[i])) &&
      SerialReport(inputs, results, lines, delims, end, ClosingText(inputs, stdinFile), report)
  }

  twostate predicate PreparedSpec(raw: PasteCmdRaw, io: BenchIO.IO, report: Report)
    reads io.stdinRegion
  {
    if raw.mode.ModeRun? then
      var list := DelimiterList(raw);
      exists tokens: seq<Token>, unfinished: bool ::
        Tokens(list, tokens, unfinished) &&
        if unfinished then
          io.stdin().bytes == old(io.stdin()).bytes && report == Rejected(UnfinishedListText(list), 1)
        else
          var delims := Delimiters(tokens);
          var stdinFile := C.ObservedStandardFileResultFields(
                             old(io.stdin()), old(io.stdout()), old(io.stderr()), old(io.trustedStreams()), StandardInput);
          delims != [] &&
          if raw.serial then
            SerialRun(raw, old(io.fs()), old(io.trustedStreams()), old(io.stdin()), io.stdin(), stdinFile,
                      delims, report)
          else
            ParallelRun(raw, old(io.fs()), old(io.trustedStreams()), io.statusObservations(),
                        old(io.trustedNativeFailures()), old(io.stdin()), io.stdin(), stdinFile, delims, report)
    else
      io.stdin().bytes == old(io.stdin()).bytes &&
      report == Printed(if raw.mode.ModeHelp? then HelpText() else VersionText(), 0)
  }

  twostate predicate Spec(raw: PasteCmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdinRegion, io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  }
}
