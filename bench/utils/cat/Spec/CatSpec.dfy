include "CatSchema.dfy"
include "../../../core/Decimal.dfy"
include "../../../core/Emission.dfy"
include "../../../core/InputFiles.dfy"
include "../../../core/Sequences.dfy"
include "../../../core/StringEscaping.dfy"

module CatSpec {
  import BenchIO
  import C = IOContract
  import Decimal
  import Errnos
  import Result = Results
  import StringEscaping
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened CatSchema
  import opened Emission
  import opened InputFiles
  import opened Sequences

  function HelpText(): Bytes
  {
    "Usage: cat [OPTION]... [FILE]...\n"
    + "Concatenate FILE(s) to standard output.\n"
    + "\n"
    + "With no FILE, or when FILE is -, read standard input.\n"
    + "  -A, --show-all           equivalent to -vET\n"
    + "  -b, --number-nonblank    number nonempty output lines, overrides -n\n"
    + "  -e                       equivalent to -vE\n"
    + "  -E, --show-ends          display $ or ^M$ at end of each line\n"
    + "  -n, --number             number all output lines\n"
    + "  -s, --squeeze-blank      suppress repeated empty output lines\n"
    + "  -t                       equivalent to -vT\n"
    + "  -T, --show-tabs          display TAB characters as ^I\n"
    + "  -u                       (ignored)\n"
    + "  -v, --show-nonprinting   use ^ and M- notation, except for LFD and TAB\n"
    + "      --help\n"
    + "         display this help and exit\n"
    + "      --version\n"
    + "         output version information and exit\n"
    + "\n"
    + "Examples:\n"
    + "  cat f - g  Output f's contents, then standard input, then g's contents.\n"
    + "  cat        Copy standard input to standard output.\n"
    + "\n"
    + "Report bugs to: bug-coreutils@gnu.org\n"
    + "GNU coreutils home page: <https://www.gnu.org/software/coreutils/>\n"
    + "General help using GNU software: <https://www.gnu.org/gethelp/>\n"
    + "Report any translation bugs to <https://translationproject.org/team/>\n"
    + "Full documentation <https://www.gnu.org/software/coreutils/cat>\n"
    + "or available locally via: info '(coreutils) cat invocation'\n"
  }

  function VersionText(): Bytes
  {
    "cat (GNU coreutils) 9.10.13-2cf49\n"
    + "Copyright (C) 2026 Free Software Foundation, Inc.\n"
    + "License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.\n"
    + "This is free software: you are free to change and redistribute it.\n"
    + "There is NO WARRANTY, to the extent permitted by law.\n"
    + "\n"
    + "Written by Torbjorn Granlund and Richard M. Stallman.\n"
  }

  const OnWriteError := OutputFailure("cat: write error", 1, AtOnce)

  function QuotedName(input: Input): Bytes
  {
    StringEscaping.SpecQuoteFBytes(if input.Stdin? then "-" else Utf8.Encode(input.path))
  }

  function InputErrorText(input: Input, reason: string): Bytes
  {
    "cat: " + QuotedName(input) + ": " + Utf8.Encode(reason) + "\n"
  }

  function RefusedText(input: Input): Bytes
  {
    "cat: " + QuotedName(input) + ": input file is output file\n"
  }

  function OutputStatusText(reason: string): Bytes
  {
    "cat: standard output: " + Utf8.Encode(reason) + "\n"
  }

  function CloseInputText(reason: string): Bytes
  {
    "cat: closing standard input: " + Utf8.Encode(reason) + "\n"
  }

  // The byte at `p` starts a line.
  predicate LineStart(data: Bytes, p: nat)
    requires p < |data|
  {
    p == 0 || data[p - 1] == '\n'
  }

  // The byte at `p` is an empty line.
  predicate EmptyLine(data: Bytes, p: nat)
    requires p < |data|
  {
    data[p] == '\n' && LineStart(data, p)
  }

  // -s removes an empty line after another one.
  predicate Squeezed(cmd: CatCmdRaw, data: Bytes, p: nat)
    requires p < |data|
  {
    cmd.squeezeBlank && 0 < p && EmptyLine(data, p) && EmptyLine(data, p - 1)
  }

  // A line number comes before the byte at `p`.
  predicate Numbered(cmd: CatCmdRaw, data: Bytes, p: nat)
    requires p < |data|
  {
    LineStart(data, p) && !Squeezed(cmd, data, p) &&
    (cmd.number.NumberAll? || (cmd.number.NumberNonBlank? && data[p] != '\n'))
  }

  function NumberText(number: nat): Bytes
  {
    var digits := Utf8.Encode(Decimal.NatText(number));
    (if |digits| < 6 then seq(6 - |digits|, _ => ' ') else []) + digits + "\t"
  }

  // The -v notation of a byte other than TAB and newline.
  function PrintableText(ch: RawByte): Bytes
  {
    var code := ch as int;
    if code < 32 then ['^', (code + 64) as char]
    else if code < 127 then [ch]
    else if code == 127 then "^?"
    else "M-" + PrintableText((code - 128) as char)
  }

  function ByteText(cmd: CatCmdRaw, ch: RawByte, beforeNewline: bool): Bytes
  {
    if ch == '\t' then if cmd.showTabs then "^I" else "\t"
    else if cmd.showNonPrinting then PrintableText(ch)
    else if ch == '\r' && cmd.showEnds && beforeNewline then "^M"
    else [ch]
  }

  // What cat prints for the byte at `p` of the whole input `data`.
  ghost function PrintedByte(cmd: CatCmdRaw, data: Bytes, p: nat): Bytes
    requires p < |data|
  {
    if Squeezed(cmd, data, p) then []
    else
      (if Numbered(cmd, data, p) then NumberText(|set q: nat | q <= p && Numbered(cmd, data, q)|) else []) +
      (if data[p] == '\n' then (if cmd.showEnds then "$\n" else "\n")
       else ByteText(cmd, data[p], p + 1 < |data| && data[p + 1] == '\n'))
  }

  // What cat prints for `text` when the input before it is `before` and the input after it is `after`.
  ghost predicate Rendered(cmd: CatCmdRaw, before: Bytes, text: Bytes, after: Bytes, output: Bytes)
  {
    exists pieces: seq<Bytes> ::
      |pieces| == |text| && output == Concat(pieces) &&
      forall k: nat | k < |text| :: pieces[k] == PrintedByte(cmd, before + text + after, |before| + k)
  }

  // What cat prints for each byte of `data` when no byte follows it.
  ghost function PiecesAlone(cmd: CatCmdRaw, data: Bytes): seq<Bytes>
  {
    seq(|data|, p requires 0 <= p < |data| => PrintedByte(cmd, data, p))
  }

  // The number of bytes written when the inputs so far gave `data`. -E holds a final CR back until it has seen
  // the next byte.
  ghost function Written(cmd: CatCmdRaw, data: Bytes): int
  {
    |Concat(PiecesAlone(cmd, data))| -
    if cmd.showEnds && !cmd.showNonPrinting && data != [] && data[|data| - 1] == '\r' then 1 else 0
  }

  // GNU refuses an input that is the file of standard output if its next byte, at `offset`, comes before the next
  // byte of the output. FIFOs and sockets are exempt, and a character device keeps its offset when it is written.
  predicate IsOutputFile(kind: FileKind, hostKey: HostInodeKey, offset: nat, output: StandardFile, written: int)
  {
    !kind.FifoKind? && !kind.SocketKind? && hostKey == output.hostKey && output.position.AtOffset? &&
    offset < output.position.offset + if output.kind.CharacterDeviceKind? then 0 else written
  }

  // What one input gives: the result of reading it, or the refusal.
  datatype Outcome = Taken(result: IOResult<Bytes>) | Refused

  // What the run can observe, as it is when the run starts.
  datatype Start = Start(
    fs: FileSystem,
    streams: TrustedStreamRequest -> TrustedStreamResult,
    status: StatusTimeObservations,
    failures: NativeFailureRequest -> int,
    output: StandardFile,
    stdinFile: IOResult<StandardFile>
  )

  // One stat call on the file that `path` reaches gave these results.
  ghost predicate StatusTaken(start: Start, path: Path, ok: bool, status: FileStatus, err: int)
  {
    exists ordinal: nat ::
      C.ObservedNativeFileStatusContractFields(
        start.status, start.failures, ordinal, start.fs, path, true, ok, status, err)
  }

  // Input `input` gave `outcome` and left standard input as `after`. The earlier inputs delivered `data`, with
  // `consumed` bytes of it from standard input. A refused standard input is not read.
  ghost predicate InputTaken(
    cmd: CatCmdRaw, start: Start, input: Input, data: Bytes, consumed: nat,
    before: InputState, after: InputState, outcome: Outcome
  )
  {
    match input
    case Stdin =>
      (match start.stdinFile
       case Err(error) => outcome == Taken(Result.Err(error)) && after == before
       case Ok(file) =>
         if file.position.AtOffset? &&
            IsOutputFile(file.kind, file.hostKey, file.position.offset + consumed, start.output, Written(cmd, data))
         then outcome == Refused && after == before
         else outcome.Taken? && InputRead(input, start.fs, start.streams, before, after, outcome.result))
    case File(path) =>
      after == C.InputAfterFileRead(before) &&
      exists ok: bool, status: FileStatus, err: int ::
        StatusTaken(start, path, ok, status, err) &&
        if ok && IsOutputFile(status.kind, status.hostKey, 0, start.output, Written(cmd, data)) then
          var probe := C.ObservedOpenReadFileResultFields(start.fs, before, start.streams, path);
          outcome == (if C.ReadResultStage(probe) == OpenFailed then Taken(probe) else Refused)
        else
          var read := C.ObservedReadFileResultFields(start.fs, before, start.streams, path);
          outcome ==
          if !ok && C.ReadResultStage(read) != OpenFailed
          then Taken(Result.Err(NativeFailure(err, C.CLocaleErrnoTextResult(err))))
          else Taken(read)
  }

  // The data that an input adds to what cat prints.
  function DataOf(outcome: Outcome): Bytes
  {
    if outcome.Taken? then C.ReadResultData(outcome.result) else []
  }

  function Delivered(outcomes: seq<Outcome>): seq<Bytes>
  {
    seq(|outcomes|, i requires 0 <= i < |outcomes| => DataOf(outcomes[i]))
  }

  // What each of the first inputs took from standard input.
  function FromStdin(inputs: seq<Input>, texts: seq<Bytes>): seq<Bytes>
    requires |texts| <= |inputs|
  {
    seq(|texts|, i requires 0 <= i < |texts| => if inputs[i].Stdin? then texts[i] else [])
  }

  // outcomes[i] is what inputs[i] gave, in this order.
  ghost predicate InputsTaken(
    cmd: CatCmdRaw, start: Start, inputs: seq<Input>, before: InputState, after: InputState, outcomes: seq<Outcome>
  )
  {
    |outcomes| == |inputs| &&
    exists states: seq<InputState> ::
      |states| == |inputs| + 1 && states[0] == before && states[|inputs|] == after &&
      forall i: nat {:trigger outcomes[i]} | i < |inputs| ::
        InputTaken(cmd, start, inputs[i], Concat(Delivered(outcomes[..i])),
                   |Concat(FromStdin(inputs, Delivered(outcomes[..i])))|, states[i], states[i + 1], outcomes[i])
  }

  ghost function Diagnostic(input: Input, outcome: Outcome): Bytes
  {
    match outcome
    case Refused => RefusedText(input)
    case Taken(result) => if result.Err? then InputErrorText(input, ErrorReason(result.e)) else []
  }

  predicate Failed(outcome: Outcome)
  {
    outcome.Refused? || outcome.result.Err?
  }

  // GNU closes standard input at the end if it was an operand. That fails if the descriptor was never open.
  ghost function ClosingWrites(inputs: seq<Input>, stdinFile: IOResult<StandardFile>): seq<Part>
  {
    if Stdin in inputs && stdinFile.Err? && C.IOErrorErrno(stdinFile.e) == Errnos.EBADF
    then [Diag(CloseInputText(C.CLocaleErrnoTextResult(Errnos.EBADF)))]
    else []
  }

  // The two writes for input `i`: its data, then its diagnostic.
  ghost predicate InputWrites(cmd: CatCmdRaw, outcomes: seq<Outcome>, i: nat, output: Part, diagnostic: Part)
    requires i < |outcomes| == |InputsOf(cmd.operands)|
  {
    var texts := Delivered(outcomes);
    output.Out? &&
    Rendered(cmd, Concat(texts[..i]), texts[i], Concat(texts[i + 1..]), output.text) &&
    diagnostic == Diag(Diagnostic(InputsOf(cmd.operands)[i], outcomes[i]))
  }

  // The report of a run whose inputs gave `outcomes` and that ends with the writes `closing`.
  ghost predicate RunReport(cmd: CatCmdRaw, outcomes: seq<Outcome>, closing: seq<Part>, report: Report)
    requires |outcomes| == |InputsOf(cmd.operands)|
  {
    |report.parts| == 2 * |outcomes| + |closing| &&
    report.parts[2 * |outcomes|..] == closing &&
    (forall i: nat {:trigger outcomes[i]} | i < |outcomes| ::
       InputWrites(cmd, outcomes, i, report.parts[2 * i], report.parts[2 * i + 1])) &&
    report.exit == if closing != [] || exists i: nat | i < |outcomes| :: Failed(outcomes[i]) then 1 else 0
  }

  // The run after cat has seen that `output` is behind standard output.
  twostate predicate RunSpec(raw: CatCmdRaw, io: BenchIO.IO, output: StandardFile, report: Report)
    reads io.stdinRegion
  {
    var start := Start(
                   old(io.fs()), old(io.trustedStreams()), io.statusObservations(), old(io.trustedNativeFailures()), output,
                   C.ObservedStandardFileResultFields(
                     old(io.stdin()), old(io.stdout()), old(io.stderr()), old(io.trustedStreams()), StandardInput));
    var inputs := InputsOf(raw.operands);
    exists outcomes: seq<Outcome>, after: InputState ::
      InputsTaken(raw, start, inputs, old(io.stdin()), after, outcomes) &&
      io.stdin().bytes == after.bytes &&
      RunReport(raw, outcomes, ClosingWrites(inputs, start.stdinFile), report)
  }

  twostate predicate PreparedSpec(raw: CatCmdRaw, io: BenchIO.IO, report: Report)
    reads io.stdinRegion
  {
    if raw.mode.ModeRun? then
      match C.ObservedStandardFileResultFields(
          old(io.stdin()), old(io.stdout()), old(io.stderr()), old(io.trustedStreams()), StandardOutput)
      case Err(error) =>
        io.stdin().bytes == old(io.stdin()).bytes && report == Rejected(OutputStatusText(ErrorReason(error)), 1)
      case Ok(output) => RunSpec(raw, io, output, report)
    else
      io.stdin().bytes == old(io.stdin()).bytes &&
      report == Printed(if raw.mode.ModeHelp? then HelpText() else VersionText(), 0)
  }

  twostate predicate Spec(raw: CatCmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdinRegion, io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  }
}
