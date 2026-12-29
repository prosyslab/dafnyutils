include "../Proof/NlProof.dfy"
include "../Spec/NlSpec.dfy"

module NlCore {
  import BenchIO
  import C = IOContract
  import CliText
  import Decimal
  import Errnos
  import Result = Results
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened NlProof
  import opened NlSchema
  import opened NlSpec
  import opened Emission
  import opened InputFiles
  import opened Sequences

  method SplitLines(text: Bytes) returns (lines: seq<Bytes>)
    ensures LinesOf(text, lines)
  {
    hide *;
    reveal LinesOf, Concat;
    lines := [];
    var start := 0;
    assert Terminated([]) == [] by {
      reveal Terminated;
    }
    for i := 0 to |text|
      invariant start <= i
      invariant start == 0 || text[start - 1] == '\n'
      invariant '\n' !in text[start..i]
      invariant forall line | line in lines :: '\n' !in line
      invariant Concat(Terminated(lines)) == text[..start]
    {
      if text[i] == '\n' {
        TerminatedSnoc(lines, text[start..i]);
        assert text[..i + 1] == text[..start] + text[start..i] + ['\n'];
        lines := lines + [text[start..i]];
        start := i + 1;
      } else {
        assert text[start..i + 1] == text[start..i] + [text[i]];
      }
    }
    if start < |text| {
      TerminatedSnoc(lines, text[start..]);
      assert text[start..] == text[start..|text|];
      assert text + ['\n'] == text[..start] + text[start..] + ['\n'];
      assert text[|text| - 1] == text[start..][|text| - 1 - start];
      lines := lines + [text[start..]];
    } else {
      assert text[..start] == text;
    }
  }

  // The number of bytes of an input that nl reads.
  method ReadLength(result: IOResult<Bytes>) returns (length: nat)
    ensures var data := C.ReadResultData(result);
            length <= |data| &&
            if CutShort(result) then (length == 0 || data[length - 1] == '\n') && '\n' !in data[length..]
            else length == |data|
  {
    var data := C.ReadResultData(result);
    length := |data|;
    if CutShort(result) {
      while length > 0 && data[length - 1] != '\n'
        invariant length <= |data|
        invariant '\n' !in data[length..]
      {
        assert data[length - 1..] == [data[length - 1]] + data[length..];
        length := length - 1;
      }
    }
  }

  method SplitInput(result: IOResult<Bytes>) returns (lines: seq<Bytes>)
    ensures InputLines(result, lines)
  {
    var length := ReadLength(result);
    lines := SplitLines(C.ReadResultData(result)[..length]);
  }

  method SplitInputs(results: seq<IOResult<Bytes>>) returns (lines: seq<seq<Bytes>>)
    ensures |lines| == |results|
    ensures forall i: nat | i < |results| :: InputLines(results[i], lines[i])
  {
    lines := [];
    for i := 0 to |results|
      invariant |lines| == i
      invariant forall j: nat | j < i :: InputLines(results[j], lines[j])
    {
      var own := SplitInput(results[i]);
      lines := lines + [own];
    }
  }

  method ReadAll(inputs: seq<Input>, io: BenchIO.IO) returns (results: seq<IOResult<Bytes>>)
    modifies io.stdinRegion
    ensures InputsRead(inputs, io.fs(), io.trustedStreams(), old(io.stdin()), io.stdin(), results)
  {
    results := [];
    ghost var states := [io.stdin()];
    for i := 0 to |inputs|
      invariant |results| == i && |states| == i + 1
      invariant states[0] == old(io.stdin()) && states[i] == io.stdin()
      invariant forall j: nat | j < i ::
          InputRead(inputs[j], io.fs(), io.trustedStreams(), states[j], states[j + 1], results[j])
    {
      var result;
      match inputs[i] {
        case Stdin => result := io.ReadStdin();
        case File(path) => result := io.ReadFile(path);
      }
      results := results + [result];
      states := states + [io.stdin()];
    }
  }

  method HasSectionLine(lines: seq<seq<Bytes>>) returns (found: bool)
    ensures found == exists i, line | 0 <= i < |lines| && line in lines[i] :: SectionLine(line)
  {
    found := false;
    for i := 0 to |lines|
      invariant found == exists j, line | 0 <= j < i && line in lines[j] :: SectionLine(line)
    {
      for k := 0 to |lines[i]|
        invariant found == ((exists j, line | 0 <= j < i && line in lines[j] :: SectionLine(line)) ||
                            exists m | 0 <= m < k :: SectionLine(lines[i][m]))
      {
        if SectionLine(lines[i][k]) {
          found := true;
        }
      }
      assert forall line | line in lines[i] :: exists m | 0 <= m < |lines[i]| :: lines[i][m] == line;
    }
  }

  // Prints one line. `number` is the number that the line gets if it is numbered.
  method Line(raw: NlCmdRaw, ghost earlier: seq<Bytes>, number: nat, line: Bytes) returns (output: Bytes, next: nat)
    requires number == NextNumber(raw, earlier)
    ensures output == OutputLine(raw, earlier, line)
    ensures next == NextNumber(raw, earlier + [line])
  {
    NextNumberSnoc(raw, earlier, line);
    var separator := Separator(raw);
    if NumbersLine(raw, line) {
      output := NumberText(NumberFormat(raw), number) + separator + line + "\n";
      next := number + 1;
    } else {
      output := Repeat(' ', 6 + |separator|) + line + "\n";
      next := number;
    }
  }

  // Prints the lines of one input, which follow the lines `earlier`.
  method InputText(raw: NlCmdRaw, ghost earlier: seq<Bytes>, number: nat, lines: seq<Bytes>)
    returns (text: Bytes, next: nat)
    requires number == NextNumber(raw, earlier)
    ensures text == Concat(OutputLines(raw, earlier, lines))
    ensures next == NextNumber(raw, earlier + lines)
  {
    text, next := [], number;
    ghost var pieces: seq<Bytes> := [];
    assert earlier + lines[..0] == earlier;
    for k := 0 to |lines|
      invariant |pieces| == k && text == Concat(pieces)
      invariant next == NextNumber(raw, earlier + lines[..k])
      invariant forall j: nat | j < k :: pieces[j] == OutputLine(raw, earlier + lines[..j], lines[j])
    {
      var output;
      output, next := Line(raw, earlier + lines[..k], next, lines[k]);
      assert earlier + lines[..k] + [lines[k]] == earlier + lines[..k + 1];
      ConcatSnoc(pieces, output);
      pieces := pieces + [output];
      text := text + output;
    }
    assert lines[..|lines|] == lines;
    assert pieces == OutputLines(raw, earlier, lines);
  }

  method AnyError(results: seq<IOResult<Bytes>>) returns (failed: bool)
    ensures failed == exists i | 0 <= i < |results| :: results[i].Err?
  {
    failed := false;
    for i := 0 to |results|
      invariant failed == exists j | 0 <= j < i :: results[j].Err?
    {
      failed := failed || results[i].Err?;
    }
  }

  method Diagnose(input: Input, result: IOResult<Bytes>, io: BenchIO.IO) returns (diagnostic: Bytes)
    ensures diagnostic == Diagnostic(input, result)
  {
    diagnostic := [];
    if result.Err? {
      var reason := io.GetCLocaleErrnoText(C.IOErrorErrno(result.e));
      diagnostic := InputErrorText(input, reason);
    }
  }

  method NumberInputs(
    raw: NlCmdRaw, inputs: seq<Input>, results: seq<IOResult<Bytes>>, lines: seq<seq<Bytes>>, closing: Bytes,
    io: BenchIO.IO
  ) returns (report: Report)
    requires |inputs| == |results| == |lines|
    ensures NumberedReport(raw, inputs, results, lines, closing, report)
  {
    var parts: seq<Part> := [];
    var number: nat := 1;
    NextNumberEmpty(raw);
    assert Concat(lines[..0]) == [];
    for i := 0 to |inputs|
      invariant |parts| == 2 * i
      invariant number == NextNumber(raw, Concat(lines[..i]))
      invariant forall j: nat | j < i ::
          parts[2 * j] == Out(Numbered(raw, lines, j)) && parts[2 * j + 1] == Diag(Diagnostic(inputs[j], results[j]))
    {
      var text;
      text, number := InputText(raw, Concat(lines[..i]), number, lines[i]);
      assert text == Numbered(raw, lines, i);
      assert lines[..i + 1] == lines[..i] + [lines[i]];
      ConcatSnoc(lines[..i], lines[i]);
      var diagnostic := Diagnose(inputs[i], results[i], io);
      parts := parts + [Out(text), Diag(diagnostic)];
    }
    ghost var body := parts;
    parts := parts + [Diag(closing)];
    forall j: nat | j < |inputs|
      ensures parts[2 * j] == Out(Numbered(raw, lines, j))
      ensures parts[2 * j + 1] == Diag(Diagnostic(inputs[j], results[j]))
    {
      assert parts[2 * j] == body[2 * j] && parts[2 * j + 1] == body[2 * j + 1];
    }
    var failed := AnyError(results);
    report := Report(parts, if closing != [] || failed then 1 else 0);
  }

  method Closing(inputs: seq<Input>, stdinFile: IOResult<StandardFile>, io: BenchIO.IO) returns (closing: Bytes)
    ensures closing == ClosingText(inputs, stdinFile)
  {
    closing := [];
    if Stdin in inputs && Closed(stdinFile) {
      var reason := io.GetCLocaleErrnoText(Errnos.EBADF);
      closing := InputErrorText(Stdin, reason);
    }
  }

  method NumberRun(raw: NlCmdRaw, stdinFile: IOResult<StandardFile>, io: BenchIO.IO) returns (report: Report)
    modifies io.stdinRegion
    ensures NumberingRun(raw, io.fs(), io.trustedStreams(), old(io.stdin()), io.stdin(), stdinFile, report)
  {
    var inputs := InputsOf(raw.operands);
    var results := ReadAll(inputs, io);
    assert |results| == |inputs|;
    var lines := SplitInputs(results);
    var sectioned := HasSectionLine(lines);
    if sectioned {
      report := Rejected(CliText.NotSupportedText("nl", "a logical page delimiter in the input"), 1);
      return;
    }
    var closing := Closing(inputs, stdinFile, io);
    report := NumberInputs(raw, inputs, results, lines, closing, io);
  }

  method Prepare(raw: NlCmdRaw, io: BenchIO.IO) returns (report: Report)
    modifies io.stdinRegion
    ensures PreparedSpec(raw, io, report)
  {
    hide HelpText, VersionText, NumberingRun, Complaints;
    var complaints := Complaints(raw);
    if !raw.mode.ModeRun? {
      return Report([Diag(complaints), Out(if raw.mode.ModeHelp? then HelpText() else VersionText())], 0);
    }
    if complaints != [] {
      return Rejected(complaints + CliText.TryHelpText("nl"), 1);
    }
    var style := BodyStyle(raw);
    if style != "" && style[0] == 'p' {
      return Rejected(CliText.NotSupportedText("nl", "body numbering style 'pBRE'"), 1);
    }
    var stdinFile := io.GetStandardFile(StandardInput);
    report := NumberRun(raw, stdinFile, io);
  }

  method Print(report: Report, io: BenchIO.IO) returns (exit: int)
    modifies io.stdoutRegion, io.stderrRegion
    ensures Emitted(io, report, OnWriteError, exit)
  {
    var output := Output(report.parts);
    var committed: nat, outErr := 0, 0;
    var reason := "";
    if output != [] {
      var result := io.WriteStdout(output);
      committed, outErr := C.WriteResultCommitted(result), C.ResultErrno(result);
      reason := io.GetCLocaleErrnoText(outErr);
    }
    var errors := ErrorOutput(report.parts, OnWriteError, committed, outErr, reason);
    var errCommitted: nat, errErr := 0, 0;
    if errors != [] {
      var result := io.WriteStderr(errors);
      errCommitted, errErr := C.WriteResultCommitted(result), C.ResultErrno(result);
    }
    exit := if outErr != 0 || errErr != 0 then OnWriteError.exit else report.exit;
    assert StdoutWritten(old(io.stdout()), io.trustedStreams(), io.stdout(), output, committed, outErr);
    assert StderrWritten(old(io.stderr()), io.trustedStreams(), io.stderr(),
                         ErrorOutput(report.parts, OnWriteError, committed, outErr, C.CLocaleErrnoTextResult(outErr)),
                         errCommitted, errErr);
  }

  method RunCore(raw: NlCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.stdinRegion, io.stdoutRegion, io.stderrRegion
    ensures PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  {
    var prepared := Prepare(raw, io);
    exit := Print(prepared, io);
    report := prepared;
  }
}
