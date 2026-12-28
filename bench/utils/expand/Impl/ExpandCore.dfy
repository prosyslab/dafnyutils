include "../Spec/ExpandSpec.dfy"
include "../Proof/ExpandProof.dfy"

module ExpandCore {
  import BenchIO
  import C = IOContract
  import Errnos
  import opened BenchWorld
  import opened Emission
  import opened InputFiles
  import opened Sequences
  import opened ExpandProof
  import opened ExpandSchema
  import opened ExpandSpec

  // Converts one input. `column` and `converting` describe the line that is open before it.
  method ExpandData(raw: ExpandCmdRaw, data: Bytes, ghost before: Bytes, column: nat, converting: bool)
    returns (output: Bytes, nextColumn: nat, nextConverting: bool)
    requires column == Column(raw.tabs, OpenLine(before))
    requires converting == Converts(raw.initialOnly, OpenLine(before))
    ensures output == Expanded(raw, data, before)
    ensures nextColumn == Column(raw.tabs, OpenLine(before + data))
    ensures nextConverting == Converts(raw.initialOnly, OpenLine(before + data))
  {
    hide *;
    output, nextColumn, nextConverting := [], column, converting;
    assert before + data[..0] == before;
    assert Expanded(raw, data[..0], before) == [] by {
      reveal Expanded;
    }
    for i := 0 to |data|
      invariant output == Expanded(raw, data[..i], before)
      invariant nextColumn == Column(raw.tabs, OpenLine(before + data[..i]))
      invariant nextConverting == Converts(raw.initialOnly, OpenLine(before + data[..i]))
    {
      ExpandedNext(raw, data, before, i);
      var byte := data[i];
      var written := [byte];
      if byte == '\t' && nextConverting {
        written := Spaces(NextStop(raw.tabs, nextColumn) - nextColumn);
      }
      assert written == Written(raw, byte, before + data[..i]) by {
        reveal Written;
      }
      output := output + written;
      if byte == '\n' {
        nextColumn := 0;
        nextConverting := true;
        assert Converts(raw.initialOnly, []) by {
          reveal Converts;
        }
      } else {
        nextColumn := NextColumn(raw.tabs, nextColumn, byte);
        nextConverting := nextConverting && (!raw.initialOnly || IsBlank(byte));
      }
    }
    assert data[..|data|] == data;
  }

  method ReadInputs(inputs: seq<Input>, io: BenchIO.IO) returns (results: seq<IOResult<Bytes>>)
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

  method Render(
    raw: ExpandCmdRaw, inputs: seq<Input>, results: seq<IOResult<Bytes>>, closing: seq<Part>, io: BenchIO.IO
  ) returns (report: Report)
    requires |results| == |inputs|
    ensures RunReport(raw, inputs, results, closing, report)
  {
    hide *;
    var writes: seq<seq<Part>> := [];
    ghost var before: Bytes := [];
    var column, converting := 0, true;
    var failed := false;
    assert column == Column(raw.tabs, OpenLine(before)) && converting == Converts(raw.initialOnly, OpenLine(before)) by {
      reveal Column, Converts, OpenLine;
    }
    assert |Texts(results)| == |results| && Concat(Texts(results)[..0]) == before by {
      reveal Texts, Concat;
    }
    for i := 0 to |inputs|
      invariant |writes| == i && |Texts(results)| == |results|
      invariant before == Concat(Texts(results)[..i])
      invariant column == Column(raw.tabs, OpenLine(before))
      invariant converting == Converts(raw.initialOnly, OpenLine(before))
      invariant failed <==> exists j: nat | j < i :: results[j].Err?
      invariant forall j: nat | j < i ::
          writes[j] == InputWrites(raw, inputs[j], results[j], Concat(Texts(results)[..j]))
    {
      var data := C.ReadResultData(results[i]);
      var output, nextColumn, nextConverting := ExpandData(raw, data, before, column, converting);
      var diagnostic: Bytes := [];
      if results[i].Err? {
        failed := true;
        var reason := io.GetCLocaleErrnoText(C.IOErrorErrno(results[i].e));
        diagnostic := ReadErrorText(inputs[i], reason);
      }
      var write := [Out(output), Diag(diagnostic)];
      assert write == InputWrites(raw, inputs[i], results[i], before) by {
        reveal InputWrites, ErrorReason;
      }
      assert Concat(Texts(results)[..i + 1]) == before + data by {
        reveal Concat, Texts;
        assert Texts(results)[..i + 1][..i] == Texts(results)[..i];
      }
      writes := writes + [write];
      before, column, converting := before + data, nextColumn, nextConverting;
    }
    report := Report(Concat(writes) + closing, if closing != [] || failed then 1 else 0);
    assert RunReport(raw, inputs, results, closing, report) by {
      reveal RunReport;
    }
  }

  // Reads the inputs and builds everything that the run prints.
  method Prepare(raw: ExpandCmdRaw, io: BenchIO.IO) returns (report: Report)
    modifies io.stdinRegion
    ensures PreparedSpec(raw, io, report)
  {
    hide HelpText, VersionText, RunReport;
    match raw.mode {
      case ModeHelp => return Printed(HelpText(), 0);
      case ModeVersion => return Printed(VersionText(), 0);
      case ModeBadTabs(diagnostics, _) => return Rejected(diagnostics, 1);
      case ModeRun =>
    }
    var inputs := InputsOf(raw.operands);
    var stdinFile := io.GetStandardFile(StandardInput);
    var closing: seq<Part> := [];
    if Stdin in inputs && stdinFile.Err? && C.IOErrorErrno(stdinFile.e) == Errnos.EBADF {
      var reason := io.GetCLocaleErrnoText(Errnos.EBADF);
      closing := [Diag(CloseInputText(reason))];
    }
    assert closing == ClosingWrites(inputs, stdinFile);
    var results := ReadInputs(inputs, io);
    report := Render(raw, inputs, results, closing, io);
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

  method RunCore(raw: ExpandCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.stdinRegion, io.stdoutRegion, io.stderrRegion
    ensures PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  {
    var prepared := Prepare(raw, io);
    exit := Print(prepared, io);
    report := prepared;
  }
}
