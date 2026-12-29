include "../Proof/CatProof.dfy"
include "../Spec/CatSpec.dfy"

module CatCore {
  import BenchIO
  import C = IOContract
  import Errnos
  import Result = Results
  import opened BenchWorld
  import opened CatProof
  import opened CatSchema
  import opened CatSpec
  import opened Emission
  import opened InputFiles
  import opened Sequences

  // Prints data[start..end]. `count` lines have a number before `start`, and `nextCount` before `end`.
  method Render(cmd: CatCmdRaw, data: Bytes, start: nat, end: nat, count: nat)
    returns (output: Bytes, nextCount: nat, ghost pieces: seq<Bytes>)
    requires start <= end <= |data|
    requires count == |NumberedBefore(cmd, data, start)|
    ensures nextCount == |NumberedBefore(cmd, data, end)|
    ensures |pieces| == end - start && output == Concat(pieces)
    ensures forall k: nat | k < |pieces| :: pieces[k] == PrintedByte(cmd, data, start + k)
  {
    if cmd.number.NoNumber? && !cmd.squeezeBlank && !cmd.showEnds && !cmd.showTabs && !cmd.showNonPrinting {
      output := data[start..end];
      nextCount := count;
      pieces := seq(end - start, k requires 0 <= k < end - start => [data[start + k]]);
      PlainBytes(output, pieces);
      assert NumberedBefore(cmd, data, start) == NumberedBefore(cmd, data, end);
      return;
    }
    output, nextCount, pieces := [], count, [];
    for p := start to end
      invariant nextCount == |NumberedBefore(cmd, data, p)|
      invariant |pieces| == p - start && output == Concat(pieces)
      invariant forall k: nat | k < |pieces| :: pieces[k] == PrintedByte(cmd, data, start + k)
    {
      NumberedBeforeNext(cmd, data, p);
      var piece: Bytes := [];
      if !Squeezed(cmd, data, p) {
        if Numbered(cmd, data, p) {
          nextCount := nextCount + 1;
          piece := NumberText(nextCount);
        }
        piece := piece + if data[p] == '\n' then if cmd.showEnds then "$\n" else "\n"
        else ByteText(cmd, data[p], p + 1 < |data| && data[p + 1] == '\n');
      }
      output := output + piece;
      assert (pieces + [piece])[..|pieces|] == pieces;
      pieces := pieces + [piece];
    }
  }

  // Whether GNU refuses the input of this kind and identity, whose next byte is at `offset`.
  method IsOutput(
    cmd: CatCmdRaw, kind: FileKind, hostKey: HostInodeKey, offset: nat, output: StandardFile, data: Bytes
  ) returns (refused: bool)
    ensures refused == IsOutputFile(kind, hostKey, offset, output, Written(cmd, data))
  {
    if kind.FifoKind? || kind.SocketKind? || hostKey != output.hostKey || !output.position.AtOffset? {
      return false;
    }
    var written := 0;
    if !output.kind.CharacterDeviceKind? {
      assert NumberedBefore(cmd, data, 0) == {};
      var text, _, pieces := Render(cmd, data, 0, |data|, 0);
      AlonePieces(cmd, data, pieces);
      written := |text| -
      if cmd.showEnds && !cmd.showNonPrinting && data != [] && data[|data| - 1] == '\r' then 1 else 0;
    }
    return offset < output.position.offset + written;
  }

  method TakeInput(
    cmd: CatCmdRaw, ghost start: Start, output: StandardFile, stdinFile: IOResult<StandardFile>, input: Input,
    data: Bytes, consumed: nat, io: BenchIO.IO
  ) returns (outcome: Outcome)
    requires start.output == output && start.stdinFile == stdinFile
    requires start.fs == io.fs() && start.streams == io.trustedStreams()
    requires start.status == io.statusObservations() && start.failures == io.trustedNativeFailures()
    modifies io.stdinRegion, io.statusObservationsRegion
    ensures InputTaken(cmd, start, input, data, consumed, old(io.stdin()), io.stdin(), outcome)
  {
    match input {
      case Stdin =>
        match stdinFile {
          case Err(error) =>
            outcome := Taken(Result.Err(error));
          case Ok(file) =>
            var refused := false;
            if file.position.AtOffset? {
              refused := IsOutput(cmd, file.kind, file.hostKey, file.position.offset + consumed, output, data);
            }
            if refused {
              outcome := Refused;
            } else {
              var result := io.ReadStdin();
              outcome := Taken(result);
            }
        }
      case File(path) =>
        ghost var ordinal := io.statusCursor();
        var status := io.GetFileStatus(path, true);
        var err := C.ResultErrno(status);
        ghost var value := C.ResultValue(status, DEFAULT_FILE_STATUS);
        assert C.ObservedNativeFileStatusContractFields(
            start.status, start.failures, ordinal, start.fs, path, true, status.Ok?, value, err);
        assert StatusTaken(start, path, status.Ok?, value, err);
        var refused := false;
        if status.Ok? {
          refused := IsOutput(cmd, status.v.kind, status.v.hostKey, 0, output, data);
        }
        if refused {
          var probe := io.ProbeReadFile(path);
          outcome := if C.ReadResultStage(probe) == OpenFailed then Taken(probe) else Refused;
        } else {
          var read := io.ReadFile(path);
          if status.Err? && C.ReadResultStage(read) != OpenFailed {
            var reason := io.GetCLocaleErrnoText(err);
            outcome := Taken(Result.Err(NativeFailure(err, reason)));
          } else {
            outcome := Taken(read);
          }
        }
    }
  }

  method TakeInputs(
    cmd: CatCmdRaw, ghost start: Start, output: StandardFile, stdinFile: IOResult<StandardFile>, inputs: seq<Input>,
    io: BenchIO.IO
  ) returns (outcomes: seq<Outcome>)
    requires start.output == output && start.stdinFile == stdinFile
    requires start.fs == io.fs() && start.streams == io.trustedStreams()
    requires start.status == io.statusObservations() && start.failures == io.trustedNativeFailures()
    modifies io.stdinRegion, io.statusObservationsRegion
    ensures InputsTaken(cmd, start, inputs, old(io.stdin()), io.stdin(), outcomes)
  {
    outcomes := [];
    var data: Bytes := [];
    var consumed: nat := 0;
    ghost var states := [io.stdin()];
    for i := 0 to |inputs|
      invariant |outcomes| == i && |states| == i + 1
      invariant states[0] == old(io.stdin()) && states[i] == io.stdin()
      invariant data == Concat(Delivered(outcomes))
      invariant consumed == |Concat(FromStdin(inputs, Delivered(outcomes)))|
      invariant forall j: nat {:trigger outcomes[j]} | j < i ::
          InputTaken(cmd, start, inputs[j], Concat(Delivered(outcomes[..j])),
                     |Concat(FromStdin(inputs, Delivered(outcomes[..j])))|, states[j], states[j + 1], outcomes[j])
    {
      hide *;
      var outcome := TakeInput(cmd, start, output, stdinFile, inputs[i], data, consumed, io);
      MoreTaken(inputs, outcomes, outcome);
      assert forall j: nat | j <= i :: (outcomes + [outcome])[..j] == outcomes[..j];
      assert outcomes[..i] == outcomes;
      data := data + DataOf(outcome);
      consumed := consumed + if inputs[i].Stdin? then |DataOf(outcome)| else 0;
      outcomes := outcomes + [outcome];
      states := states + [io.stdin()];
    }
  }

  // InputsOf(operands)[i], without building the whole list, which would cost quadratic time over many diagnostics.
  method InputAt(operands: seq<string>, i: nat) returns (input: Input)
    requires i < |InputsOf(operands)|
    ensures input == InputsOf(operands)[i]
  {
    input := if operands == [] || operands[i] == "-" then Input.Stdin else Input.File(operands[i]);
  }

  // `start` and `count` are the position of input `i` in `data` and the number of lines that have a number before it.
  method RenderInput(
    cmd: CatCmdRaw, outcomes: seq<Outcome>, ghost texts: seq<Bytes>, data: Bytes, i: nat, start: nat, count: nat,
    io: BenchIO.IO
  ) returns (output: Bytes, diagnostic: Bytes, end: nat, nextCount: nat)
    requires i < |outcomes| == |InputsOf(cmd.operands)|
    requires texts == Delivered(outcomes) && data == Concat(texts)
    requires start == |Concat(texts[..i])| <= |data| && count == |NumberedBefore(cmd, data, start)|
    ensures InputWrites(cmd, outcomes, i, Out(output), Diag(diagnostic))
    ensures end == |Concat(texts[..i + 1])| <= |data| && nextCount == |NumberedBefore(cmd, data, end)|
  {
    hide *;
    reveal InputWrites, Rendered, Delivered, DataOf, Diagnostic, Concat, ErrorReason, C.GetCLocaleErrnoTextSpec;
    DataAround(texts, i);
    assert texts[..i + 1][..i] == texts[..i];
    end := start + |DataOf(outcomes[i])|;
    ghost var pieces;
    output, nextCount, pieces := Render(cmd, data, start, end, count);
    assert Rendered(cmd, Concat(texts[..i]), texts[i], Concat(texts[i + 1..]), output);
    diagnostic := [];
    match outcomes[i] {
      case Refused =>
        var input := InputAt(cmd.operands, i);
        diagnostic := RefusedText(input);
      case Taken(result) =>
        if result.Err? {
          var reason := io.GetCLocaleErrnoText(C.IOErrorErrno(result.e));
          var input := InputAt(cmd.operands, i);
          diagnostic := InputErrorText(input, reason);
        }
    }
  }

  // The writes of the run: for each input its data, then its diagnostic.
  method Interleave(outputs: seq<Bytes>, diagnostics: seq<Bytes>) returns (parts: seq<Part>)
    requires |diagnostics| == |outputs|
    ensures |parts| == 2 * |outputs|
    ensures forall i: nat | i < |outputs| :: parts[2 * i] == Out(outputs[i]) && parts[2 * i + 1] == Diag(diagnostics[i])
  {
    parts := [];
    for k := 0 to |outputs|
      invariant |parts| == 2 * k
      invariant forall i: nat | i < k :: parts[2 * i] == Out(outputs[i]) && parts[2 * i + 1] == Diag(diagnostics[i])
    {
      parts := parts + [Out(outputs[k]), Diag(diagnostics[k])];
    }
  }

  method AnyFailed(outcomes: seq<Outcome>) returns (failed: bool)
    ensures failed == exists j: nat | j < |outcomes| :: Failed(outcomes[j])
  {
    failed := false;
    for i := 0 to |outcomes|
      invariant failed == exists j: nat | j < i :: Failed(outcomes[j])
    {
      failed := failed || Failed(outcomes[i]);
    }
  }

  method RenderInputs(cmd: CatCmdRaw, outcomes: seq<Outcome>, closing: seq<Part>, io: BenchIO.IO)
    returns (report: Report)
    requires |outcomes| == |InputsOf(cmd.operands)|
    ensures RunReport(cmd, outcomes, closing, report)
  {
    var texts := Delivered(outcomes);
    var data := Concat(texts);
    var outputs: seq<Bytes> := [];
    var diagnostics: seq<Bytes> := [];
    var start, count := 0, 0;
    assert NumberedBefore(cmd, data, 0) == {};
    for i := 0 to |outcomes|
      invariant |outputs| == i && |diagnostics| == i
      invariant forall j: nat | j < i :: InputWrites(cmd, outcomes, j, Out(outputs[j]), Diag(diagnostics[j]))
      invariant start == |Concat(texts[..i])| <= |data|
      invariant count == |NumberedBefore(cmd, data, start)|
    {
      hide *;
      var output, diagnostic;
      output, diagnostic, start, count := RenderInput(cmd, outcomes, texts, data, i, start, count, io);
      outputs, diagnostics := outputs + [output], diagnostics + [diagnostic];
    }
    var parts := Interleave(outputs, diagnostics);
    forall i: nat | i < |outcomes|
      ensures InputWrites(cmd, outcomes, i, (parts + closing)[2 * i], (parts + closing)[2 * i + 1])
    {
      assert parts[2 * i] == Out(outputs[i]) && parts[2 * i + 1] == Diag(diagnostics[i]);
    }
    assert (parts + closing)[2 * |outcomes|..] == closing;
    var failed := AnyFailed(outcomes);
    report := Report(parts + closing, if failed || closing != [] then 1 else 0);
  }

  method Prepare(raw: CatCmdRaw, io: BenchIO.IO) returns (report: Report)
    modifies io.stdinRegion, io.statusObservationsRegion
    ensures PreparedSpec(raw, io, report)
  {
    hide HelpText, VersionText;
    if raw.mode.ModeHelp? {
      return Printed(HelpText(), 0);
    }
    if raw.mode.ModeVersion? {
      return Printed(VersionText(), 0);
    }
    var queried := io.GetStandardFile(StandardOutput);
    if queried.Err? {
      var reason := io.GetCLocaleErrnoText(C.IOErrorErrno(queried.e));
      return Rejected(OutputStatusText(reason), 1);
    }
    var output := queried.v;
    var stdinFile := io.GetStandardFile(StandardInput);
    ghost var start := Start(
      io.fs(), io.trustedStreams(), io.statusObservations(), io.trustedNativeFailures(), output, stdinFile);
    var inputs := InputsOf(raw.operands);
    var outcomes := TakeInputs(raw, start, output, stdinFile, inputs, io);
    var closing: seq<Part> := [];
    if Stdin in inputs && stdinFile.Err? && C.IOErrorErrno(stdinFile.e) == Errnos.EBADF {
      var reason := io.GetCLocaleErrnoText(Errnos.EBADF);
      closing := [Diag(CloseInputText(reason))];
    }
    assert closing == ClosingWrites(inputs, stdinFile);
    report := RenderInputs(raw, outcomes, closing, io);
    assert RunSpec(raw, io, output, report);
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

  method RunCore(raw: CatCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.stdinRegion, io.statusObservationsRegion, io.stdoutRegion, io.stderrRegion
    ensures PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  {
    var prepared := Prepare(raw, io);
    exit := Print(prepared, io);
    report := prepared;
  }
}
