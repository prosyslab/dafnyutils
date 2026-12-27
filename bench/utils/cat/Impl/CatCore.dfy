include "../Proof/CatProof.dfy"
include "../Spec/CatSpec.dfy"

module CatCore {
  import BenchIO
  import C = IOContract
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

  method ReadInputs(inputs: seq<Input>, io: BenchIO.IO) returns (results: seq<IOResult<Bytes>>)
    modifies io.stdinRegion
    ensures InputsRead(inputs, io.fs(), io.trustedStreams(), old(io.stdin()), io.stdin(), results)
  {
    results := [];
    ghost var stdins := [io.stdin()];
    for i := 0 to |inputs|
      invariant |results| == i && |stdins| == i + 1
      invariant stdins[0] == old(io.stdin()) && stdins[i] == io.stdin()
      invariant forall j: nat | j < i ::
          InputRead(inputs[j], io.fs(), io.trustedStreams(), stdins[j], stdins[j + 1], results[j])
    {
      hide *;
      reveal InputRead;
      var result;
      match inputs[i] {
        case Stdin => result := io.ReadStdin();
        case File(path) => result := io.ReadFile(path);
      }
      results := results + [result];
      stdins := stdins + [io.stdin()];
    }
  }

  // `start` and `count` are the position of input `i` in `data` and the number of lines that have a number before it.
  method RenderInput(
    cmd: CatCmdRaw, results: seq<IOResult<Bytes>>, ghost texts: seq<Bytes>, data: Bytes, i: nat, start: nat, count: nat,
    io: BenchIO.IO
  ) returns (output: Bytes, diagnostic: Bytes, end: nat, nextCount: nat)
    requires i < |results| == |InputsOf(cmd.operands)|
    requires texts == Texts(results) && data == Concat(texts)
    requires start == |Concat(texts[..i])| <= |data| && count == |NumberedBefore(cmd, data, start)|
    ensures InputWrites(cmd, results, i, Out(output), Diag(diagnostic))
    ensures end == |Concat(texts[..i + 1])| <= |data| && nextCount == |NumberedBefore(cmd, data, end)|
  {
    DataAround(texts, i);
    assert texts[..i + 1][..i] == texts[..i];
    end := start + |C.ReadResultData(results[i])|;
    ghost var pieces;
    output, nextCount, pieces := Render(cmd, data, start, end, count);
    assert Rendered(cmd, Concat(texts[..i]), texts[i], Concat(texts[i + 1..]), output);
    diagnostic := [];
    if results[i].Err? {
      var reason := io.GetCLocaleErrnoText(C.IOErrorErrno(results[i].e));
      diagnostic := InputErrorText(InputsOf(cmd.operands)[i], reason);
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

  method RenderInputs(cmd: CatCmdRaw, results: seq<IOResult<Bytes>>, io: BenchIO.IO) returns (report: Report)
    requires |results| == |InputsOf(cmd.operands)|
    ensures RunReport(cmd, results, report)
  {
    var texts := Texts(results);
    var data := Concat(texts);
    var outputs: seq<Bytes> := [];
    var diagnostics: seq<Bytes> := [];
    var failed := false;
    var start, count := 0, 0;
    assert NumberedBefore(cmd, data, 0) == {};
    for i := 0 to |results|
      invariant |outputs| == i && |diagnostics| == i
      invariant forall j: nat | j < i :: InputWrites(cmd, results, j, Out(outputs[j]), Diag(diagnostics[j]))
      invariant failed == exists j: nat | j < i :: results[j].Err?
      invariant start == |Concat(texts[..i])| <= |data|
      invariant count == |NumberedBefore(cmd, data, start)|
    {
      hide *;
      var output, diagnostic;
      output, diagnostic, start, count := RenderInput(cmd, results, texts, data, i, start, count, io);
      outputs, diagnostics := outputs + [output], diagnostics + [diagnostic];
      failed := failed || results[i].Err?;
    }
    var parts := Interleave(outputs, diagnostics);
    forall i: nat | i < |results|
      ensures InputWrites(cmd, results, i, parts[2 * i], parts[2 * i + 1])
    {
      assert parts[2 * i] == Out(outputs[i]) && parts[2 * i + 1] == Diag(diagnostics[i]);
    }
    report := Report(parts, if failed then 1 else 0);
  }

  method Prepare(raw: CatCmdRaw, io: BenchIO.IO) returns (report: Report)
    modifies io.stdinRegion
    ensures PreparedSpec(raw, io, report)
  {
    hide HelpText, VersionText;
    if raw.mode.ModeHelp? {
      return Printed(HelpText(), 0);
    }
    if raw.mode.ModeVersion? {
      return Printed(VersionText(), 0);
    }
    var results := ReadInputs(InputsOf(raw.operands), io);
    report := RenderInputs(raw, results, io);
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
    modifies io.stdinRegion, io.stdoutRegion, io.stderrRegion
    ensures PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  {
    var prepared := Prepare(raw, io);
    exit := Print(prepared, io);
    report := prepared;
  }
}
