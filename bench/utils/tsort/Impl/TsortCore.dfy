include "../Proof/TsortSortModel.dfy"
include "../Spec/TsortSchema.dfy"
include "TsortGraphBuildCore.dfy"
include "TsortSortCore.dfy"
include "TsortStepCore.dfy"
include "TsortCycleCore.dfy"
include "../Spec/TsortSpec.dfy"
include "../Proof/TsortProof.dfy"

module TsortCore {
  import BenchIO
  import BenchWorld
  import Schema = TsortSchema
  import Spec = TsortSpec
  import Proof = TsortProof
  import C = IOContract
  import opened Emission
  import opened InputFiles
  import Errnos
  import Build = TsortGraphBuildCore
  import GraphProof = TsortGraphBuildProof
  import State = TsortState
  import Sort = TsortSortCore
  import SortModel = TsortSortModel
  import SortProof = TsortSortProof
  import Step = TsortStepCore
  import StepSpec = TsortStepModel
  import Trace = TsortStepProof
  import Cycle = TsortCycleCore
  import CycleProof = TsortCycleProof

  method Serialize(names: seq<BenchWorld.Bytes>) returns (text: BenchWorld.Bytes)
    ensures text == Spec.CycleLines(names)
  {
    text := [];
    var i := |names|;
    while i > 0
      invariant 0 <= i <= |names| && text == Spec.CycleLines(names[i..])
    {
      i := i - 1;
      assert names[i..][1..] == names[i + 1..];
      text := "tsort: " + names[i] + "\n" + text;
    }
  }

  method SortTokens(tokens: seq<BenchWorld.Bytes>, input: Input, closing: BenchWorld.Bytes) returns (report: Report)
    requires |tokens| % 2 == 0
    ensures Spec.SortReport(tokens, input, closing, report)
  {
    var vertices, graph := Build.BuildGraph(tokens);
    GraphProof.Fields(tokens, graph);
    var parts, exit, events, ranks, removed, release, position := SortGraph(vertices, graph, input);
    report := Report(parts + [Diag(closing)], if closing != [] then 1 else exit);
    assert Spec.InputGraph(tokens, graph);
    Proof.SortedReport(tokens, input, closing, graph, events, ranks, removed, release, position, parts, exit);
  }

  method {:isolate_assertions} SortGraph(
    vertices: seq<BenchWorld.Bytes>,
    initial: map<BenchWorld.Bytes, seq<BenchWorld.Bytes>>,
    input: Input
  )
    returns (
      parts: seq<Part>, exit: int, ghost events: seq<Spec.Event>, ghost ranks: map<BenchWorld.Bytes, nat>,
      ghost removed: map<(BenchWorld.Bytes, nat), nat>, ghost release: map<BenchWorld.Bytes, nat>,
      ghost position: map<BenchWorld.Bytes, nat>
    )
    requires (set v | v in vertices) == initial.Keys
    requires forall i: nat, j: nat | i < j < |vertices| :: vertices[i] != vertices[j]
    requires forall source | source in initial ::
               forall target | target in initial[source] ::
                 target in initial
    ensures Spec.SortCertificate(initial, events, ranks, removed, release, position)
    ensures Proof.Written(input, events, parts, exit)
  {
    var graph := initial;
    var sorted := Sort.SortVertices(vertices);
    var state := new State.SortState(vertices);
    Sort.ComputeIndegrees(state, graph);
    SortProof.InitialLive(graph, state.visited, state.indeg);
    Sort.BuildPendingQueue(state, sorted, graph);
    ghost var origins := Trace.Identity(initial, state.visited, state.queue);
    Trace.ObserveReady(initial, graph, origins, state.visited, state.queue, state.indeg);
    ghost var run := Trace.Start(initial, Trace.SnapshotOf(initial, origins, state.visited, state.queue));
    var ordered: seq<BenchWorld.Bytes> := [];
    parts, exit := [], 0;
    Proof.NoWrites(input);
    while |ordered| < |vertices|
      invariant state.WellFormed(graph) && StepSpec.Ready(graph, state.queue, state.visited, state.indeg)
      invariant forall v | v in state.queue :: !state.visited[v]
      invariant (set v | v in vertices) == graph.Keys && |ordered| <= |vertices|
      invariant forall v | v in graph :: state.visited[v] == (v in ordered)
      invariant SortModel.TopologicalPrefix(graph, ordered)
      invariant Trace.Projection(initial, graph, origins) && Trace.Schedule(initial, run)
      invariant |run.states| == |run.events| + 1
      invariant run.states[|run.events|] == Trace.SnapshotOf(initial, origins, state.visited, state.queue)
      invariant Proof.Written(input, run.events, parts, exit)
      decreases |vertices| - |ordered|, SortModel.EdgeCount(vertices, graph)
    {
      ghost var beforeEvents := run.events;
      ghost var beforeQueue, beforeVisited, beforeIndeg := state.queue, state.visited, state.indeg;
      ghost var beforeParts, beforeExit := parts, exit;
      ghost var event: Spec.Event;
      var part: Part;
      assert StepSpec.Ready(graph, beforeQueue, beforeVisited, beforeIndeg) by { hide *; }
      if |state.queue| > 0 {
        var vertex := state.queue[0];
        SortProof.AppendPrefix(graph, ordered, state.visited, state.indeg, vertex);
        Step.Step(state, graph);
        Trace.RecordEmit(initial, graph, origins, beforeQueue, beforeVisited, beforeIndeg,
                         state.queue, state.visited, state.indeg);
        event := Spec.Emit(vertex);
        ordered := ordered + [vertex];
        part := Out(vertex + "\n");
      } else {
        SortProof.SizeFields(vertices, graph, ordered);
        assert exists v | v in graph :: !state.visited[v];
        var remaining, cycle, index := Cycle.BreakStalledCycle(state, sorted, graph);
        ghost var cutIndeg := state.indeg;
        CycleProof.RecoveryCut(graph, remaining, beforeIndeg, cutIndeg, cycle, index);
        var source := cycle[|cycle| - 1];
        event := Spec.Cut(cycle, (source, origins[source][index]));
        SortProof.AfterCut(vertices, graph, remaining, source, index, ordered);
        SortProof.ProcessedPredecessors(remaining, ordered, state.visited);
        var pending := map v | v in remaining :: if state.visited[v] then [] else remaining[v];
        assert state.WellFormed(pending) by { hide *; reveal state.WellFormed(); }
        {
          hide *;
          Sort.ComputeIndegrees(state, pending);
        }
        {
          hide *;
          SortProof.FilteredLive(remaining, state.visited, state.indeg);
        }
        Sort.BuildPendingQueue(state, sorted, remaining);
        {
          hide *;
          CycleProof.RecordCut(
            initial, graph, origins, beforeVisited, beforeIndeg, cutIndeg, remaining,
            state.queue, state.indeg, cycle, index
          );
        }
        origins := origins[source := origins[source][..index] + origins[source][index + 1..]];
        graph := remaining;
        var lines := Serialize(cycle);
        part := Diag("tsort: " + Spec.InputName(input) + ": input contains a loop:\n" + lines);
        exit := 1;
      }
      parts := parts + [part];
      assert part == Spec.EventPart(input, event) by { hide Spec.CycleLines, Spec.InputName; }
      assert exit == (if event.Cut? then 1 else beforeExit) by { hide *; }
      assert origins.Keys == initial.Keys == state.visited.Keys;
      {
        hide *;
        run := Trace.Extend(initial, run, Trace.SnapshotOf(initial, origins, state.visited, state.queue), event);
        Proof.AddWrite(input, beforeEvents, beforeParts, beforeExit, event);
      }
      assert Proof.Written(input, run.events, parts, exit) by { hide *; }
      assert run.states[|run.events|] == Trace.SnapshotOf(initial, origins, state.visited, state.queue) by { hide *; }
      assert state.WellFormed(graph) && StepSpec.Ready(graph, state.queue, state.visited, state.indeg) by { hide *; }
      SortProof.SizeFields(vertices, graph, ordered);
    }
    SortProof.SizeFields(vertices, graph, ordered);
    assert forall v | v in graph :: state.visited[v];
    release, position := Proof.Certificate(initial, run);
    events, ranks, removed := run.events, run.ranks, run.removed;
  }

  method Run(input: Input, read: BenchWorld.IOResult<BenchWorld.Bytes>, stdinClosed: bool, io: BenchIO.IO)
    returns (report: Report)
    ensures Spec.InputReport(input, read, stdinClosed, report)
  {
    var errorText: BenchWorld.Bytes := [];
    if read.Err? {
      var reason := io.GetCLocaleErrnoText(Spec.ErrorNumber(input, read.e, stdinClosed));
      errorText := Spec.InputErrorText(input, read.e, reason);
    }
    if read.Err? && C.ReadResultStage(read) != BenchWorld.CloseFailed {
      return Rejected(errorText, 1);
    }
    var data := C.ReadResultData(read);
    var tokens := Build.Tokenize(data);
    ghost var starts: seq<nat>, ends: seq<nat> :| Spec.Tokenization(data, tokens, starts, ends);
    if |tokens| % 2 != 0 {
      return Rejected(Spec.OddTokensText(input), 1);
    }
    report := SortTokens(tokens, input, errorText);
  }

  method Prepare(raw: Schema.TsortCmdRaw, io: BenchIO.IO) returns (report: Report)
    modifies io.stdinRegion
    ensures Spec.PreparedSpec(raw, io, report)
  {
    hide Spec.HelpText, Spec.VersionText, Spec.InputReport, Spec.ExtraOperandText;
    if raw.mode.ModeHelp? {
      return Printed(Spec.HelpText(), 0);
    }
    if raw.mode.ModeVersion? {
      return Printed(Spec.VersionText(), 0);
    }
    if |raw.operands| > 1 {
      return Rejected(Spec.ExtraOperandText(raw.operands[1]), 1);
    }
    var input := InputsOf(raw.operands)[0];
    var stdinFile := io.GetStandardFile(BenchWorld.StandardInput);
    var read: BenchWorld.IOResult<BenchWorld.Bytes>;
    match input {
      case Stdin => read := io.ReadStdin();
      case File(path) => read := io.ReadFile(path);
    }
    assert InputRead(input, old(io.fs()), old(io.trustedStreams()), old(io.stdin()), io.stdin(), read);
    report := Run(input, read, stdinFile.Err? && C.IOErrorErrno(stdinFile.e) == Errnos.EBADF, io);
  }

  method Print(report: Report, io: BenchIO.IO) returns (exit: int)
    modifies io.stdoutRegion, io.stderrRegion
    ensures Emitted(io, report, Spec.OnWriteError, exit)
  {
    var output := Output(report.parts);
    var committed: nat, outErr := 0, 0;
    var reason := "";
    if output != [] {
      var result := io.WriteStdout(output);
      committed, outErr := C.WriteResultCommitted(result), C.ResultErrno(result);
      reason := io.GetCLocaleErrnoText(outErr);
    }
    var errors := ErrorOutput(report.parts, Spec.OnWriteError, committed, outErr, reason);
    var errCommitted: nat, errErr := 0, 0;
    if errors != [] {
      var result := io.WriteStderr(errors);
      errCommitted, errErr := C.WriteResultCommitted(result), C.ResultErrno(result);
    }
    exit := if outErr != 0 || errErr != 0 then Spec.OnWriteError.exit else report.exit;
    assert StdoutWritten(old(io.stdout()), io.trustedStreams(), io.stdout(), output, committed, outErr);
    assert StderrWritten(old(io.stderr()), io.trustedStreams(), io.stderr(),
                         ErrorOutput(report.parts, Spec.OnWriteError, committed, outErr, C.CLocaleErrnoTextResult(outErr)),
                         errCommitted, errErr);
  }

  method RunCore(raw: Schema.TsortCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.stdinRegion, io.stdoutRegion, io.stderrRegion
    ensures Spec.PreparedSpec(raw, io, report) && Emitted(io, report, Spec.OnWriteError, exit)
  {
    var prepared := Prepare(raw, io);
    exit := Print(prepared, io);
    report := prepared;
  }
}
