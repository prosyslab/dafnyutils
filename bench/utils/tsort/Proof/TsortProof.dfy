include "TsortSortModel.dfy"
include "TsortCycleProof.dfy"

module TsortProof {
  import BenchIO
  import Schema = TsortSchema
  import Spec = TsortSpec
  import opened Emission
  import opened InputFiles
  import SortSpec = TsortSortSpec
  import SortModel = TsortSortModel
  import CycleProof = TsortCycleProof
  import opened Trace = TsortStepProof
  import opened SortProof = TsortSortProof

  // When a vertex enters the queue, and the last relation of its source that lets it in.
  lemma VertexReleased(graph: Graph, run: Run, release: map<Bytes, nat>, position: map<Bytes, nat>, v: Bytes)
    requires Schedule(graph, run) && |run.states| == |run.events| + 1 && run.states[|run.events|].pending == {}
    requires run.ranks.Keys == graph.Keys && run.removed.Keys == SortSpec.Edges(graph)
    requires release.Keys == graph.Keys && position.Keys == graph.Keys && v in graph
    requires release[v] == Release(graph, run.removed, v) && position[v] == Position(graph, run.removed, v)
    ensures Spec.VertexRelease(graph, run.ranks, run.removed, release, position, v)
  {
    var time := run.ranks[v];
    EmitAt(graph, run, v);
    QueueFields(graph, run.states[time], v);
    ReleaseAt(graph, run, v, time);
    if release[v] > 0 {
      var edges := set edge | edge in run.removed && run.removed[edge] + 1 == release[v];
      if position[v] == 0 {
        var edge :| edge in SortModel.Incoming(graph, run.removed.Keys, v) && run.removed[edge] + 1 == release[v];
        assert edge in SortModel.Incoming(graph, edges, v);
      }
    }
    reveal Spec.VertexRelease();
  }

  lemma {:isolate_assertions} Certificate(graph: Graph, run: Run) returns (release: map<Bytes, nat>, position: map<Bytes, nat>)
    requires Schedule(graph, run) && |run.states| == |run.events| + 1 && run.states[|run.events|].pending == {}
    requires forall source | source in graph ::
               forall target | target in graph[source] ::
                 target in graph
    ensures Spec.SortCertificate(graph, run.events, run.ranks, run.removed, release, position)
  {
    assert run.ranks.Keys == graph.Keys && run.removed.Keys == SortSpec.Edges(graph) by {
      reveal Schedule();
      assert run.states[|run.events|].active == {};
    }
    RecordFields(graph, run);
    assert forall v | v in graph :: run.ranks[v] < |run.events| && run.events[run.ranks[v]] == Spec.Emit(v) by { hide *; }
    assert forall i: nat | i < |run.events| && run.events[i].Emit? ::
        run.events[i].vertex in graph && run.ranks[run.events[i].vertex] == i by { hide *; }
    release := map v | v in graph :: Release(graph, run.removed, v);
    position := map v | v in graph :: Position(graph, run.removed, v);
    forall edge | edge in SortSpec.Edges(graph)
      ensures run.removed[edge] == run.ranks[edge.0] ||
              (run.removed[edge] < run.ranks[edge.0] && run.removed[edge] < |run.events| &&
               run.events[run.removed[edge]].Cut? && run.events[run.removed[edge]].edge == edge)
    {
      var time := run.removed[edge];
      if time != run.ranks[edge.0] {
        EventFields(graph, run, time);
        At(graph, run, time);
        assert edge in run.states[time].active;
        assert edge.0 in run.states[time].pending;
        assert run.ranks[edge.0] >= time;
      }
    }
    forall v | v in graph
      ensures Spec.VertexRelease(graph, run.ranks, run.removed, release, position, v)
    {
      VertexReleased(graph, run, release, position, v);
    }
    forall edge | edge in SortSpec.Edges(graph)
      ensures graph[edge.0][edge.1] in graph && run.removed[edge] < run.ranks[graph[edge.0][edge.1]]
    {
      assert Spec.VertexRelease(graph, run.ranks, run.removed, release, position, graph[edge.0][edge.1]);
      reveal Spec.VertexRelease();
      assert edge in SortModel.Incoming(graph, run.removed.Keys, graph[edge.0][edge.1]);
    }
    forall first: Bytes, second: Bytes {:trigger run.ranks[first], run.ranks[second]} |
      first in graph && second in graph && run.ranks[first] < run.ranks[second]
      ensures release[first] < release[second] ||
              (release[first] == release[second] &&
               (if release[first] == 0 then SortSpec.BytesLe(first, second) else position[first] < position[second]))
    {
      var time := run.ranks[first];
      EmitAt(graph, run, first);
      EmitAt(graph, run, second);
      At(graph, run, time);
      QueueOrder(graph, run, time);
      if release[second] <= time {
        ReleaseAt(graph, run, second, time);
        QueueFields(graph, run.states[time], second);
        var j: nat :| j < |run.states[time].queue| && run.states[time].queue[j] == second;
        assert run.states[time].queue[0] == first && j > 0;
        assert Before(graph, run.removed, first, second) by { hide *; reveal QueueOrdered(); }
      } else {
        assert Release(graph, run.removed, first) < Release(graph, run.removed, second);
        assert Before(graph, run.removed, first, second) by { hide *; reveal Before(); }
      }
      reveal Before();
    }
    forall i: nat | i < |run.events| && run.events[i].Cut?
      ensures run.events[i].edge in SortSpec.Edges(graph) && run.removed[run.events[i].edge] == i
      ensures |run.events[i].cycle| > 0 && run.events[i].edge.0 == run.events[i].cycle[|run.events[i].cycle| - 1] &&
              graph[run.events[i].edge.0][run.events[i].edge.1] == run.events[i].cycle[0]
      ensures forall p: nat | p < run.events[i].edge.1 && graph[run.events[i].edge.0][p] == run.events[i].cycle[0] ::
                run.removed[(run.events[i].edge.0, p)] < i
      ensures forall v | v in graph && run.ranks[v] > i :: release[v] > i
      ensures Spec.SelectedCycle(graph, run.ranks, run.removed, i, run.events[i].cycle)
    {
      var state := run.states[i];
      var event := run.events[i];
      EventFields(graph, run, i);
      reveal Transition();
      At(graph, run, i);
      At(graph, run, i + 1);
      assert forall v | v in graph :: (v in state.pending) == (run.ranks[v] > i);
      forall p: nat | p < event.edge.1 && graph[event.edge.0][p] == event.cycle[0]
        ensures run.removed[(event.edge.0, p)] < i
      {
        assert (event.edge.0, p) in run.removed by { reveal SortSpec.Edges(); }
        assert (event.edge.0, p) !in state.active;
      }
      forall v | v in graph && run.ranks[v] > i
        ensures release[v] > i
      {
        ReleaseAt(graph, run, v, i);
        QueueFields(graph, state, v);
      }
      CycleProof.SelectionAt(graph, run, i);
    }
    assert Spec.SortCertificate(graph, run.events, run.ranks, run.removed, release, position) by {
      hide *;
      reveal Spec.SortCertificate();
    }
  }

  // The writes and the status of the events so far.
  ghost opaque predicate Written(input: Input, events: seq<Spec.Event>, parts: seq<Part>, exit: int) {
    |parts| == |events| && (forall i: nat | i < |events| :: parts[i] == Spec.EventPart(input, events[i])) &&
    exit == if exists i: nat | i < |events| :: events[i].Cut? then 1 else 0
  }

  lemma NoWrites(input: Input)
    ensures Written(input, [], [], 0)
  {
    reveal Written();
  }

  lemma AddWrite(input: Input, events: seq<Spec.Event>, parts: seq<Part>, exit: int, event: Spec.Event)
    requires Written(input, events, parts, exit)
    ensures Written(input, events + [event], parts + [Spec.EventPart(input, event)], if event.Cut? then 1 else exit)
  {
    reveal Written();
    hide Spec.EventPart;
    var next := events + [event];
    assert next[|events|] == event;
    assert forall i: nat | i < |events| :: next[i] == events[i];
  }

  lemma SortedReport(
    tokens: seq<Bytes>, input: Input, closing: Bytes, graph: Graph, events: seq<Spec.Event>, ranks: map<Bytes, nat>,
    removed: map<(Bytes, nat), nat>, release: map<Bytes, nat>, position: map<Bytes, nat>, parts: seq<Part>, exit: int
  )
    requires Spec.InputGraph(tokens, graph)
    requires Spec.SortCertificate(graph, events, ranks, removed, release, position)
    requires Written(input, events, parts, exit)
    ensures Spec.SortReport(tokens, input, closing, Report(parts + [Diag(closing)], if closing != [] then 1 else exit))
  {
    reveal Written();
    hide Spec.EventPart, Spec.InputGraph;
  }

  twostate lemma ReportImpliesSpec(raw: Schema.TsortCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires Spec.PreparedSpec(raw, io, report) && Emitted(io, report, Spec.OnWriteError, exit)
    ensures Spec.Spec(raw, io, exit)
  {
  }
}
