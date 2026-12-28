include "../Spec/RmdirSpec.dfy"

module RmdirProof {
  import BenchIO
  import Sequences
  import opened BenchWorld
  import opened Emission
  import opened RmdirSchema
  import opened RmdirSpec

  // The parts that a run of calls prints, as RunReport states them.
  ghost function Parts(raw: RmdirCmdRaw, calls: seq<Removal>): seq<Part>
  {
    Sequences.Concat(seq(|calls|, k requires 0 <= k < |calls| => CallParts(raw, calls[k])))
  }

  ghost predicate Silent(calls: seq<Removal>)
  {
    forall k | 0 <= k < |calls| :: calls[k].note == []
  }

  lemma PartsEmpty(raw: RmdirCmdRaw)
    ensures Parts(raw, []) == []
  {
  }

  lemma PartsSnoc(raw: RmdirCmdRaw, calls: seq<Removal>, call: Removal)
    ensures Parts(raw, calls + [call]) == Parts(raw, calls) + CallParts(raw, call)
  {
    var all := calls + [call];
    var pieces := seq(|all|, k requires 0 <= k < |all| => CallParts(raw, all[k]));
    assert pieces[..|pieces| - 1] == seq(|calls|, k requires 0 <= k < |calls| => CallParts(raw, calls[k]));
  }

  lemma PartsAppend(raw: RmdirCmdRaw, first: seq<Removal>, second: seq<Removal>)
    ensures Parts(raw, first + second) == Parts(raw, first) + Parts(raw, second)
    decreases |second|
  {
    if second == [] {
      assert first + second == first;
    } else {
      var rest, last := second[..|second| - 1], second[|second| - 1];
      assert first + second == (first + rest) + [last];
      assert second == rest + [last];
      PartsSnoc(raw, first + rest, last);
      PartsSnoc(raw, rest, last);
      PartsAppend(raw, first, rest);
    }
  }

  // What the operands before |chains| did, one after another from the file system `before` to `after`.
  opaque ghost predicate Done(
    raw: RmdirCmdRaw, now: int, trusted: TrustedFilesystemRequest -> TrustedFilesystemResult,
    handles: map<int, DirHandleState>, failures: NativeFailureRequest -> int,
    before: FileSystem, after: FileSystem, chains: seq<seq<Removal>>, calls: seq<Removal>)
  {
    |chains| <= |raw.operands| && calls == Sequences.Concat(chains) &&
    (forall j | 0 <= j < |chains| :: OperandRemovals(raw, raw.operands[j], chains[j])) &&
    (if chains == [] then calls == [] && after == before else Linked(before, after, calls)) &&
    (forall k | 0 <= k < |calls| :: Called(raw, now, trusted, handles, failures, calls[k]))
  }

  lemma DoneStart(
    raw: RmdirCmdRaw, now: int, trusted: TrustedFilesystemRequest -> TrustedFilesystemResult,
    handles: map<int, DirHandleState>, failures: NativeFailureRequest -> int, before: FileSystem)
    ensures Done(raw, now, trusted, handles, failures, before, before, [], [])
  {
    reveal Done();
  }

  lemma DoneExtend(
    raw: RmdirCmdRaw, now: int, trusted: TrustedFilesystemRequest -> TrustedFilesystemResult,
    handles: map<int, DirHandleState>, failures: NativeFailureRequest -> int,
    before: FileSystem, middle: FileSystem, after: FileSystem,
    chains: seq<seq<Removal>>, calls: seq<Removal>, chain: seq<Removal>)
    requires Done(raw, now, trusted, handles, failures, before, middle, chains, calls)
    requires |chains| < |raw.operands| && OperandRemovals(raw, raw.operands[|chains|], chain)
    requires Linked(middle, after, chain)
    requires forall k | 0 <= k < |chain| :: Called(raw, now, trusted, handles, failures, chain[k])
    ensures Done(raw, now, trusted, handles, failures, before, after, chains + [chain], calls + chain)
  {
    hide *;
    reveal Done(), Linked();
    assert Sequences.Concat(chains + [chain]) == calls + chain by {
      reveal Sequences.Concat();
      assert (chains + [chain])[..|chains|] == chains;
    }
  }

  twostate lemma DoneImpliesPrepared(
    raw: RmdirCmdRaw, io: BenchIO.IO, chains: seq<seq<Removal>>, calls: seq<Removal>)
    requires raw.mode.ModeRun? && raw.operands != [] && |chains| == |raw.operands|
    requires io.dirHandles() == old(io.dirHandles())
    requires Done(raw, old(io.now()), old(io.trustedFilesystem()), old(io.dirHandles()),
                  old(io.trustedNativeFailures()), old(io.fs()), io.fs(), chains, calls)
    ensures PreparedSpec(raw, io, Report(Parts(raw, calls), if Silent(calls) then 0 else 1))
  {
    reveal Done();
    assert Report(Parts(raw, calls), if Silent(calls) then 0 else 1) == RunReport(raw, calls);
  }

  lemma SilentAppend(first: seq<Removal>, second: seq<Removal>)
    ensures Silent(first + second) <==> Silent(first) && Silent(second)
  {
    if Silent(first + second) {
      forall k | 0 <= k < |first|
        ensures first[k].note == []
      {
        assert (first + second)[k] == first[k];
      }
      forall k | 0 <= k < |second|
        ensures second[k].note == []
      {
        assert (first + second)[|first| + k] == second[k];
      }
    }
  }

  twostate lemma ReportImpliesSpec(raw: RmdirCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
    ensures Spec(raw, io, exit)
  {
  }
}
