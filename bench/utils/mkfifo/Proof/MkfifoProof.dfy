include "../Spec/MkfifoSpec.dfy"

module MkfifoProof {
  import BenchIO
  import C = IOContract
  import opened BenchWorld
  import opened Emission
  import opened MkfifoSchema
  import opened MkfifoSpec

  // One more operand extends the calls so far.
  lemma ExtendCreations(
    paths: seq<string>, states: seq<FileSystem>, outcomes: seq<Outcome>, setMode: bool, bits: bv32,
    now: int, umask: bv32,
    trusted: C.ValidFilesystemObservations, failures: C.ValidNativeFailureObservations,
    path: string, after: FileSystem, outcome: Outcome)
    requires Creations(paths, states, outcomes, setMode, bits, now, umask, trusted, failures)
    requires MakesFifo(states[|paths|], after, path, setMode, bits, now, umask, trusted, failures, outcome)
    ensures Creations(paths + [path], states + [after], outcomes + [outcome], setMode, bits, now, umask,
                      trusted, failures)
  {
    hide MakesFifo;
    var nextPaths, nextStates, nextOutcomes := paths + [path], states + [after], outcomes + [outcome];
    forall i | 0 <= i < |nextPaths|
      ensures MakesFifo(nextStates[i], nextStates[i + 1], nextPaths[i], setMode, bits, now, umask,
                        trusted, failures, nextOutcomes[i])
    {
      if i < |paths| {
        assert nextPaths[i] == paths[i] && nextOutcomes[i] == outcomes[i];
        assert nextStates[i] == states[i] && nextStates[i + 1] == states[i + 1];
      }
    }
  }

  twostate lemma ReportImpliesSpec(raw: MkfifoCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
    ensures Spec(raw, io, exit)
  {
  }
}
