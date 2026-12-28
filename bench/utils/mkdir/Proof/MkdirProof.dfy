include "../Spec/MkdirSpec.dfy"

module MkdirProof {
  import BenchIO
  import C = IOContract
  import opened BenchWorld
  import opened Emission
  import opened MkdirSchema
  import opened MkdirSpec

  // One more call extends the calls so far.
  lemma ExtendCreations(
    paths: seq<string>, states: seq<FileSystem>, errs: seq<int>,
    now: int, umask: bv32, trusted: C.ValidFilesystemObservations,
    path: string, after: FileSystem, err: int)
    requires Creations(paths, states, errs, now, umask, trusted)
    requires C.CreateDirectorySpec(states[|paths|], now, trusted, umask, after, path, RequestedMode, err == 0, err)
    ensures Creations(paths + [path], states + [after], errs + [err], now, umask, trusted)
  {
    hide C.CreateDirectorySpec;
    var nextPaths, nextStates, nextErrs := paths + [path], states + [after], errs + [err];
    forall i | 0 <= i < |nextPaths|
      ensures C.CreateDirectorySpec(nextStates[i], now, trusted, umask, nextStates[i + 1], nextPaths[i],
                                    RequestedMode, nextErrs[i] == 0, nextErrs[i])
    {
      if i < |paths| {
        assert nextPaths[i] == paths[i] && nextErrs[i] == errs[i];
        assert nextStates[i] == states[i] && nextStates[i + 1] == states[i + 1];
      }
    }
  }

  twostate lemma ReportImpliesSpec(raw: MkdirCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
    ensures Spec(raw, io, exit)
  {
  }
}
