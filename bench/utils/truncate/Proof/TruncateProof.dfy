include "../Spec/TruncateSpec.dfy"

module TruncateProof {
  import BenchIO
  import opened BenchWorld
  import opened Emission
  import opened TruncateSchema
  import opened TruncateSpec

  // The files so far, with the file system and the status cursor before and after each one.
  ghost predicate Chain(
    job: Job, files: seq<string>, calls: Calls,
    states: seq<FileSystem>, cursors: seq<nat>, diagnostics: seq<Bytes>)
  {
    |states| == |files| + 1 && |cursors| == |files| + 1 && |diagnostics| == |files| &&
    forall i: nat | i < |files| ::
      FileDone(job, files[i], calls, states[i], cursors[i], states[i + 1], cursors[i + 1], diagnostics[i])
  }

  lemma ExtendChain(
    job: Job, files: seq<string>, calls: Calls,
    states: seq<FileSystem>, cursors: seq<nat>, diagnostics: seq<Bytes>,
    path: string, after: FileSystem, next: nat, diagnostic: Bytes)
    requires Chain(job, files, calls, states, cursors, diagnostics)
    requires FileDone(job, path, calls, states[|files|], cursors[|files|], after, next, diagnostic)
    ensures Chain(job, files + [path], calls, states + [after], cursors + [next], diagnostics + [diagnostic])
  {
    hide FileDone;
    var longer, nextStates := files + [path], states + [after];
    var nextCursors, nextDiagnostics := cursors + [next], diagnostics + [diagnostic];
    forall i: nat | i < |longer|
      ensures FileDone(job, longer[i], calls, nextStates[i], nextCursors[i], nextStates[i + 1],
                       nextCursors[i + 1], nextDiagnostics[i])
    {
      if i < |files| {
        assert longer[i] == files[i] && nextDiagnostics[i] == diagnostics[i];
        assert nextStates[i] == states[i] && nextStates[i + 1] == states[i + 1];
        assert nextCursors[i] == cursors[i] && nextCursors[i + 1] == cursors[i + 1];
      }
    }
  }

  lemma ChainDone(
    job: Job, files: seq<string>, calls: Calls,
    states: seq<FileSystem>, cursors: seq<nat>, diagnostics: seq<Bytes>)
    requires Chain(job, files, calls, states, cursors, diagnostics)
    ensures FilesDone(job, files, calls, states[0], cursors[0], states[|files|], cursors[|files|], diagnostics)
  {
    hide FileDone;
  }

  twostate lemma ReportImpliesSpec(raw: TruncateCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
    ensures Spec(raw, io, exit)
  {
  }
}
