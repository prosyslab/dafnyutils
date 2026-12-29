include "../Spec/TruncateSpec.dfy"

module TruncateProof {
  import BenchIO
  import opened BenchWorld
  import opened Emission
  import opened TruncateSchema
  import opened TruncateSpec

  // The files so far, with the file system before and after each one.
  ghost predicate Chain(job: Job, files: seq<string>, calls: Calls, states: seq<FileSystem>, diagnostics: seq<Bytes>)
  {
    |states| == |files| + 1 && |diagnostics| == |files| &&
    forall i: nat | i < |files| :: FileDone(job, files[i], calls, states[i], states[i + 1], diagnostics[i])
  }

  lemma ExtendChain(
    job: Job, files: seq<string>, calls: Calls, states: seq<FileSystem>, diagnostics: seq<Bytes>,
    path: string, after: FileSystem, diagnostic: Bytes)
    requires Chain(job, files, calls, states, diagnostics)
    requires FileDone(job, path, calls, states[|files|], after, diagnostic)
    ensures Chain(job, files + [path], calls, states + [after], diagnostics + [diagnostic])
  {
    hide FileDone;
    var longer, nextStates, nextDiagnostics := files + [path], states + [after], diagnostics + [diagnostic];
    forall i: nat | i < |longer|
      ensures FileDone(job, longer[i], calls, nextStates[i], nextStates[i + 1], nextDiagnostics[i])
    {
      if i < |files| {
        assert longer[i] == files[i] && nextDiagnostics[i] == diagnostics[i];
        assert nextStates[i] == states[i] && nextStates[i + 1] == states[i + 1];
      }
    }
  }

  lemma ChainDone(job: Job, files: seq<string>, calls: Calls, states: seq<FileSystem>, diagnostics: seq<Bytes>)
    requires Chain(job, files, calls, states, diagnostics)
    ensures FilesDone(job, files, calls, states[0], states[|files|], diagnostics)
  {
    hide FileDone;
  }

  twostate lemma ReportImpliesSpec(raw: TruncateCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
    ensures Spec(raw, io, exit)
  {
  }
}
