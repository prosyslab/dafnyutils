include "../Spec/SumSpec.dfy"
include "../Impl/SumCore.dfy"

module SumProof {
  import BenchIO
  import BenchWorld
  import Schema = SumSchema
  import Core = SumCore
  import Spec = SumSpec

  // The trace Core builds over every input is a witness of the specified input trace.
  lemma RunSummaryImpliesInputTrace(
    cmd: Schema.SumCmd, preFs: BenchWorld.FileSystem, preStdin: BenchWorld.Bytes, postStdin: BenchWorld.Bytes,
    preStreams: Core.Streams, output: BenchWorld.Bytes, errorOutput: BenchWorld.Bytes, hadError: bool)
    requires Core.RunSummary(cmd, preFs, preStdin, postStdin, preStreams, output, errorOutput, hadError)
    ensures Spec.InputTraceRelation(cmd, preFs, preStdin, postStdin, output, errorOutput, hadError, preStreams)
  {
    var observations: seq<Spec.InputObservation>, stdinStates: seq<BenchWorld.Bytes> :|
      Core.PrefixTrace(cmd, preFs, preStreams, |cmd.inputs|, observations, stdinStates, output, errorOutput, hadError)
      && stdinStates[0] == preStdin
      && stdinStates[|cmd.inputs|] == postStdin;
    assert Spec.InputTraceWitness(cmd, preFs, preStdin, postStdin, output, errorOutput, hadError, preStreams,
                                  observations, stdinStates);
  }

  twostate lemma PreparedSummaryImpliesPreparedSpec(
    raw: Schema.SumCmdRaw, io: BenchIO.IO, exit: int,
    new plannedStdout: BenchWorld.Bytes, new plannedStderr: BenchWorld.Bytes)
    requires Core.PreparedSummary(raw, io, exit, plannedStdout, plannedStderr)
    ensures Spec.PreparedSpec(raw, io, exit, plannedStdout, plannedStderr)
  {
    var cmd := Spec.Command(raw);
    if cmd.mode != Schema.ModeHelp && cmd.mode != Schema.ModeVersion {
      var output: BenchWorld.Bytes, errorOutput: BenchWorld.Bytes, hadError: bool :|
        Core.RunSummary(cmd, old(io.fs()), old(io.stdin()), io.stdin(), old(io.trustedStreams()),
                        output, errorOutput, hadError)
        && plannedStdout == old(io.stdout()) + output
        && plannedStderr == old(io.stderr()) + errorOutput
        && exit == (if hadError then 1 else 0);
      RunSummaryImpliesInputTrace(cmd, old(io.fs()), old(io.stdin()), io.stdin(), old(io.trustedStreams()),
                                  output, errorOutput, hadError);
    }
  }

  twostate lemma CoreSummaryImpliesSpec(
    raw: Schema.SumCmdRaw, io: BenchIO.IO, exit: int)
    requires Core.CoreSummary(raw, io, exit)
    ensures Spec.Spec(raw, io, exit)
  {
    var out: BenchWorld.Bytes, diagnostics: BenchWorld.Bytes, normalExit: int :|
      Core.PreparedSummary(raw, io, normalExit, old(io.stdout()) + out, old(io.stderr()) + diagnostics)
      && Spec.Emission(raw, io, out, diagnostics, normalExit, exit);
    PreparedSummaryImpliesPreparedSpec(raw, io, normalExit, old(io.stdout()) + out, old(io.stderr()) + diagnostics);
  }
}
