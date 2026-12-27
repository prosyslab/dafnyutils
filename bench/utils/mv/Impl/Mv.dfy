include "../../../core/CliSupport.dfy"
include "../../../core/CliTypes.dfy"
include "../Spec/MvSchema.dfy"
include "MvCore.dfy"
include "../Proof/MvProof.dfy"
include "../Spec/MvSpec.dfy"

module Mv {
  import BenchIO
  import MP = MvProof
  import CliTypes
  import BenchItem
  import MvSchema
  import Core = MvCore
  import MS = MvSpec

  class {:termination false} MvBenchmarkItem extends BenchItem.BenchmarkItemTwostate<MvSchema.MvCmdRaw> {
    constructor()
    {
    }

    method Name() returns (name: string)
    {
      name := "mv";
    }

    method Schema() returns (schema: CliTypes.CliSchema)
    {
      schema := MvSchema.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: MvSchema.MvCmdRaw)
    {
      raw := MvSchema.Decode(parsed);
    }

    method EndsEarly(raw: MvSchema.MvCmdRaw) returns (ends: bool)
    {
      ends := raw.mode.ModeRejected?;
    }

    method RunCore(raw: MvSchema.MvCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.fsRegion, io.stdoutRegion, io.stderrRegion, io.statusObservationsRegion
      ensures MS.Spec(raw, io, exit)
    {
      ghost var statusCalls: seq<MS.StatusCallEvidence>;
      ghost var runEvidence: Core.RunStatusEvidence;
      ghost var plan: Core.PlannedOutput;
      exit, statusCalls, runEvidence, plan := Core.RunCore(raw, io);
      MP.CoreSummaryImpliesSpec(raw, io, exit, statusCalls, runEvidence, plan);
    }
  }
}
