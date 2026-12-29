include "../../../core/CliSupport.dfy"
include "../Spec/StatSpec.dfy"
include "StatCore.dfy"
include "../Proof/StatProof.dfy"

module Stat {
  import BenchIO
  import BenchItem
  import CliTypes
  import S = StatSchema
  import Spec = StatSpec
  import Core = StatCore
  import Proof = StatProof

  class StatBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.StatCmdRaw> {
    constructor()
    {
    }

    method Name() returns (name: string)
    {
      name := "stat";
    }

    method Schema() returns (schema: CliTypes.CliSchema)
    {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.StatCmdRaw)
    {
      raw := S.Decode(parsed);
    }

    method RunCore(raw: S.StatCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.statusObservationsRegion, io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
