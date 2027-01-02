include "../../../core/CliSupport.dfy"
include "../Spec/SumSpec.dfy"
include "SumCore.dfy"
include "../Proof/SumProof.dfy"

module Sum {
  import BenchIO
  import BenchItem
  import CliTypes
  import S = SumSchema
  import Core = SumCore
  import Proof = SumProof
  import Spec = SumSpec

  class SumBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.SumCmdRaw> {
    constructor() {}

    method Name() returns (name: string)
    {
      name := "sum";
    }

    method Schema() returns (schema: CliTypes.CliSchema)
    {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.SumCmdRaw)
    {
      raw := S.Decode(parsed);
    }

    method RunCore(raw: S.SumCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.stdinRegion, io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
