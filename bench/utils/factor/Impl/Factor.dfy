include "../../../core/CliSupport.dfy"
include "../Spec/FactorSpec.dfy"
include "FactorCore.dfy"
include "../Proof/FactorProof.dfy"

module Factor {
  import BenchIO
  import BenchItem
  import CliTypes
  import S = FactorSchema
  import Core = FactorCore
  import Proof = FactorProof
  import Spec = FactorSpec

  class FactorBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.FactorCmdRaw> {
    constructor() {}

    method Name() returns (name: string)
    {
      name := "factor";
    }

    method Schema() returns (schema: CliTypes.CliSchema)
    {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.FactorCmdRaw)
    {
      raw := S.Decode(parsed);
    }

    method RunCore(raw: S.FactorCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.stdinRegion, io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
