include "../../../core/CliSupport.dfy"
include "../Spec/CatSpec.dfy"
include "CatCore.dfy"
include "../Proof/CatProof.dfy"

module Cat {
  import BenchIO
  import BenchItem
  import CliTypes
  import S = CatSchema
  import Core = CatCore
  import Proof = CatProof
  import Spec = CatSpec

  class CatBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.CatCmdRaw> {
    constructor() {}

    method Name() returns (name: string)
    {
      name := "cat";
    }

    method Schema() returns (schema: CliTypes.CliSchema)
    {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.CatCmdRaw)
    {
      raw := S.Decode(parsed);
    }

    method RunCore(raw: S.CatCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.stdinRegion, io.statusObservationsRegion, io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
