include "../../../core/CliSupport.dfy"
include "../Spec/DirnameSpec.dfy"
include "DirnameCore.dfy"
include "../Proof/DirnameProof.dfy"

module Dirname {
  import BenchIO
  import BenchItem
  import CliTypes
  import S = DirnameSchema
  import Core = DirnameCore
  import Proof = DirnameProof
  import Spec = DirnameSpec

  class DirnameBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.DirnameCmdRaw> {
    constructor() {}

    method Name() returns (name: string)
    {
      name := "dirname";
    }

    method Schema() returns (schema: CliTypes.CliSchema)
    {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.DirnameCmdRaw)
    {
      raw := S.Decode(parsed);
    }

    method RunCore(raw: S.DirnameCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
