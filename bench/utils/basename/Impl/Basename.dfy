include "../../../core/CliSupport.dfy"
include "../Spec/BasenameSpec.dfy"
include "BasenameCore.dfy"
include "../Proof/BasenameProof.dfy"

module Basename {
  import BenchIO
  import BenchItem
  import CliTypes
  import S = BasenameSchema
  import Core = BasenameCore
  import Proof = BasenameProof
  import Spec = BasenameSpec

  class BasenameBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.BasenameCmdRaw> {
    constructor() {}

    method Name() returns (name: string)
    {
      name := "basename";
    }

    method Schema() returns (schema: CliTypes.CliSchema)
    {
      schema := S.Schema();
    }

    // GNU basename ends the options at the first operand.
    method ParseConfig() returns (cfg: CliTypes.ParseConfig)
    {
      cfg := CliTypes.ParseConfig(CliTypes.POSIX_StopAtFirst);
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.BasenameCmdRaw)
    {
      raw := S.Decode(parsed);
    }

    method RunCore(raw: S.BasenameCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
