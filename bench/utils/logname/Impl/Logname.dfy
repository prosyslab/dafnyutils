include "../../../core/CliSupport.dfy"
include "../Spec/LognameSpec.dfy"
include "LognameCore.dfy"
include "../Proof/LognameProof.dfy"

module Logname {
  import BenchIO
  import BenchItem
  import CliTypes
  import S = LognameSchema
  import Core = LognameCore
  import Proof = LognameProof
  import Spec = LognameSpec

  class LognameBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.LognameCmdRaw> {
    constructor() {}

    method Name() returns (name: string)
    {
      name := "logname";
    }

    method Schema() returns (schema: CliTypes.CliSchema)
    {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.LognameCmdRaw)
    {
      raw := S.Decode(parsed);
    }

    method RunCore(raw: S.LognameCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
