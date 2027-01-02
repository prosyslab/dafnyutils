include "../../../core/CliSupport.dfy"
include "../Spec/TsortSpec.dfy"
include "TsortCore.dfy"
include "../Proof/TsortProof.dfy"

module Tsort {
  import BenchIO
  import BenchItem
  import CliTypes
  import S = TsortSchema
  import Core = TsortCore
  import Proof = TsortProof
  import Spec = TsortSpec

  class TsortBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.TsortCmdRaw> {
    constructor() {}

    method Name() returns (name: string)
    {
      name := "tsort";
    }

    method Schema() returns (schema: CliTypes.CliSchema)
    {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.TsortCmdRaw)
    {
      raw := S.Decode(parsed);
    }

    method RunCore(raw: S.TsortCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.stdinRegion, io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
