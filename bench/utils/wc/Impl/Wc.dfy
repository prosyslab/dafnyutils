include "../../../core/CliSupport.dfy"
include "../Spec/WcSpec.dfy"
include "WcCore.dfy"
include "../Proof/WcProof.dfy"

module Wc {
  import BenchIO
  import BenchItem
  import CliTypes
  import S = WcSchema
  import Core = WcCore
  import Proof = WcProof
  import Spec = WcSpec

  class WcBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.WcCmdRaw> {
    constructor() {}

    method Name() returns (name: string)
    {
      name := "wc";
    }

    method Schema() returns (schema: CliTypes.CliSchema)
    {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.WcCmdRaw)
    {
      raw := S.Decode(parsed);
    }

    method RunCore(raw: S.WcCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.stdinRegion, io.statusObservationsRegion, io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
