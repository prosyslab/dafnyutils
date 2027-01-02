include "../../../core/CliSupport.dfy"
include "../Spec/FoldSpec.dfy"
include "FoldCore.dfy"
include "../Proof/FoldProof.dfy"

module Fold {
  import BenchIO
  import BenchItem
  import CliTypes
  import S = FoldSchema
  import Core = FoldCore
  import Proof = FoldProof
  import Spec = FoldSpec

  class FoldBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.FoldCmdRaw> {
    constructor() {}

    method Name() returns (name: string)
    {
      name := "fold";
    }

    method Schema() returns (schema: CliTypes.CliSchema)
    {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.FoldCmdRaw)
    {
      raw := S.Decode(parsed);
    }

    method EndsEarly(raw: S.FoldCmdRaw) returns (ends: bool)
    {
      ends := Spec.Refuses(raw.widths);
    }

    method RunCore(raw: S.FoldCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.stdinRegion, io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
