include "../../../core/CliSupport.dfy"
include "../Spec/LnSpec.dfy"
include "LnCore.dfy"
include "../Proof/LnProof.dfy"

module Ln {
  export
    provides BenchIO, BenchItem, CliTypes, S, Core, Spec, Proof, LnBenchmarkItem._ctor, LnBenchmarkItem.Name, LnBenchmarkItem.Schema, LnBenchmarkItem.Decode, LnBenchmarkItem.RunCore
    reveals LnBenchmarkItem

  import BenchIO
  import BenchItem
  import CliTypes
  import S = LnSchema
  import Core = LnCore
  import Spec = LnSpec
  import Proof = LnProof

  class LnBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.LnCmdRaw> {
    constructor() {}

    method Name() returns (name: string) {
      name := "ln";
    }

    method Schema() returns (schema: CliTypes.CliSchema) {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.LnCmdRaw) {
      raw := S.Decode(parsed);
    }

    method RunCore(raw: S.LnCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.fsRegion, io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
