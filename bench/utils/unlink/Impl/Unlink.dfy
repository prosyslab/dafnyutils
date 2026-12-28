include "../../../core/CliSupport.dfy"
include "../Spec/UnlinkSpec.dfy"
include "UnlinkCore.dfy"
include "../Proof/UnlinkProof.dfy"

module Unlink {
  export
    provides BenchIO, BenchItem, CliTypes, S, Core, Spec, Proof, UnlinkBenchmarkItem._ctor, UnlinkBenchmarkItem.Name, UnlinkBenchmarkItem.Schema, UnlinkBenchmarkItem.Decode, UnlinkBenchmarkItem.RunCore
    reveals UnlinkBenchmarkItem

  import BenchIO
  import BenchItem
  import CliTypes
  import S = UnlinkSchema
  import Core = UnlinkCore
  import Spec = UnlinkSpec
  import Proof = UnlinkProof

  class UnlinkBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.UnlinkCmdRaw> {
    constructor() {}

    method Name() returns (name: string) {
      name := "unlink";
    }

    method Schema() returns (schema: CliTypes.CliSchema) {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.UnlinkCmdRaw) {
      raw := S.Decode(parsed);
    }

    method RunCore(raw: S.UnlinkCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.fsRegion, io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
