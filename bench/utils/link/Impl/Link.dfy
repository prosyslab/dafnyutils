include "../../../core/CliSupport.dfy"
include "../Spec/LinkSpec.dfy"
include "LinkCore.dfy"
include "../Proof/LinkProof.dfy"

module Link {
  export
    provides BenchIO, BenchItem, CliTypes, S, Core, Spec, Proof, LinkBenchmarkItem._ctor, LinkBenchmarkItem.Name, LinkBenchmarkItem.Schema, LinkBenchmarkItem.Decode, LinkBenchmarkItem.RunCore
    reveals LinkBenchmarkItem

  import BenchIO
  import BenchItem
  import CliTypes
  import S = LinkSchema
  import Core = LinkCore
  import Spec = LinkSpec
  import Proof = LinkProof

  class LinkBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.LinkCmdRaw> {
    constructor() {}

    method Name() returns (name: string) {
      name := "link";
    }

    method Schema() returns (schema: CliTypes.CliSchema) {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.LinkCmdRaw) {
      raw := S.Decode(parsed);
    }

    method RunCore(raw: S.LinkCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.fsRegion, io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
