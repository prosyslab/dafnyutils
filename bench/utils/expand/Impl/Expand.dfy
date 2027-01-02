include "../../../core/CliSupport.dfy"
include "../Spec/ExpandSpec.dfy"
include "ExpandCore.dfy"
include "../Proof/ExpandProof.dfy"

module Expand {
  import BenchIO
  import BenchItem
  import CliTypes
  import S = ExpandSchema
  import Core = ExpandCore
  import Proof = ExpandProof
  import Spec = ExpandSpec

  class ExpandBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.ExpandCmdRaw> {
    constructor() {}

    method Name() returns (name: string)
    {
      name := "expand";
    }

    method Schema() returns (schema: CliTypes.CliSchema)
    {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.ExpandCmdRaw)
    {
      raw := S.Decode(parsed);
    }

    method EndsEarly(raw: S.ExpandCmdRaw) returns (ends: bool)
    {
      ends := Spec.Refuses(raw.tabLists);
    }

    method RunCore(raw: S.ExpandCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.stdinRegion, io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
