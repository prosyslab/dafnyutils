include "../../../core/CliSupport.dfy"
include "../Spec/CutSpec.dfy"
include "CutCore.dfy"
include "../Proof/CutProof.dfy"

module Cut {
  import BenchIO
  import BenchItem
  import CliTypes
  import S = CutSchema
  import Core = CutCore
  import Proof = CutProof
  import Spec = CutSpec

  class CutBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.CutCmdRaw> {
    constructor() {}

    method Name() returns (name: string)
    {
      name := "cut";
    }

    method Schema() returns (schema: CliTypes.CliSchema)
    {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.CutCmdRaw)
    {
      raw := S.Decode(parsed);
    }

    // A second list ends the run where GNU reads it.
    method EndsEarly(raw: S.CutCmdRaw) returns (ends: bool)
    {
      ends := |raw.lists| > 1;
    }

    method RunCore(raw: S.CutCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.stdinRegion, io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
