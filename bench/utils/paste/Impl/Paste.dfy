include "../../../core/CliSupport.dfy"
include "../Spec/PasteSpec.dfy"
include "PasteCore.dfy"
include "../Proof/PasteProof.dfy"

module Paste {
  import BenchIO
  import BenchItem
  import CliTypes
  import S = PasteSchema
  import Core = PasteCore
  import Proof = PasteProof
  import Spec = PasteSpec

  class PasteBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.PasteCmdRaw> {
    constructor() {}

    method Name() returns (name: string)
    {
      name := "paste";
    }

    method Schema() returns (schema: CliTypes.CliSchema)
    {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.PasteCmdRaw)
    {
      raw := S.Decode(parsed);
    }

    method RunCore(raw: S.PasteCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.stdinRegion, io.statusObservationsRegion, io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
