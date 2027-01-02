include "../../../core/CliSupport.dfy"
include "../Spec/UniqSpec.dfy"
include "UniqCore.dfy"
include "../Proof/UniqProof.dfy"

module Uniq {
  import BenchIO
  import BenchItem
  import CliTypes
  import S = UniqSchema
  import Core = UniqCore
  import Proof = UniqProof
  import Spec = UniqSpec

  class {:termination false} UniqBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.UniqCmdRaw> {
    constructor() {}

    method Name() returns (name: string)
    {
      name := "uniq";
    }

    method Schema() returns (schema: CliTypes.CliSchema)
    {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.UniqCmdRaw)
    {
      raw := S.Decode(parsed);
    }

    // A third file operand ends the run when GNU meets it.
    method EndsEarly(raw: S.UniqCmdRaw) returns (ends: bool)
    {
      ends := |S.Operands(raw.operands, raw.operandsAmongOptions, false)| > 2;
    }

    method RunCore(raw: S.UniqCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.stdinRegion, io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
