include "../../../core/CliSupport.dfy"
include "../Spec/TrSpec.dfy"
include "TrCore.dfy"
include "../Proof/TrProof.dfy"

module Tr {
  import BenchIO
  import BenchItem
  import CliTypes
  import S = TrSchema
  import Core = TrCore
  import Proof = TrProof
  import Spec = TrSpec

  class TrBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.TrCmdRaw> {
    constructor() {}

    method Name() returns (name: string)
    {
      name := "tr";
    }

    method Schema() returns (schema: CliTypes.CliSchema)
    {
      schema := S.Schema();
    }

    // GNU tr ends the options at the first operand.
    method ParseConfig() returns (cfg: CliTypes.ParseConfig)
    {
      cfg := CliTypes.ParseConfig(CliTypes.POSIX_StopAtFirst);
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.TrCmdRaw)
    {
      raw := S.Decode(parsed);
    }

    method RunCore(raw: S.TrCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.stdinRegion, io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
