include "../../../core/CliSupport.dfy"
include "../Spec/SeqSpec.dfy"
include "SeqCore.dfy"
include "../Proof/SeqProof.dfy"

module Seq {
  import BenchIO
  import BenchItem
  import CliTypes
  import S = SeqSchema
  import Core = SeqCore
  import Proof = SeqProof
  import Spec = SeqSpec

  class SeqBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.SeqCmdRaw> {
    constructor() {}

    method Name() returns (name: string)
    {
      name := "seq";
    }

    method Schema() returns (schema: CliTypes.CliSchema)
    {
      schema := S.Schema();
    }

    // A negative number is an operand, and the first operand ends the options.
    method ParseConfig() returns (cfg: CliTypes.ParseConfig)
    {
      cfg := CliTypes.ParseConfig(CliTypes.POSIX_StopAtFirst, false, true);
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.SeqCmdRaw)
    {
      raw := S.Decode(parsed);
    }

    method RunCore(raw: S.SeqCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
