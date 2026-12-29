include "../../../core/CliSupport.dfy"
include "../Spec/CommSpec.dfy"
include "CommCore.dfy"
include "../Proof/CommProof.dfy"

module Comm {
  import BenchIO
  import BenchItem
  import CliTypes
  import S = CommSchema
  import CS = CommSpec
  import Core = CommCore
  import Proof = CommProof

  class {:termination false} CommBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.CommCmdRaw> {
    constructor()
    {
    }

    method Name() returns (name: string)
    {
      name := "comm";
    }

    method Schema() returns (schema: CliTypes.CliSchema)
    {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.CommCmdRaw)
    {
      raw := S.Decode(parsed);
    }

    // A second delimiter that differs ends the run where GNU reads it.
    method EndsEarly(raw: S.CommCmdRaw) returns (ends: bool)
    {
      ends := CS.Conflicting(raw.delimiters);
    }

    method RunCore(raw: S.CommCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.stdinRegion, io.stdoutRegion, io.stderrRegion
      ensures CS.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
