include "../../../core/CliSupport.dfy"
include "../Spec/Base64Spec.dfy"
include "Base64Core.dfy"
include "../Proof/Base64Proof.dfy"

module Base64 {
  import BenchIO
  import BenchItem
  import CliTypes
  import S = Base64Schema
  import Core = Base64Core
  import Proof = Base64Proof
  import Spec = Base64Spec

  class Base64BenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.Base64CmdRaw> {
    constructor() {}

    method Name() returns (name: string)
    {
      name := "base64";
    }

    method Schema() returns (schema: CliTypes.CliSchema)
    {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.Base64CmdRaw)
    {
      raw := S.Decode(parsed);
    }

    method EndsEarly(raw: S.Base64CmdRaw) returns (ends: bool)
    {
      ends := Spec.Refuses(raw.wraps);
    }

    method RunCore(raw: S.Base64CmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.stdinRegion, io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
