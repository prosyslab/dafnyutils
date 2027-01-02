include "../../../core/CliSupport.dfy"
include "../Spec/NlSpec.dfy"
include "NlCore.dfy"
include "../Proof/NlProof.dfy"

module Nl {
  import BenchIO
  import BenchItem
  import CliTypes
  import S = NlSchema
  import Core = NlCore
  import Proof = NlProof
  import Spec = NlSpec

  class NlBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.NlCmdRaw> {
    constructor() {}

    method Name() returns (name: string)
    {
      name := "nl";
    }

    method Schema() returns (schema: CliTypes.CliSchema)
    {
      schema := S.Schema();
    }

    // GNU reports a bad option and reads on.
    method ParseConfig() returns (cfg: CliTypes.ParseConfig)
    {
      cfg := CliTypes.ParseConfig(CliTypes.GNU_Permute, true);
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.NlCmdRaw)
    {
      raw := S.Decode(parsed, []);
    }

    // After --help, --version or a bad value nothing later matters.
    method EndsEarly(raw: S.NlCmdRaw) returns (ends: bool)
    {
      ends := !raw.mode.ModeRun? || Spec.Complaints(raw) != [];
    }

    method PlanParseFailure(result: CliTypes.ParseResult) returns (plan: CliTypes.CliPlan<S.NlCmdRaw>)
      requires result.errors != []
      decreases *
    {
      var raw := S.Decode(result.parsed, result.errors);
      plan := CliTypes.CliRun(raw);
    }

    method RunCore(raw: S.NlCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.stdinRegion, io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
