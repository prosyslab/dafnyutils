include "../../../core/CliSupport.dfy"
include "../Spec/DuSpec.dfy"
include "DuCore.dfy"
include "../Proof/DuProof.dfy"

module Du {
  import BenchIO
  import BenchItem
  import CliTypes
  import S = DuSchema
  import Spec = DuSpec
  import Core = DuCore
  import Proof = DuProof

  class DuBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.DuCmdRaw> {
    constructor()
    {
    }

    method Name() returns (name: string)
    {
      name := "du";
    }

    method Schema() returns (schema: CliTypes.CliSchema)
    {
      schema := S.Schema();
    }

    // GNU reports a command-line error and reads on.
    method ParseConfig() returns (cfg: CliTypes.ParseConfig)
    {
      cfg := CliTypes.ParseConfig(CliTypes.GNU_Permute, true);
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.DuCmdRaw)
    {
      raw := S.Decode(parsed, []);
    }

    // After --help, --version or a refused SIZE nothing later matters.
    method EndsEarly(raw: S.DuCmdRaw) returns (ends: bool)
    {
      var stop, _, _ := Core.ReadSizes(raw.given);
      ends := !raw.mode.ModeRun? || stop < |raw.given|;
    }

    method PlanParseFailure(result: CliTypes.ParseResult) returns (plan: CliTypes.CliPlan<S.DuCmdRaw>)
      requires result.errors != []
      decreases *
    {
      var raw := S.Decode(result.parsed, result.errors);
      plan := CliTypes.CliRun(raw);
    }

    method RunCore(raw: S.DuCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.statusObservationsRegion, io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
