include "../../../core/CliSupport.dfy"
include "../Spec/LsSpec.dfy"
include "LsCore.dfy"
include "../Proof/LsProof.dfy"

module Ls {
  import BenchIO
  import BenchItem
  import CliTypes
  import S = LsSchema
  import Spec = LsSpec
  import Core = LsCore
  import Proof = LsProof

  class LsBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.LsCmdRaw> {
    constructor()
    {
    }

    method Name() returns (name: string)
    {
      name := "ls";
    }

    method Schema() returns (schema: CliTypes.CliSchema)
    {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.LsCmdRaw)
    {
      raw := S.Decode(parsed);
    }

    // ls ends with the status of serious trouble.
    method FailureExit() returns (exit: int)
    {
      exit := 2;
    }

    // After --help, --version or a refused value nothing later matters.
    method EndsEarly(raw: S.LsCmdRaw) returns (ends: bool)
    {
      var stop, _ := Core.ReadGiven(raw.given);
      ends := !raw.mode.ModeRun? || stop < |raw.given|;
    }

    // GNU stops at the first command-line error, after it has judged the values before it.
    method PlanParseFailure(result: CliTypes.ParseResult) returns (plan: CliTypes.CliPlan<S.LsCmdRaw>)
      requires result.errors != []
      decreases *
    {
      var raw := S.Decode(result.parsed);
      var ends := EndsEarly(raw);
      plan := CliTypes.CliRun(if ends then raw else raw.(mode := S.ModeUsageError(result.errors[0].error)));
    }

    method RunCore(raw: S.LsCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.directoryStateRegion, io.statusObservationsRegion, io.nowRegion, io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
