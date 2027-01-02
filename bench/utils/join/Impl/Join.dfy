include "../../../core/CliSupport.dfy"
include "../Spec/JoinSpec.dfy"
include "JoinCore.dfy"
include "../Proof/JoinProof.dfy"

module Join {
  import BenchIO
  import BenchItem
  import CliTypes
  import S = JoinSchema
  import Core = JoinCore
  import Proof = JoinProof
  import Spec = JoinSpec

  class JoinBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.JoinCmdRaw> {
    constructor() {}

    method Name() returns (name: string)
    {
      name := "join";
    }

    method Schema() returns (schema: CliTypes.CliSchema)
    {
      schema := S.Schema();
    }

    // join reads operands and options in the order of the command line.
    method ParseConfig() returns (cfg: CliTypes.ParseConfig)
    {
      cfg := CliTypes.ParseConfig(CliTypes.GNU_InOrder);
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.JoinCmdRaw)
    {
      raw := S.Decode(parsed);
    }

    // A refused argument before a command-line error wins, so the specification decides.
    method PlanParseFailure(result: CliTypes.ParseResult) returns (plan: CliTypes.CliPlan<S.JoinCmdRaw>)
      requires result.errors != []
      decreases *
    {
      var raw := S.Decode(result.parsed);
      plan := CliTypes.CliRun(raw.(errors := [result.errors[0].error]));
    }

    // The message for a missing operand names the last argument of the command line.
    method PlanArgv(argv: seq<string>, posixlyCorrect: bool) returns (plan: CliTypes.CliPlan<S.JoinCmdRaw>)
      decreases *
    {
      plan := PlanOptions(argv, posixlyCorrect);
      if plan.CliRun? && |argv| > 1 {
        plan := CliTypes.CliRun(plan.raw.(last := argv[|argv| - 1]));
      }
    }

    method RunCore(raw: S.JoinCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.stdinRegion, io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
