include "../../../core/CliSupport.dfy"
include "../Spec/ExprSpec.dfy"
include "ExprCore.dfy"
include "../Proof/ExprProof.dfy"

module Expr {
  export
    provides BenchIO, BenchItem, CliTypes, S, Core, Spec, Proof, ExprBenchmarkItem._ctor, ExprBenchmarkItem.Name, ExprBenchmarkItem.Schema, ExprBenchmarkItem.Decode, ExprBenchmarkItem.FailureExit, ExprBenchmarkItem.PlanArgv, ExprBenchmarkItem.RunCore
    reveals ExprBenchmarkItem

  import BenchIO
  import BenchItem
  import CliTypes
  import S = ExprSchema
  import Core = ExprCore
  import Spec = ExprSpec
  import Proof = ExprProof

  class ExprBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.ExprCmdRaw> {
    constructor() {}

    method Name() returns (name: string) {
      name := "expr";
    }

    method Schema() returns (schema: CliTypes.CliSchema) {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.ExprCmdRaw) {
      raw := S.Decode(parsed);
    }

    method FailureExit() returns (exit: int) {
      exit := 2;
    }

    // GNU expr reads its own arguments: "--help" counts only alone and "--" only first.
    method PlanArgv(argv: seq<string>, posixlyCorrect: bool) returns (plan: CliTypes.CliPlan<S.ExprCmdRaw>) {
      plan := CliTypes.CliRun(S.ExprCmdRaw(if argv == [] then [] else argv[1..]));
    }

    method RunCore(raw: S.ExprCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
