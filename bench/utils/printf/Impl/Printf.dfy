include "../../../core/CliSupport.dfy"
include "../Spec/PrintfSpec.dfy"
include "PrintfCore.dfy"
include "../Proof/PrintfProof.dfy"

module Printf {
  export
    provides BenchIO, BenchItem, CliTypes, S, Core, Spec, Proof, PrintfBenchmarkItem._ctor, PrintfBenchmarkItem.Name, PrintfBenchmarkItem.Schema, PrintfBenchmarkItem.Decode, PrintfBenchmarkItem.PlanArgv, PrintfBenchmarkItem.RunCore
    reveals PrintfBenchmarkItem

  import BenchIO
  import BenchItem
  import CliTypes
  import S = PrintfSchema
  import Core = PrintfCore
  import Spec = PrintfSpec
  import Proof = PrintfProof

  class PrintfBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.PrintfCmdRaw> {
    constructor() {}

    method Name() returns (name: string) {
      name := "printf";
    }

    method Schema() returns (schema: CliTypes.CliSchema) {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.PrintfCmdRaw) {
      raw := S.Decode(parsed);
    }

    // GNU printf reads its own arguments: "--help" counts only alone and "--" only first.
    method PlanArgv(argv: seq<string>, posixlyCorrect: bool) returns (plan: CliTypes.CliPlan<S.PrintfCmdRaw>) {
      plan := CliTypes.CliRun(S.PrintfCmdRaw(if argv == [] then [] else argv[1..]));
    }

    method RunCore(raw: S.PrintfCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
