include "../../../core/CliSupport.dfy"
include "../Spec/TouchSpec.dfy"
include "TouchCore.dfy"
include "../Proof/TouchProof.dfy"

module Touch {
  export
    provides BenchIO, BenchItem, CliTypes, S, Core, Spec, Proof, TouchBenchmarkItem._ctor, TouchBenchmarkItem.Name, TouchBenchmarkItem.Schema, TouchBenchmarkItem.Decode, TouchBenchmarkItem.PlanParseFailure, TouchBenchmarkItem.RunCore
    reveals TouchBenchmarkItem

  import BenchIO
  import BenchItem
  import CliTypes
  import S = TouchSchema
  import Core = TouchCore
  import Spec = TouchSpec
  import Proof = TouchProof

  class TouchBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.TouchCmdRaw> {
    constructor() {}

    method Name() returns (name: string) {
      name := "touch";
    }

    method Schema() returns (schema: CliTypes.CliSchema) {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.TouchCmdRaw) {
      raw := S.Decode(parsed);
    }

    // GNU judges a -t or --time before it reads on, and only the run can judge a -t. So a later command-line
    // error goes to the run, which reports it unless an earlier check fails.
    method PlanParseFailure(result: CliTypes.ParseResult) returns (plan: CliTypes.CliPlan<S.TouchCmdRaw>)
      requires result.errors != []
      decreases *
    {
      var raw := S.Decode(result.parsed);
      if raw.ending.Complete? {
        raw := raw.(ending := S.BadCommandLine(result.errors[0].error));
      }
      plan := CliTypes.CliRun(raw);
    }

    method RunCore(raw: S.TouchCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.fsRegion, io.nowRegion, io.statusObservationsRegion, io.stdoutTimestampRegion, io.stdoutRegion,
               io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
