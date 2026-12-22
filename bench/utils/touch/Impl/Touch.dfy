include "../../../core/CliTypes.dfy"
include "CliSupport.dfy"
include "../Spec/TouchSchema.dfy"
include "TouchCore.dfy"
include "../Proof/TouchProof.dfy"
include "../Spec/TouchSpec.dfy"

module Touch {
  import BenchIO
  import TP = TouchProof
  import BenchWorld
  import CliTypes
  import BenchItem
  import TouchSchema
  import Core = TouchCore
  import TS = TouchSpec

  class {:termination false} TouchBenchmarkItem extends BenchItem.BenchmarkItemTwostate<TouchSchema.TouchCmdRaw> {
    constructor()
    {
    }

    method Name() returns (name: string)
    {
      name := "touch";
    }

    method Schema() returns (schema: CliTypes.CliSchema)
    {
      schema := TouchSchema.Schema();
    }

    method ParseConfig() returns (cfg: CliTypes.ParseConfig)
    {
      cfg := TouchSchema.ParserConfig();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: TouchSchema.TouchCmdRaw)
    {
      raw := TouchSchema.Decode(parsed);
    }

    method FormatParseError(err: CliTypes.ParseError) returns (msg: BenchWorld.Bytes)
    {
      msg := TouchSchema.FormatParseError(err);
    }

    method PlanParseFailure(err: CliTypes.ParseError, argv: seq<string>) returns (plan: CliTypes.CliPlan<TouchSchema.TouchCmdRaw>)
    {
      plan := TouchSchema.PlanParseFailure(err, argv);
    }

    method RunCore(raw: TouchSchema.TouchCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.fsRegion, io.stdoutRegion, io.stderrRegion, io.stdoutTimestampRegion
      ensures TS.Spec(raw, io, exit)
    {
      exit := Core.RunCore(raw, io);
      TP.CoreSummaryImpliesSpec(raw, io, exit);
    }
  }
}
