include "CliSupport.dfy"
include "../Spec/TsortSpec.dfy"
include "TsortCore.dfy"
include "../Proof/TsortProof.dfy"

module Tsort {
  import BenchIO
  import BenchWorld
  import BenchItem
  import CliTypes
  import S = TsortSchema
  import Core = TsortCore
  import Spec = TsortSpec

  class TsortBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.TsortCmdRaw> {
    constructor() {}

    method Name() returns (name: string) {
      name := "tsort";
    }

    method Schema() returns (schema: CliTypes.CliSchema) {
      schema := S.Schema();
    }

    method ParseConfig() returns (cfg: CliTypes.ParseConfig) {
      cfg := S.ParserConfig();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.TsortCmdRaw) {
      raw := S.Decode(parsed);
    }

    method FormatParseError(err: CliTypes.ParseError) returns (msg: BenchWorld.Bytes) {
      msg := S.ParseErrorText(err);
    }

    method PlanParseFailure(err: CliTypes.ParseError, argv: seq<string>)
      returns (plan: CliTypes.CliPlan<S.TsortCmdRaw>)
      decreases *
    {
      plan := S.PlanParseFailure(err, argv);
    }

    method RunCore(raw: S.TsortCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies (if raw.mode == S.ModeRun && Spec.InputPath(raw) == "-" then {io.stdinRegion} else {}),
               io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      exit := Core.RunCore(raw, io);
    }
  }
}
