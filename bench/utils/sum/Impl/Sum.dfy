include "CliSupport.dfy"
include "../Spec/SumSpec.dfy"
include "../Impl/SumCore.dfy"
include "../Proof/SumProof.dfy"

module Sum {
  import BenchIO
  import BenchWorld
  import BenchItem
  import CliTypes
  import S = SumSchema
  import Core = SumCore
  import Spec = SumSpec
  import Proof = SumProof

  class SumBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.SumCmdRaw> {
    constructor() {}

    method Name() returns (name: string) {
      name := "sum";
    }

    method Schema() returns (schema: CliTypes.CliSchema) {
      schema := S.Schema();
    }

    method ParseConfig() returns (cfg: CliTypes.ParseConfig) {
      cfg := S.ParserConfig();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.SumCmdRaw) {
      raw := S.Decode(parsed);
    }

    method FormatParseError(err: CliTypes.ParseError) returns (msg: BenchWorld.Bytes) {
      msg := Spec.ParseErrorText(err);
    }

    // `sum --help -x` prints help: --help is handled before getopt reaches -x.
    method PlanParseFailure(err: CliTypes.ParseError, argv: seq<string>)
      returns (plan: CliTypes.CliPlan<S.SumCmdRaw>)
      decreases *
    {
      match S.PriorRequest(argv, 1, err.tokenIndex)
      case RequestHelp =>
        plan := CliTypes.CliRun(S.SumCmdRaw(true, false, false, false, 0, -1, -1, -1, []));
      case RequestVersion =>
        plan := CliTypes.CliRun(S.SumCmdRaw(false, true, false, false, -1, 0, -1, -1, []));
      case RequestNone =>
        var msg := FormatParseError(err);
        plan := CliTypes.CliEarlyExit(1, [], msg);
    }

    method RunCore(raw: S.SumCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.stdinRegion, io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      exit := Core.RunCore(raw, io);
      Proof.CoreSummaryImpliesSpec(raw, io, exit);
    }
  }
}
