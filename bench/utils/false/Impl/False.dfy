include "../../../core/CliSupport.dfy"
include "../Spec/FalseSpec.dfy"
include "FalseCore.dfy"
include "../Proof/FalseProof.dfy"

module False {
  import BenchIO
  import BenchItem
  import CliTypes
  import S = FalseSchema
  import Core = FalseCore
  import Proof = FalseProof
  import Spec = FalseSpec

  class FalseBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.FalseCmdRaw> {
    constructor() {}

    method Name() returns (name: string)
    {
      name := "false";
    }

    method Schema() returns (schema: CliTypes.CliSchema)
    {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.FalseCmdRaw)
    {
      raw := S.Decode(parsed);
    }

    // GNU false only compares its arguments with "--help" and "--version".
    method UsesArgumentText() returns (uses: bool)
    {
      uses := false;
    }

    // GNU false has no options: "--" and "-x" are arguments like any other.
    method PlanArgv(argv: seq<string>, posixlyCorrect: bool) returns (plan: CliTypes.CliPlan<S.FalseCmdRaw>)
    {
      plan := CliTypes.CliRun(S.FalseCmdRaw(if argv == [] then [] else argv[1..]));
    }

    method RunCore(raw: S.FalseCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
