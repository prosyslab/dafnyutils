include "../../../core/CliSupport.dfy"
include "../Spec/TrueSpec.dfy"
include "TrueCore.dfy"
include "../Proof/TrueProof.dfy"

module True {
  import BenchIO
  import BenchItem
  import CliTypes
  import S = TrueSchema
  import Core = TrueCore
  import Proof = TrueProof
  import Spec = TrueSpec

  class TrueBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.TrueCmdRaw> {
    constructor() {}

    method Name() returns (name: string)
    {
      name := "true";
    }

    method Schema() returns (schema: CliTypes.CliSchema)
    {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.TrueCmdRaw)
    {
      raw := S.Decode(parsed);
    }

    // GNU true only compares its arguments with "--help" and "--version".
    method UsesArgumentText() returns (uses: bool)
    {
      uses := false;
    }

    // GNU true has no options: "--" and "-x" are arguments like any other.
    method PlanArgv(argv: seq<string>, posixlyCorrect: bool) returns (plan: CliTypes.CliPlan<S.TrueCmdRaw>)
    {
      plan := CliTypes.CliRun(S.TrueCmdRaw(if argv == [] then [] else argv[1..]));
    }

    method RunCore(raw: S.TrueCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
