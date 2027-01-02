include "../../../core/CliSupport.dfy"
include "../Spec/EchoSpec.dfy"
include "EchoCore.dfy"
include "../Proof/EchoProof.dfy"

module Echo {
  import BenchIO
  import BenchItem
  import CliTypes
  import S = EchoSchema
  import Core = EchoCore
  import Proof = EchoProof
  import Spec = EchoSpec

  class EchoBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.EchoCmdRaw> {
    constructor() {}

    method Name() returns (name: string)
    {
      name := "echo";
    }

    method Schema() returns (schema: CliTypes.CliSchema)
    {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.EchoCmdRaw)
    {
      raw := S.Decode(parsed);
    }

    // GNU echo reads its own options: "--" and unknown options are operands.
    method PlanArgv(argv: seq<string>, posixlyCorrect: bool) returns (plan: CliTypes.CliPlan<S.EchoCmdRaw>)
    {
      plan := CliTypes.CliRun(S.EchoCmdRaw(if argv == [] then [] else argv[1..]));
    }

    method RunCore(raw: S.EchoCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
