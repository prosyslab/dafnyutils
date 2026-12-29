include "../../../core/CliSupport.dfy"
include "TailCore.dfy"
include "../Proof/TailProof.dfy"

module Tail {
  import BenchIO
  import BenchItem
  import CliTypes
  import S = TailSchema
  import Core = TailCore
  import Proof = TailProof
  import Spec = TailSpec

  class TailBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.TailCmdRaw> {
    constructor() {}

    method Name() returns (name: string)
    {
      name := "tail";
    }

    method Schema() returns (schema: CliTypes.CliSchema)
    {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.TailCmdRaw)
    {
      raw := S.Decode(parsed);
    }

    method EndsEarly(raw: S.TailCmdRaw) returns (ends: bool)
    {
      ends := Core.AnyRefused(raw.counts);
    }

    // An old form such as -5 is taken out before getopt_long reads the rest. An old form that asks to follow,
    // such as -5f, is refused like -f.
    method PlanArgv(argv: seq<string>, posixlyCorrect: bool) returns (plan: CliTypes.CliPlan<S.TailCmdRaw>)
      decreases *
    {
      if S.TakesOldForm(argv) {
        var form := argv[1];
        if form[|form| - 1] == 'f' {
          plan := PlanOptions([argv[0], "-f"] + argv[2..], posixlyCorrect);
        } else {
          plan := PlanOptions([argv[0]] + argv[2..], posixlyCorrect);
          if plan.CliRun? {
            plan := CliTypes.CliRun(plan.raw.(oldForm := form));
          }
        }
      } else {
        plan := PlanOptions(argv, posixlyCorrect);
      }
    }

    method RunCore(raw: S.TailCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.stdinRegion, io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
