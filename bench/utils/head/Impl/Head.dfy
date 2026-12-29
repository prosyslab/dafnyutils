include "../../../core/CliSupport.dfy"
include "HeadCore.dfy"
include "../Proof/HeadProof.dfy"

module Head {
  import BenchIO
  import BenchItem
  import CliTypes
  import S = HeadSchema
  import Core = HeadCore
  import Proof = HeadProof
  import Spec = HeadSpec

  class HeadBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.HeadCmdRaw> {
    constructor() {}

    method Name() returns (name: string)
    {
      name := "head";
    }

    method Schema() returns (schema: CliTypes.CliSchema)
    {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.HeadCmdRaw)
    {
      raw := S.Decode(parsed);
    }

    method EndsEarly(raw: S.HeadCmdRaw) returns (ends: bool)
    {
      ends := Core.AnyRefused(raw.counts);
    }

    // An old form such as -5q is taken out before getopt_long reads the rest. With a letter that GNU does not
    // know, the run ends there.
    method PlanArgv(argv: seq<string>, posixlyCorrect: bool) returns (plan: CliTypes.CliPlan<S.HeadCmdRaw>)
      decreases *
    {
      if |argv| >= 2 && S.IsOldForm(argv[1]) {
        var form := argv[1][1..];
        var bad, letter, selection, headers, zero := Core.ReadOldForm(form);
        if bad {
          plan := CliTypes.CliRun(S.HeadCmdRaw(S.ModeRun, [], S.ByNumber, false, form, []));
          return;
        }
        plan := PlanOptions([argv[0]] + argv[2..], posixlyCorrect);
        if plan.CliRun? {
          plan := CliTypes.CliRun(plan.raw.(oldForm := form));
        }
      } else {
        plan := PlanOptions(argv, posixlyCorrect);
      }
    }

    method RunCore(raw: S.HeadCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.stdinRegion, io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
