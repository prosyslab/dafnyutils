include "../../../core/CliSupport.dfy"
include "../Spec/HeadSpec.dfy"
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
      for i := 0 to |raw.counts| {
        var accepted := AcceptsCount(Spec.CountBody(raw.counts[i].text));
        if !accepted {
          return true;
        }
      }
      return false;
    }

    // Digits and a suffix, or a suffix alone. The value does not matter: GNU takes a larger one as the largest.
    method AcceptsCount(text: string) returns (accepted: bool)
    {
      var start := 0;
      while start < |text| && Spec.IsSpace(text[start])
        invariant start <= |text|
      {
        start := start + 1;
      }
      if start < |text| && text[start] == '+' {
        start := start + 1;
      }
      var end := DigitsEnd(text, start);
      accepted := if start < end then Spec.IsSuffix(text[end..]) else text != "" && Spec.IsSuffix(text);
    }

    method DigitsEnd(text: string, start: nat) returns (end: nat)
      requires start <= |text|
      ensures start <= end <= |text|
    {
      end := start;
      while end < |text| && Spec.IsDigit(text[end])
        invariant start <= end <= |text|
      {
        end := end + 1;
      }
    }

    // An old form such as -5q is taken out before getopt_long reads the rest. With a letter that GNU does not
    // know, the run ends there.
    method PlanArgv(argv: seq<string>, posixlyCorrect: bool) returns (plan: CliTypes.CliPlan<S.HeadCmdRaw>)
      decreases *
    {
      if |argv| >= 2 && S.IsOldForm(argv[1]) {
        var form := argv[1][1..];
        var letters := DigitsEnd(form, 0);
        if exists letter | letter in form[letters..] :: letter !in "cbkmlqvz" {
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
