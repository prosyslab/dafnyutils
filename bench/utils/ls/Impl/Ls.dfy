include "../../../core/CliSupport.dfy"
include "../Spec/LsSpec.dfy"
include "LsCore.dfy"
include "../Proof/LsProof.dfy"

module Ls {
  import BenchIO
  import BenchItem
  import CliText
  import CliTypes
  import S = LsSchema
  import Spec = LsSpec
  import Core = LsCore
  import Proof = LsProof

  class LsBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.LsCmdRaw> {
    constructor()
    {
    }

    method Name() returns (name: string)
    {
      name := "ls";
    }

    method Schema() returns (schema: CliTypes.CliSchema)
    {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.LsCmdRaw)
    {
      raw := S.Decode(parsed);
    }

    // ls ends with the status of serious trouble.
    method FailureExit() returns (exit: int)
    {
      exit := 2;
    }

    // After --help, --version or a refused value nothing later matters.
    method EndsEarly(raw: S.LsCmdRaw) returns (ends: bool)
    {
      for i := 0 to |raw.given| {
        var refuses := false;
        match raw.given[i] {
          case SizeGiven(size) => refuses := RefusesSize(size);
          case WordGiven(word) => refuses := !CliText.MatchWord(word, Spec.TimeWords).WordMatched?;
          case LetterGiven(_) =>
        }
        if refuses {
          return true;
        }
      }
      ends := !raw.mode.ModeRun?;
    }

    // Whether GNU refuses a SIZE: reads the number that `Spec.SizeOf` describes and judges it.
    method RefusesSize(text: string) returns (refuses: bool)
    {
      var size := if text != "" && text[0] == '\'' then text[1..] else text;
      if size != "" && (size <= "human-readable" || size <= "si") {
        return false;
      }
      var at := 0;
      while at < |size| && size[at] in Spec.Blanks {
        at := at + 1;
      }
      if at < |size| && size[at] == '+' {
        at := at + 1;
      }
      var value: nat, rest := 1, size;
      if at < |size| && size[at] in "0123456789" {
        var radix := Spec.RadixAt(size, at);
        var end := radix.start;
        value := 0;
        while end < |size| && size[end] in radix.digits
          invariant end <= |size|
        {
          value := value * radix.base + Spec.DigitValue(size[end]);
          end := end + 1;
        }
        rest := size[end..];
      } else if size == "" || size[0] !in Spec.SuffixLetters {
        return true;
      }
      refuses := Spec.Verdict(value, rest, Spec.UnitText(size)).Unusable?;
    }

    // GNU stops at the first command-line error, after it has judged the values before it.
    method PlanParseFailure(result: CliTypes.ParseResult) returns (plan: CliTypes.CliPlan<S.LsCmdRaw>)
      requires result.errors != []
      decreases *
    {
      var raw := S.Decode(result.parsed);
      var ends := EndsEarly(raw);
      plan := CliTypes.CliRun(if ends then raw else raw.(mode := S.ModeUsageError(result.errors[0].error)));
    }

    method RunCore(raw: S.LsCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.directoryStateRegion, io.statusObservationsRegion, io.nowRegion, io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
