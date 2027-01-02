include "../../../core/CliSupport.dfy"
include "../Spec/DuSpec.dfy"
include "DuCore.dfy"
include "../Proof/DuProof.dfy"

module Du {
  import BenchIO
  import BenchItem
  import CliTypes
  import S = DuSchema
  import Spec = DuSpec
  import Core = DuCore
  import Proof = DuProof

  class DuBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.DuCmdRaw> {
    constructor()
    {
    }

    method Name() returns (name: string)
    {
      name := "du";
    }

    method Schema() returns (schema: CliTypes.CliSchema)
    {
      schema := S.Schema();
    }

    // GNU reports a command-line error and reads on.
    method ParseConfig() returns (cfg: CliTypes.ParseConfig)
    {
      cfg := CliTypes.ParseConfig(CliTypes.GNU_Permute, true);
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.DuCmdRaw)
    {
      raw := S.Decode(parsed, []);
    }

    // After --help, --version or a refused SIZE nothing later matters.
    method EndsEarly(raw: S.DuCmdRaw) returns (ends: bool)
    {
      for i := 0 to |raw.given| {
        if raw.given[i].SizeGiven? {
          var refuses := RefusesSize(raw.given[i].size);
          if refuses {
            return true;
          }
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
      } else if size == "" || size[0] !in "eEgGkKmMpPtTyYzZ" {
        return true;
      }
      refuses := Spec.Refusal(Spec.Verdict(value, rest));
    }

    method PlanParseFailure(result: CliTypes.ParseResult) returns (plan: CliTypes.CliPlan<S.DuCmdRaw>)
      requires result.errors != []
      decreases *
    {
      var raw := S.Decode(result.parsed, result.errors);
      plan := CliTypes.CliRun(raw);
    }

    method RunCore(raw: S.DuCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.statusObservationsRegion, io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
