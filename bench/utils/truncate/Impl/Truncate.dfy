include "../../../core/CliSupport.dfy"
include "../Spec/TruncateSpec.dfy"
include "TruncateCore.dfy"
include "../Proof/TruncateProof.dfy"

module Truncate {
  export
    provides BenchIO, BenchItem, CliTypes, S, Core, Spec, Proof, TruncateBenchmarkItem._ctor, TruncateBenchmarkItem.Name, TruncateBenchmarkItem.Schema, TruncateBenchmarkItem.Decode, TruncateBenchmarkItem.EndsEarly, TruncateBenchmarkItem.RunCore
    reveals TruncateBenchmarkItem

  import BenchIO
  import BenchItem
  import CliTypes
  import S = TruncateSchema
  import Core = TruncateCore
  import Spec = TruncateSpec
  import Proof = TruncateProof

  class TruncateBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.TruncateCmdRaw> {
    constructor() {}

    method Name() returns (name: string) {
      name := "truncate";
    }

    method Schema() returns (schema: CliTypes.CliSchema) {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.TruncateCmdRaw) {
      raw := S.Decode(parsed);
    }

    // GNU refuses a bad size while it reads the options.
    method EndsEarly(raw: S.TruncateCmdRaw) returns (ends: bool) {
      var modifier := Spec.Absolute;
      for i := 0 to |raw.sizes| {
        ends, modifier := RefusesSize(raw.sizes[i], modifier);
        if ends {
          return;
        }
      }
      return false;
    }

    // The verdict of `Spec.VerdictAt`, read in a loop because the text can be long. `modifier` is that of the
    // earlier sizes and `next` includes this one.
    method RefusesSize(text: string, modifier: Spec.Modifier) returns (refuses: bool, next: Spec.Modifier) {
      next := modifier;
      var at := SpacesEnd(text, 0);
      var prefix := if at < |text| then Spec.PrefixModifier(text[at]) else Spec.Absolute;
      if !prefix.Absolute? {
        at := SpacesEnd(text, at + 1);
      }
      var signed, negative := at < |text| && text[at] in "+-", at < |text| && text[at] == '-';
      if signed {
        if !prefix.Absolute? || !modifier.Absolute? {
          return true, next;
        }
        at := at + 1;
      }
      var first, value := at, 0;
      while at < |text| && Spec.IsDigit(text[at])
        invariant at <= |text|
      {
        // A larger value is refused whatever follows, so it need not grow.
        value := if value > Spec.MaxSize + 1 then value else 10 * value + (text[at] as int - '0' as int);
        at := at + 1;
      }
      var multiplier := Spec.Multiplier(text[at..]);
      if multiplier == 0 || (first == at && (signed || at == |text|)) {
        return true, next;
      }
      var magnitude := (if first == at then 1 else value) * multiplier;
      var count := if negative then -magnitude else magnitude;
      next := if !prefix.Absolute? then prefix else if signed then Spec.Relative else modifier;
      refuses := !(Spec.MinSize <= count <= Spec.MaxSize) || ((next.RoundDown? || next.RoundUp?) && count == 0);
    }

    method SpacesEnd(text: string, start: nat) returns (end: nat)
      requires start <= |text|
      ensures start <= end <= |text|
    {
      end := start;
      while end < |text| && Spec.IsSpace(text[end])
        invariant start <= end <= |text|
      {
        end := end + 1;
      }
    }

    method RunCore(raw: S.TruncateCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.fsRegion, io.statusObservationsRegion, io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
