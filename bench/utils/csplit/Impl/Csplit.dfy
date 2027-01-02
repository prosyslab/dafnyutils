include "../../../core/CliSupport.dfy"
include "../Spec/CsplitSpec.dfy"
include "CsplitCore.dfy"
include "../Proof/CsplitProof.dfy"

module Csplit {
  export
    provides BenchIO, BenchItem, CliTypes, S, Core, Spec, Proof, CsplitBenchmarkItem._ctor, CsplitBenchmarkItem.Name, CsplitBenchmarkItem.Schema, CsplitBenchmarkItem.Decode, CsplitBenchmarkItem.EndsEarly, CsplitBenchmarkItem.RunCore
    reveals CsplitBenchmarkItem

  import BenchIO
  import BenchItem
  import CliTypes
  import S = CsplitSchema
  import Core = CsplitCore
  import Spec = CsplitSpec
  import Proof = CsplitProof

  class CsplitBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.CsplitCmdRaw> {
    constructor() {}

    method Name() returns (name: string) {
      name := "csplit";
    }

    method Schema() returns (schema: CliTypes.CliSchema) {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.CsplitCmdRaw) {
      raw := S.Decode(parsed);
    }

    // GNU refuses a bad -n value while it reads the options.
    method EndsEarly(raw: S.CsplitCmdRaw) returns (ends: bool) {
      for i := 0 to |raw.digits| {
        var accepted := AcceptsDigits(raw.digits[i].text);
        if !accepted {
          return true;
        }
      }
      return false;
    }

    // Blanks, a sign and a number from 0 to INT_MAX.
    method AcceptsDigits(text: string) returns (accepted: bool)
    {
      var at := 0;
      while at < |text| && Spec.Blank(text[at]) {
        at := at + 1;
      }
      var negative := at < |text| && text[at] == '-';
      if at < |text| && text[at] in "+-" {
        at := at + 1;
      }
      var first, value := at, 0;
      while at < |text| && Spec.Digit(text[at]) && value <= 2147483647 {
        value := 10 * value + (text[at] as int - '0' as int);
        at := at + 1;
      }
      accepted := first < at == |text| && value <= if negative then 0 else 2147483647;
    }

    method RunCore(raw: S.CsplitCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.fsRegion, io.stdinRegion, io.statusObservationsRegion, io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
