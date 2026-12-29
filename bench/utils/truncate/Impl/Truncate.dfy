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
      var sizes, refused, _, _ := Core.ScanSizes(raw.sizes);
      ends := refused < |sizes|;
    }

    method RunCore(raw: S.TruncateCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.fsRegion, io.statusObservationsRegion, io.stdinRegion, io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
