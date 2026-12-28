include "../../../core/CliSupport.dfy"
include "../Spec/RmdirSpec.dfy"
include "RmdirCore.dfy"
include "../Proof/RmdirProof.dfy"

module Rmdir {
  export
    provides BenchIO, BenchItem, CliTypes, S, Core, Spec, Proof, RmdirBenchmarkItem._ctor, RmdirBenchmarkItem.Name, RmdirBenchmarkItem.Schema, RmdirBenchmarkItem.Decode, RmdirBenchmarkItem.RunCore
    reveals RmdirBenchmarkItem

  import BenchIO
  import BenchItem
  import CliTypes
  import S = RmdirSchema
  import Core = RmdirCore
  import Spec = RmdirSpec
  import Proof = RmdirProof

  class RmdirBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.RmdirCmdRaw> {
    constructor() {}

    method Name() returns (name: string) {
      name := "rmdir";
    }

    method Schema() returns (schema: CliTypes.CliSchema) {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.RmdirCmdRaw) {
      raw := S.Decode(parsed);
    }

    method RunCore(raw: S.RmdirCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.fsRegion, io.dirHandlesRegion, io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
