include "../../../core/CliSupport.dfy"
include "../Spec/MkdirSpec.dfy"
include "MkdirCore.dfy"
include "../Proof/MkdirProof.dfy"

module Mkdir {
  export
    provides BenchIO, BenchItem, CliTypes, S, Core, Spec, Proof, MkdirBenchmarkItem._ctor, MkdirBenchmarkItem.Name, MkdirBenchmarkItem.Schema, MkdirBenchmarkItem.Decode, MkdirBenchmarkItem.RunCore
    reveals MkdirBenchmarkItem

  import BenchIO
  import BenchItem
  import CliTypes
  import S = MkdirSchema
  import Core = MkdirCore
  import Spec = MkdirSpec
  import Proof = MkdirProof

  class MkdirBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.MkdirCmdRaw> {
    constructor() {}

    method Name() returns (name: string) {
      name := "mkdir";
    }

    method Schema() returns (schema: CliTypes.CliSchema) {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.MkdirCmdRaw) {
      raw := S.Decode(parsed);
    }

    method RunCore(raw: S.MkdirCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.fsRegion, io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
