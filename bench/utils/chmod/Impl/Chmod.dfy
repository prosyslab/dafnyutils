include "../../../core/CliSupport.dfy"
include "../Spec/ChmodSpec.dfy"
include "ChmodCore.dfy"
include "../Proof/ChmodProof.dfy"

module Chmod {
  export
    provides BenchIO, BenchItem, CliTypes, S, Core, Spec, Proof, ChmodBenchmarkItem._ctor, ChmodBenchmarkItem.Name
    provides ChmodBenchmarkItem.Schema, ChmodBenchmarkItem.Decode, ChmodBenchmarkItem.EndsEarly
    provides ChmodBenchmarkItem.RunCore
    reveals ChmodBenchmarkItem

  import BenchIO
  import BenchItem
  import CliTypes
  import S = ChmodSchema
  import Core = ChmodCore
  import Spec = ChmodSpec
  import Proof = ChmodProof

  class ChmodBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.ChmodCmdRaw> {
    constructor() {}

    method Name() returns (name: string) {
      name := "chmod";
    }

    method Schema() returns (schema: CliTypes.CliSchema) {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.ChmodCmdRaw) {
      raw := S.Decode(parsed);
    }

    // --help and --version end the run where they stand.
    method EndsEarly(raw: S.ChmodCmdRaw) returns (ends: bool)
    {
      ends := raw.mode != S.ModeRun;
    }

    method RunCore(raw: S.ChmodCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.fsRegion, io.directoryStateRegion, io.statusObservationsRegion, io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
