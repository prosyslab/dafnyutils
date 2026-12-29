include "../../../core/CliSupport.dfy"
include "../Spec/CpSpec.dfy"
include "CpCore.dfy"
include "../Proof/CpProof.dfy"

module Cp {
  export
    provides BenchIO, BenchItem, CliTypes, S, Core, Spec, Proof, CpBenchmarkItem._ctor, CpBenchmarkItem.Name
    provides CpBenchmarkItem.Schema, CpBenchmarkItem.Decode, CpBenchmarkItem.EndsEarly, CpBenchmarkItem.RunCore
    reveals CpBenchmarkItem

  import BenchIO
  import BenchItem
  import CliTypes
  import S = CpSchema
  import Core = CpCore
  import Spec = CpSpec
  import Proof = CpProof

  class CpBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.CpCmdRaw> {
    constructor() {}

    method Name() returns (name: string) {
      name := "cp";
    }

    method Schema() returns (schema: CliTypes.CliSchema) {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.CpCmdRaw) {
      raw := S.Decode(parsed);
    }

    // GNU rejects these while it reads the options.
    method EndsEarly(raw: S.CpCmdRaw) returns (ends: bool)
    {
      ends := raw.mode.ModeManyTargets? || raw.mode.ModeInvalidUpdate? || raw.mode.ModeInvalidPreserve? ||
              raw.mode.ModeInvalidNoPreserve? || raw.mode.ModeInvalidSparse? || raw.mode.ModeInvalidReflink?;
    }

    method RunCore(raw: S.CpCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.fsRegion, io.dirHandlesRegion, io.stdinRegion, io.statusObservationsRegion, io.stdoutRegion,
               io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
