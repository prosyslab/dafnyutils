include "../../../core/CliSupport.dfy"
include "../Spec/RealpathSpec.dfy"
include "RealpathCore.dfy"
include "../Proof/RealpathProof.dfy"

module Realpath {
  export
    provides BenchIO, BenchItem, CliTypes, S, Core, Spec, Proof, RealpathBenchmarkItem._ctor, RealpathBenchmarkItem.Name, RealpathBenchmarkItem.Schema, RealpathBenchmarkItem.Decode, RealpathBenchmarkItem.RunCore
    reveals RealpathBenchmarkItem

  import BenchIO
  import BenchItem
  import CliTypes
  import S = RealpathSchema
  import Core = RealpathCore
  import Spec = RealpathSpec
  import Proof = RealpathProof

  class RealpathBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.RealpathCmdRaw> {
    constructor() {}

    method Name() returns (name: string) {
      name := "realpath";
    }

    method Schema() returns (schema: CliTypes.CliSchema) {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.RealpathCmdRaw) {
      raw := S.Decode(parsed);
    }

    method RunCore(raw: S.RealpathCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.directoryStateRegion, io.statusObservationsRegion, io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
