include "../../../core/CliSupport.dfy"
include "../Spec/PathchkSpec.dfy"
include "PathchkCore.dfy"
include "../Proof/PathchkProof.dfy"

module Pathchk {
  export
    provides BenchIO, BenchItem, CliTypes, S, Core, Spec, Proof, PathchkBenchmarkItem._ctor, PathchkBenchmarkItem.Name, PathchkBenchmarkItem.Schema, PathchkBenchmarkItem.ParseConfig, PathchkBenchmarkItem.Decode, PathchkBenchmarkItem.RunCore
    reveals PathchkBenchmarkItem

  import BenchIO
  import BenchItem
  import CliTypes
  import S = PathchkSchema
  import Core = PathchkCore
  import Spec = PathchkSpec
  import Proof = PathchkProof

  class PathchkBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.PathchkCmdRaw> {
    constructor() {}

    method Name() returns (name: string) {
      name := "pathchk";
    }

    method Schema() returns (schema: CliTypes.CliSchema) {
      schema := S.Schema();
    }

    // The option string of GNU starts with '+'.
    method ParseConfig() returns (cfg: CliTypes.ParseConfig) {
      cfg := CliTypes.ParseConfig(CliTypes.POSIX_StopAtFirst);
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.PathchkCmdRaw) {
      raw := S.Decode(parsed);
    }

    method RunCore(raw: S.PathchkCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.statusObservationsRegion, io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
