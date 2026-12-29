include "../../../core/CliSupport.dfy"
include "../Spec/ReadlinkSpec.dfy"
include "ReadlinkCore.dfy"
include "../Proof/ReadlinkProof.dfy"

module Readlink {
  export
    provides BenchIO, BenchItem, CliTypes, S, Core, Spec, Proof, ReadlinkBenchmarkItem._ctor, ReadlinkBenchmarkItem.Name, ReadlinkBenchmarkItem.Schema, ReadlinkBenchmarkItem.Decode, ReadlinkBenchmarkItem.RunCore
    reveals ReadlinkBenchmarkItem

  import BenchIO
  import BenchItem
  import CliTypes
  import S = ReadlinkSchema
  import Core = ReadlinkCore
  import Spec = ReadlinkSpec
  import Proof = ReadlinkProof

  class ReadlinkBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.ReadlinkCmdRaw> {
    constructor() {}

    method Name() returns (name: string) {
      name := "readlink";
    }

    method Schema() returns (schema: CliTypes.CliSchema) {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.ReadlinkCmdRaw) {
      raw := S.Decode(parsed);
    }

    method RunCore(raw: S.ReadlinkCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.directoryStateRegion, io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
