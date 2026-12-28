include "../../../core/CliSupport.dfy"
include "../Spec/MkfifoSpec.dfy"
include "MkfifoCore.dfy"
include "../Proof/MkfifoProof.dfy"

module Mkfifo {
  export
    provides BenchIO, BenchItem, CliTypes, S, Core, Spec, Proof, MkfifoBenchmarkItem._ctor, MkfifoBenchmarkItem.Name, MkfifoBenchmarkItem.Schema, MkfifoBenchmarkItem.Decode, MkfifoBenchmarkItem.RunCore
    reveals MkfifoBenchmarkItem

  import BenchIO
  import BenchItem
  import CliTypes
  import S = MkfifoSchema
  import Core = MkfifoCore
  import Spec = MkfifoSpec
  import Proof = MkfifoProof

  class MkfifoBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.MkfifoCmdRaw> {
    constructor() {}

    method Name() returns (name: string) {
      name := "mkfifo";
    }

    method Schema() returns (schema: CliTypes.CliSchema) {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.MkfifoCmdRaw) {
      raw := S.Decode(parsed);
    }

    method RunCore(raw: S.MkfifoCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.fsRegion, io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
