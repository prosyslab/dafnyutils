include "../../../core/CliSupport.dfy"
include "../Spec/PwdSpec.dfy"
include "PwdCore.dfy"

module Pwd {
  export
    provides BenchIO, BenchItem, CliTypes, S, Core, Spec, PwdBenchmarkItem._ctor, PwdBenchmarkItem.Name, PwdBenchmarkItem.Schema, PwdBenchmarkItem.Decode, PwdBenchmarkItem.RunCore
    reveals PwdBenchmarkItem

  import BenchIO
  import BenchItem
  import CliTypes
  import S = PwdSchema
  import Core = PwdCore
  import Spec = PwdSpec

  class PwdBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.PwdCmdRaw> {
    constructor() {}

    method Name() returns (name: string) {
      name := "pwd";
    }

    method Schema() returns (schema: CliTypes.CliSchema) {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.PwdCmdRaw) {
      raw := S.Decode(parsed);
    }

    method RunCore(raw: S.PwdCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.stdoutRegion, io.stderrRegion, io.directoryStateRegion, io.fsRegion, io.statusObservationsRegion
      ensures Spec.Spec(raw, io, exit)
    {
      exit := Core.RunCore(raw, io);
    }
  }
}
