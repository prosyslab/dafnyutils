include "../../../core/CliSupport.dfy"
include "../Spec/DdSpec.dfy"
include "DdCore.dfy"

module Dd {
  import BenchIO
  import BenchItem
  import CliTypes
  import S = DdSchema
  import Core = DdCore
  import Spec = DdSpec

  class DdBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.DdCmdRaw> {
    constructor() {}

    method Name() returns (name: string)
    {
      name := "dd";
    }

    method Schema() returns (schema: CliTypes.CliSchema)
    {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.DdCmdRaw)
    {
      raw := S.Decode(parsed);
    }

    method RunCore(raw: S.DdCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.stdinRegion, io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      exit := Core.RunCore(raw, io);
    }
  }
}
