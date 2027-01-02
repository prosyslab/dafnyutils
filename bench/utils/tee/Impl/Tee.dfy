include "../../../core/CliSupport.dfy"
include "../Spec/TeeSpec.dfy"
include "TeeCore.dfy"

module Tee {
  import BenchIO
  import BenchItem
  import CliTypes
  import S = TeeSchema
  import Core = TeeCore
  import Spec = TeeSpec

  class TeeBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.TeeCmdRaw> {
    constructor() {}

    method Name() returns (name: string)
    {
      name := "tee";
    }

    method Schema() returns (schema: CliTypes.CliSchema)
    {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.TeeCmdRaw)
    {
      raw := S.Decode(parsed);
    }

    method RunCore(raw: S.TeeCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.fsRegion, io.stdinRegion, io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      exit := Core.RunCore(raw, io);
    }
  }
}
