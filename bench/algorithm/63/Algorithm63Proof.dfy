include "Algorithm63Spec.dfy"
include "Algorithm63Core.dfy"

module Algorithm63Proof {
  import BenchIO
  import AlgorithmIO
  import Schema = Algorithm63Schema
  import CliSpec = Algorithm63Spec
  import CliCore = Algorithm63Core

  twostate lemma CoreSummaryImpliesSpec(raw: Schema.Algorithm63CmdRaw, io: BenchIO.IO, exit: int)
    requires CliCore.CoreSummary(raw, io, exit)
    ensures CliSpec.Spec(raw, io, exit)
  {
  }
}
