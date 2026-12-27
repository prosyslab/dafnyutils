include "Algorithm3690Spec.dfy"
include "Algorithm3690Core.dfy"

module Algorithm3690Proof {
  import BenchIO
  import AlgorithmIO
  import Schema = Algorithm3690Schema
  import CliSpec = Algorithm3690Spec
  import CliCore = Algorithm3690Core

  twostate lemma CoreSummaryImpliesSpec(raw: Schema.Algorithm3690CmdRaw, io: BenchIO.IO, exit: int)
    requires CliCore.CoreSummary(raw, io, exit)
    ensures CliSpec.Spec(raw, io, exit)
  {
    if CliSpec.Valid(raw) {
      var result :| CliCore.AnswerSummary(raw.h, raw.m, raw.s, raw.t1, raw.t2, result) &&
                    AlgorithmIO.Answered(io, CliSpec.OutputText(result), exit);
      AnswerSummaryImpliesAnswer(raw.h, raw.m, raw.s, raw.t1, raw.t2, result);
    }
  }

  lemma AnswerSummaryImpliesAnswer(h: int, m: int, s: int, t1: int, t2: int, result: string)
    ensures CliCore.AnswerSummary(h, m, s, t1, t2, result) ==> CliSpec.Answer(h, m, s, t1, t2, result)
  {
  }
}
