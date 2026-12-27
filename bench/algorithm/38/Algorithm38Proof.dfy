include "Algorithm38Spec.dfy"
include "Algorithm38Core.dfy"

module Algorithm38Proof {
  import BenchIO
  import AlgorithmIO
  import Schema = Algorithm38Schema
  import CliSpec = Algorithm38Spec
  import CliCore = Algorithm38Core

  twostate lemma CoreSummaryImpliesSpec(raw: Schema.Algorithm38CmdRaw, io: BenchIO.IO, exit: int)
    requires CliCore.CoreSummary(raw, io, exit)
    ensures CliSpec.Spec(raw, io, exit)
  {
    if CliSpec.Valid(raw) {
      var result :| CliCore.AnswerSummary(raw.n, raw.L, raw.kefa, raw.sasha, result) &&
                    AlgorithmIO.Answered(io, CliSpec.OutputText(result), exit);
      AnswerSummaryImpliesAnswer(raw.n, raw.L, raw.kefa, raw.sasha, result);
    }
  }

  lemma AnswerSummaryImpliesAnswer(n: int, L: int, kefa: seq<int>, sasha: seq<int>, result: string)
    ensures CliCore.AnswerSummary(n, L, kefa, sasha, result) ==> CliSpec.Answer(n, L, kefa, sasha, result)
  {
  }
}
