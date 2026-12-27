include "Algorithm20Spec.dfy"
include "Algorithm20Core.dfy"

module Algorithm20Proof {
  import BenchIO
  import AlgorithmIO
  import Schema = Algorithm20Schema
  import CliSpec = Algorithm20Spec
  import CliCore = Algorithm20Core

  twostate lemma CoreSummaryImpliesSpec(raw: Schema.Algorithm20CmdRaw, io: BenchIO.IO, exit: int)
    requires CliCore.CoreSummary(raw, io, exit)
    ensures CliSpec.Spec(raw, io, exit)
  {
    if CliSpec.Valid(raw) {
      var result :| CliCore.AnswerSummary(raw.time, result) &&
                    AlgorithmIO.Answered(io, CliSpec.OutputText(result), exit);
      AnswerSummaryImpliesAnswer(raw.time, result);
    }
  }

  lemma AnswerSummaryImpliesAnswer(time: string, result: int)
    ensures CliCore.AnswerSummary(time, result) ==> CliSpec.Answer(time, result)
  {
  }
}
