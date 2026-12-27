include "Algorithm1Spec.dfy"
include "Algorithm1Core.dfy"

module Algorithm1Proof {
  import BenchIO
  import AlgorithmIO
  import Schema = Algorithm1Schema
  import CliSpec = Algorithm1Spec
  import CliCore = Algorithm1Core

  twostate lemma CoreSummaryImpliesSpec(raw: Schema.Algorithm1CmdRaw, io: BenchIO.IO, exit: int)
    requires CliCore.CoreSummary(raw, io, exit)
    ensures CliSpec.Spec(raw, io, exit)
  {
    if CliSpec.Valid(raw) {
      var result :| CliCore.AnswerSummary(raw.x, result) &&
                    AlgorithmIO.Answered(io, CliSpec.OutputText(result), exit);
      AnswerSummaryImpliesAnswer(raw.x, result);
    }
  }

  lemma AnswerSummaryImpliesAnswer(x: int, result: int)
    ensures CliCore.AnswerSummary(x, result) ==> CliSpec.Answer(x, result)
  {
    if CliCore.AnswerSummary(x, result) {
      CliCore.BestIsOptimal(x);
    }
  }
}
