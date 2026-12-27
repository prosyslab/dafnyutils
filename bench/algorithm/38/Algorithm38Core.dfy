include "Algorithm38Schema.dfy"
include "../../core/IO.dfy"
include "Algorithm38Spec.dfy"

module Algorithm38Core {
  import BenchIO
  import BenchWorld
  import Schema = Algorithm38Schema
  import CliSpec = Algorithm38Spec
  import AlgorithmIO

  twostate predicate CoreSummary(raw: Schema.Algorithm38CmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdoutRegion, io.stderrRegion
  {
    if CliSpec.Valid(raw) then
      exists result: string ::
        AnswerSummary(raw.n, raw.L, raw.kefa, raw.sasha, result) && AlgorithmIO.Answered(io, CliSpec.OutputText(result), exit)
    else
      AlgorithmIO.InvalidInput(io, CliSpec.InvalidInputText(), exit)
  }

  method RunCore(raw: Schema.Algorithm38CmdRaw, io: BenchIO.IO) returns (exit: int)
    modifies io.stdoutRegion, io.stderrRegion
    ensures CoreSummary(raw, io, exit)
  {
    if !CliSpec.Valid(raw) {
      var written := io.WriteStderr(CliSpec.InvalidInputText());
      exit := if written.Err? then 1 else 2;
      return;
    }
    var result := Solve(raw.n, raw.L, raw.kefa, raw.sasha);
    var text := CliSpec.OutputText(result);
    var written := io.WriteStdout(text);
    exit := if written.Err? then 1 else 0;
  }

  predicate AnswerSummary(n: int, L: int, kefa: seq<int>, sasha: seq<int>, result: string)
  {
    CliSpec.ValidInput(n, L, kefa, sasha) &&
    (
      (CliSpec.HasRotation(n, L, kefa, sasha) && result == CliSpec.PositiveResult()) ||
      (!CliSpec.HasRotation(n, L, kefa, sasha) && result == CliSpec.NegativeResult())
    )
  }

  method Solve(n: int, L: int, kefa: seq<int>, sasha: seq<int>) returns (result: string)
    requires CliSpec.ValidInput(n, L, kefa, sasha)
    ensures AnswerSummary(n, L, kefa, sasha, result)
  {
    if CliSpec.HasRotation(n, L, kefa, sasha) {
      result := CliSpec.PositiveResult();
    } else {
      result := CliSpec.NegativeResult();
    }
  }
}
