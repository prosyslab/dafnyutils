include "Algorithm4Spec.dfy"
include "Algorithm4Schema.dfy"
include "../../core/IO.dfy"
module Algorithm4Core {
  import BenchIO
  import BenchWorld
  import Schema = Algorithm4Schema
  import CliSpec = Algorithm4Spec
  import AlgorithmIO

  twostate predicate CoreSummary(raw: Schema.Algorithm4CmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdoutRegion, io.stderrRegion
  {
    if CliSpec.Valid(raw) then
      exists y: int ::
        AnswerSummary(raw.x, raw.hh, raw.mm, y) && AlgorithmIO.Answered(io, CliSpec.OutputText(y), exit)
    else
      AlgorithmIO.InvalidInput(io, CliSpec.InvalidInputText(), exit)
  }

  method RunCore(raw: Schema.Algorithm4CmdRaw, io: BenchIO.IO) returns (exit: int)
    requires CliSpec.Valid(raw) ==> HasAnswer(raw.x, raw.hh, raw.mm)
    modifies io.stdoutRegion, io.stderrRegion
    ensures CoreSummary(raw, io, exit)
  {
    if !CliSpec.Valid(raw) {
      var written := io.WriteStderr(CliSpec.InvalidInputText());
      exit := if written.Err? then 1 else 2;
      return;
    }
    var y := Solve(raw.x, raw.hh, raw.mm);
    var text := CliSpec.OutputText(y);
    var written := io.WriteStdout(text);
    exit := if written.Err? then 1 else 0;
  }

  ghost predicate HasAnswer(x: int, hh: int, mm: int)
  {
    exists y: nat :: CliSpec.LuckyAfter(x, hh, mm, y)
  }

  method Solve(x: int, hh: int, mm: int) returns (y: int)
    requires HasAnswer(x, hh, mm)
    ensures AnswerSummary(x, hh, mm, y)
  {
    ghost var answer: nat :| CliSpec.LuckyAfter(x, hh, mm, answer);
    y := 0;
    while !CliSpec.LuckyAfter(x, hh, mm, y)
      invariant 0 <= y <= answer
      invariant forall z :: 0 <= z < y ==> !CliSpec.LuckyAfter(x, hh, mm, z)
      decreases answer - y
    {
      y := y + 1;
    }
  }

  ghost predicate AnswerSummary(x: int, hh: int, mm: int, y: int)
  {
    0 <= y &&
    CliSpec.LuckyAfter(x, hh, mm, y) &&
    forall z :: 0 <= z < y ==> !CliSpec.LuckyAfter(x, hh, mm, z)
  }
}
