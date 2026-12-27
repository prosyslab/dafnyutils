include "Algorithm3690Schema.dfy"
include "../../core/IO.dfy"
include "Algorithm3690Spec.dfy"

module Algorithm3690Core {
  import BenchIO
  import BenchWorld
  import Schema = Algorithm3690Schema
  import CliSpec = Algorithm3690Spec
  import AlgorithmIO

  twostate predicate CoreSummary(raw: Schema.Algorithm3690CmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdoutRegion, io.stderrRegion
  {
    if CliSpec.Valid(raw) then
      exists result: string ::
        AnswerSummary(raw.h, raw.m, raw.s, raw.t1, raw.t2, result) && AlgorithmIO.Answered(io, CliSpec.OutputText(result), exit)
    else
      AlgorithmIO.InvalidInput(io, CliSpec.InvalidInputText(), exit)
  }

  method RunCore(raw: Schema.Algorithm3690CmdRaw, io: BenchIO.IO) returns (exit: int)
    modifies io.stdoutRegion, io.stderrRegion
    ensures CoreSummary(raw, io, exit)
  {
    if !CliSpec.Valid(raw) {
      var written := io.WriteStderr(CliSpec.InvalidInputText());
      exit := if written.Err? then 1 else 2;
      return;
    }
    var result := Solve(raw.h, raw.m, raw.s, raw.t1, raw.t2);
    var text := CliSpec.OutputText(result);
    var written := io.WriteStdout(text);
    exit := if written.Err? then 1 else 0;
  }

  function ClockTick(x: int): int
  {
    if x == 12 then 0 else x * 3600
  }

  predicate BetweenTicks(p: int, start: int, end: int)
  {
    if end > start then
      start < p < end
    else
      (start < p < 43200) || (0 <= p < end)
  }

  predicate ClearTicks(start: int, end: int, hourTick: int, minuteTick: int, secondTick: int)
  {
    !BetweenTicks(hourTick, start, end) &&
    !BetweenTicks(minuteTick, start, end) &&
    !BetweenTicks(secondTick, start, end)
  }

  ghost predicate AnswerSummary(h: int, m: int, s: int, t1: int, t2: int, result: string)
  {
    CliSpec.Answer(h, m, s, t1, t2, result)
  }

  lemma BetweenTicksScaled(p: real, start: real, end: real, pt: int, startTick: int, endTick: int)
    requires p * 3600.0 == pt as real
    requires start * 3600.0 == startTick as real
    requires end * 3600.0 == endTick as real
    ensures CliSpec.IsStrictlyBetweenOnCircle(p, start, end) == BetweenTicks(pt, startTick, endTick)
  {
  }

  method Solve(h: int, m: int, s: int, t1: int, t2: int) returns (result: string)
    requires CliSpec.ValidInput(h, m, s, t1, t2)
    ensures AnswerSummary(h, m, s, t1, t2, result)
  {
    var hourTick := ClockTick(h) + m * 60 + s;
    var minuteTick := (m * 60 + s) * 12;
    var secondTick := s * 720;
    var start1 := ClockTick(t1);
    var start2 := ClockTick(t2);

    if ClearTicks(start1, start2, hourTick, minuteTick, secondTick) ||
       ClearTicks(start2, start1, hourTick, minuteTick, secondTick) {
      result := CliSpec.PositiveResult();
    } else {
      result := CliSpec.NegativeResult();
    }

    ghost var hourPos := CliSpec.HourHand(h, m, s);
    ghost var minutePos := CliSpec.MinuteHand(m, s);
    ghost var secondPos := CliSpec.SecondHand(s);
    ghost var t1Pos := CliSpec.DialPosition(t1);
    ghost var t2Pos := CliSpec.DialPosition(t2);
    assert hourPos * 3600.0 == hourTick as real;
    assert minutePos * 3600.0 == minuteTick as real;
    assert secondPos * 3600.0 == secondTick as real;
    assert t1Pos * 3600.0 == start1 as real;
    assert t2Pos * 3600.0 == start2 as real;
    BetweenTicksScaled(hourPos, t1Pos, t2Pos, hourTick, start1, start2);
    BetweenTicksScaled(minutePos, t1Pos, t2Pos, minuteTick, start1, start2);
    BetweenTicksScaled(secondPos, t1Pos, t2Pos, secondTick, start1, start2);
    BetweenTicksScaled(hourPos, t2Pos, t1Pos, hourTick, start2, start1);
    BetweenTicksScaled(minutePos, t2Pos, t1Pos, minuteTick, start2, start1);
    BetweenTicksScaled(secondPos, t2Pos, t1Pos, secondTick, start2, start1);
    assert CliSpec.ArcIsClear(t1Pos, t2Pos, {hourPos, minutePos, secondPos}) ==
           ClearTicks(start1, start2, hourTick, minuteTick, secondTick);
    assert CliSpec.ArcIsClear(t2Pos, t1Pos, {hourPos, minutePos, secondPos}) ==
           ClearTicks(start2, start1, hourTick, minuteTick, secondTick);
  }
}
