include "Algorithm3690Schema.dfy"
include "../../core/AlgorithmIO.dfy"
include "../../core/Utf8.dfy"

module Algorithm3690Spec
{
  import BenchIO
  import BenchWorld
  import Utf8 = Utf8Semantics
  import AlgorithmIO
  import Schema = Algorithm3690Schema

  predicate Valid(raw: Schema.Algorithm3690CmdRaw)
  {
    raw.parsed && ValidInput(raw.h, raw.m, raw.s, raw.t1, raw.t2)
  }

  function InvalidInputText(): BenchWorld.Bytes { "algorithm3690: invalid input\n" }

  function OutputText(result: string): BenchWorld.Bytes
  {
    Utf8.Encode(result + "\n")
  }

  twostate predicate Spec(raw: Schema.Algorithm3690CmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdoutRegion, io.stderrRegion
  {
    if Valid(raw) then
      exists result: string ::
        Answer(raw.h, raw.m, raw.s, raw.t1, raw.t2, result) && AlgorithmIO.Answered(io, OutputText(result), exit)
    else
      AlgorithmIO.InvalidInput(io, InvalidInputText(), exit)
  }

  function PositiveResult(): string
  {
    "YES"
  }

  function NegativeResult(): string
  {
    "NO"
  }

  // The ranges of the statement, two different numbers, and no hand on either number.
  predicate ValidInput(h: int, m: int, s: int, t1: int, t2: int)
  {
    1 <= h <= 12 &&
    0 <= m < 60 &&
    0 <= s < 60 &&
    1 <= t1 <= 12 &&
    1 <= t2 <= 12 &&
    t1 != t2 &&
    NoHandAt(h, m, s, DialPosition(t1)) &&
    NoHandAt(h, m, s, DialPosition(t2))
  }

  // Positions on the dial are measured in hours, clockwise from 12.
  function DialPosition(t: int): real
  {
    if t == 12 then 0.0 else t as real
  }

  function HourHand(h: int, m: int, s: int): real
  {
    DialPosition(h) + (m as real) / 60.0 + (s as real) / 3600.0
  }

  function MinuteHand(m: int, s: int): real
  {
    (m as real) / 5.0 + (s as real) / (5.0 * 60.0)
  }

  function SecondHand(s: int): real
  {
    (s as real) / 5.0
  }

  // Compares reals one by one: a compiled `set<real>` can miss an equal value written with another denominator.
  predicate NoHandAt(h: int, m: int, s: int, position: real)
  {
    position != HourHand(h, m, s) && position != MinuteHand(m, s) && position != SecondHand(s)
  }

  predicate Answer(h: int, m: int, s: int, t1: int, t2: int, result: string)
  {
    var t1p := DialPosition(t1);
    var t2p := DialPosition(t2);
    var handPositions := {HourHand(h, m, s), MinuteHand(m, s), SecondHand(s)};

    var existsPath :=
      ArcIsClear(t1p, t2p, handPositions) || ArcIsClear(t2p, t1p, handPositions);

    (existsPath ==> result == PositiveResult()) &&
    (!existsPath ==> result == NegativeResult())
  }

  // No hand is between `start` and `end` going clockwise.
  predicate ArcIsClear(start: real, end: real, blockedPositions: set<real>)
  {
    forall p :: p in blockedPositions ==> !IsStrictlyBetweenOnCircle(p, start, end)
  }

  /**
    * Returns true iff the position p lies strictly between start and end moving clockwise
    * on the clock circle modulo 12.
    * That is, starting from start and moving clockwise around the circle [0,12),
    * p is strictly greater than start and strictly less than end within this traversal.
    * Handles wrap-around where end < start.
    *
    * @param p - the position on the clock circle
    * @param start - start position on clock circle (exclusive)
    * @param end - end position on clock circle (exclusive)
    */
  predicate IsStrictlyBetweenOnCircle(p: real, start: real, end: real)
  {
    if end > start then
      start < p && p < end
    else
      (start < p && p < 12.0) || (0.0 <= p && p < end)
  }
}
