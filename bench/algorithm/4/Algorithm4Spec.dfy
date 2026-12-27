include "Algorithm4Schema.dfy"
include "../../core/AlgorithmIO.dfy"
include "../../core/Decimal.dfy"
include "../../core/Utf8.dfy"

module Algorithm4Spec
{
  import BenchIO
  import BenchWorld
  import Utf8 = Utf8Semantics
  import AlgorithmIO
  import Decimal
  import Schema = Algorithm4Schema

  predicate Valid(raw: Schema.Algorithm4CmdRaw)
  {
    raw.parsed && 1 <= raw.x <= 60 && 0 <= raw.hh <= 23 && 0 <= raw.mm <= 59
  }

  function InvalidInputText(): BenchWorld.Bytes { "algorithm4: invalid input\n" }

  function OutputText(y: int): BenchWorld.Bytes
  {
    Utf8.Encode(Decimal.IntText(y) + "\n")
  }

  twostate predicate Spec(raw: Schema.Algorithm4CmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdoutRegion, io.stderrRegion
  {
    if Valid(raw) then
      exists y: int ::
        Answer(raw.x, raw.hh, raw.mm, y) && AlgorithmIO.Answered(io, OutputText(y), exit)
    else
      AlgorithmIO.InvalidInput(io, InvalidInputText(), exit)
  }

  // `y` is the smallest number of snoozes of `x` minutes before hh:mm at which the alarm time is lucky.
  predicate Answer(x: int, hh: int, mm: int, y: int)
  {
    0 <= y &&
    LuckyAfter(x, hh, mm, y) &&
    forall z :: 0 <= z < y ==> !LuckyAfter(x, hh, mm, z)
  }

  // The time `x * y` minutes before hh:mm, on a clock that repeats after 1440 minutes, is lucky.
  predicate LuckyAfter(x: int, hh: int, mm: int, y: int)
  {
    var total := hh * 60 + mm;
    IsLuckyTime(((total - x * y) % 1440 + 1440) % 1440 / 60, ((total - x * y) % 1440 + 1440) % 1440 % 60)
  }

  predicate IsLuckyTime(h: int, m: int)
  {
    ContainsDigit7(h) || ContainsDigit7(m)
  }

  predicate ContainsDigit7(x: int)
  {
    x >= 0 &&
    (
      (x % 10 == 7) ||
      (x >= 10 && ContainsDigit7(x / 10))
    )
  }
}
