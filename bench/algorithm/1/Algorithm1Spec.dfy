include "Algorithm1Schema.dfy"
include "../../core/AlgorithmIO.dfy"
include "../../core/Decimal.dfy"
include "../../core/Utf8.dfy"

module Algorithm1Spec
{
  import BenchIO
  import BenchWorld
  import Utf8 = Utf8Semantics
  import AlgorithmIO
  import Decimal
  import Schema = Algorithm1Schema

  predicate Valid(raw: Schema.Algorithm1CmdRaw)
  {
    raw.parsed && 1 <= raw.x <= 1_000_000_000_000_000_000
  }

  function InvalidInputText(): BenchWorld.Bytes { "algorithm1: invalid input\n" }

  function OutputText(result: int): BenchWorld.Bytes
  {
    Utf8.Encode(Decimal.IntText(result) + "\n")
  }

  twostate predicate Spec(raw: Schema.Algorithm1CmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdoutRegion, io.stderrRegion
  {
    if Valid(raw) then
      exists result: int ::
        Answer(raw.x, result) && AlgorithmIO.Answered(io, OutputText(result), exit)
    else
      AlgorithmIO.InvalidInput(io, InvalidInputText(), exit)
  }

  predicate Answer(x: int, result: int)
  {
    1 <= result <= x
    &&
    (forall t :: 1 <= t <= x ==> SumOfDigits(result) >= SumOfDigits(t))
    &&
    (forall t :: 1 <= t <= x && SumOfDigits(t) == SumOfDigits(result) ==> t <= result)
  }

  /**
    * Returns the sum of decimal digits of the positive integer n.
    * For example, SumOfDigits(521) == 5 + 2 + 1 == 8.
    * It holds that SumOfDigits(n) >= 0 for all n >= 0.
    * Precondition: n >= 0.
    * Note: Leading zeros do not affect the sum.
    * @param n the integer whose decimal digits are summed
    * @return the sum of digits of n
    */
  function SumOfDigits(n: int): int
    decreases n
  {
    if n <= 0 then 0 else (n % 10) + SumOfDigits(n / 10)
  }
}
