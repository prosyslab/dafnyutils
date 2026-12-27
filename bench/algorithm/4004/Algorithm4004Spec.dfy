include "Algorithm4004Schema.dfy"
include "../../core/AlgorithmIO.dfy"
include "../../core/Decimal.dfy"
include "../../core/Utf8.dfy"

module Algorithm4004Spec
{
  import BenchIO
  import BenchWorld
  import Utf8 = Utf8Semantics
  import AlgorithmIO
  import Decimal
  import Schema = Algorithm4004Schema

  // 1 <= n <= 100 and n integers from 1 to 100.
  predicate Valid(raw: Schema.Algorithm4004CmdRaw)
  {
    raw.parsed &&
    1 <= raw.n <= 100 &&
    |raw.a| == raw.n &&
    forall i :: 0 <= i < |raw.a| ==> 1 <= raw.a[i] <= 100
  }

  function InvalidInputText(): BenchWorld.Bytes { "algorithm4004: invalid input\n" }

  function OutputText(out: int): BenchWorld.Bytes
  {
    Utf8.Encode(Decimal.IntText(out) + "\n")
  }

  twostate predicate Spec(raw: Schema.Algorithm4004CmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdoutRegion, io.stderrRegion
  {
    if Valid(raw) then
      exists out: int ::
        Answer(raw.a, out) && AlgorithmIO.Answered(io, OutputText(out), exit)
    else
      AlgorithmIO.InvalidInput(io, InvalidInputText(), exit)
  }

  ghost predicate Answer(a: seq<int>, out: int)
  {
    if out == -1 then
      forall D: int :: D >= 0 ==> !IsFeasible(a, D)
    else
      out >= 0 &&
      IsFeasible(a, out) &&
      forall D: int :: 0 <= D < out ==> !IsFeasible(a, D)
  }

  /**
    * Determines whether for the given sequence a and non-negative integer D,
    * there exists a common target integer T and an assignment of operations (add D, subtract D, or do nothing)
    * applied to each element a[i], resulting in all elements equal to T.
    * Formally, there exists T such that for all i in [0..|a|),
    * a[i] + op_i = T where op_i ∈ { -D, 0, D }.
    * Returns false if no such assignment exists.
    *
    * @param a sequence of integers
    * @param D non-negative integer to add or subtract
    */
  ghost predicate IsFeasible(a: seq<int>, D: int)
  {
    exists T {:trigger AllCanAdjustTo(a, D, T)} :: AllCanAdjustTo(a, D, T)
  }

  ghost predicate AllCanAdjustTo(a: seq<int>, D: int, T: int)
  {
    forall i :: 0 <= i < |a| ==> CanAdjustTo(a[i], D, T)
  }

  /**
    * Returns true iff the element 'a_i' can be adjusted by adding -D, 0, or D to obtain 'T'.
    * Formally, there exists an op in {-D, 0, D} such that a_i + op = T.
    * @param a_i an integer element from the sequence
    * @param D a non-negative integer adjustment magnitude
    * @param T the target integer value to check adjustment feasibility
    */
  predicate CanAdjustTo(a_i: int, D: int, T: int)
  {
    T == a_i - D || T == a_i || T == a_i + D
  }
}
