include "Algorithm59Schema.dfy"
include "../../core/AlgorithmIO.dfy"
include "../../core/Utf8.dfy"

module Algorithm59Spec
{
  import BenchIO
  import BenchWorld
  import Utf8 = Utf8Semantics
  import AlgorithmIO
  import Schema = Algorithm59Schema

  predicate Valid(raw: Schema.Algorithm59CmdRaw)
  {
    raw.parsed && ValidInput(raw.n, raw.a, raw.s)
  }

  function InvalidInputText(): BenchWorld.Bytes { "algorithm59: invalid input\n" }

  function OutputText(output: string): BenchWorld.Bytes
  {
    Utf8.Encode(output + "\n")
  }

  twostate predicate Spec(raw: Schema.Algorithm59CmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdoutRegion, io.stderrRegion
  {
    if Valid(raw) then
      exists output: string ::
        Answer(raw.a, raw.s, output) && AlgorithmIO.Answered(io, OutputText(output), exit)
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

  // The integers 1 to n in ascending order.
  function Ascending(n: nat): seq<int>
  {
    seq(n, i => i + 1)
  }

  // Each integer from 1 to n appears exactly once in `a`, and `s` has n - 1 characters, each 0 or 1.
  predicate ValidInput(n: int, a: seq<int>, s: string)
  {
    2 <= n <= 200000 &&
    |a| == n &&
    multiset(a) == multiset(Ascending(n)) &&
    |s| == n - 1 &&
    forall i :: 0 <= i < |s| ==> s[i] == '0' || s[i] == '1'
  }

  ghost predicate Answer(a: seq<int>, s: string, output: string)
  {
    output == if Sortable(a, s) then PositiveResult() else NegativeResult()
  }

  // Some sequence of allowed swaps leads from `a` to the sorted array.
  ghost predicate Sortable(a: seq<int>, s: string)
  {
    exists arrays: seq<seq<int>> ::
      |arrays| > 0 && arrays[0] == a && arrays[|arrays| - 1] == Ascending(|a|) &&
      forall k :: 0 <= k < |arrays| - 1 ==> SwapStep(s, arrays[k], arrays[k + 1])
  }

  // `after` is `before` with two neighbors exchanged, at a position that `s` marks with 1.
  ghost predicate SwapStep(s: string, before: seq<int>, after: seq<int>)
  {
    exists i :: 0 <= i < |before| - 1 && i < |s| && s[i] == '1' && after == Swapped(before, i)
  }

  function Swapped(a: seq<int>, i: int): seq<int>
    requires 0 <= i < |a| - 1
  {
    a[i := a[i + 1]][i + 1 := a[i]]
  }
}
