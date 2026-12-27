include "Algorithm63Schema.dfy"
include "../../core/AlgorithmIO.dfy"
include "../../core/Decimal.dfy"
include "../../core/Utf8.dfy"

module Algorithm63Spec
{
  import BenchIO
  import BenchWorld
  import Utf8 = Utf8Semantics
  import AlgorithmIO
  import Decimal
  import Schema = Algorithm63Schema

  // 1 <= n <= 100000, 1 <= k <= 10^9 and n card numbers from 1 to 10^9.
  predicate Valid(raw: Schema.Algorithm63CmdRaw)
  {
    raw.parsed &&
    1 <= raw.n <= 100_000 &&
    1 <= raw.k <= 1_000_000_000 &&
    |raw.a| == raw.n &&
    forall i :: 0 <= i < |raw.a| ==> 1 <= raw.a[i] <= 1_000_000_000
  }

  function InvalidInputText(): BenchWorld.Bytes { "algorithm63: invalid input\n" }

  function OutputText(result: int): BenchWorld.Bytes
  {
    Utf8.Encode(Decimal.IntText(result) + "\n")
  }

  twostate predicate Spec(raw: Schema.Algorithm63CmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdoutRegion, io.stderrRegion
  {
    if Valid(raw) then
      exists result: int ::
        Answer(raw.n, raw.k, raw.a, result) && AlgorithmIO.Answered(io, OutputText(result), exit)
    else
      AlgorithmIO.InvalidInput(io, InvalidInputText(), exit)
  }

  function {:fuel 100} Product(s: seq<int>): int
  {
    if |s| == 0 then 1 else s[0] * Product(s[1..])
  }

  ghost function ValidSubdecks(a: seq<int>, k: int): set<(int, int)>
  {
    set x: int, y: int |
      0 <= x < |a| && 0 <= y < |a| && x + y < |a| &&
      IsValidSubdeck(a, x, y, k)
      :: (x, y)
  }

  ghost predicate Answer(n: int, k: int, a: seq<int>, result: int) {
    0 <= n &&
    |a| == n &&
    result == |ValidSubdecks(a, k)|
  }

  predicate IsValidSubdeck(a: seq<int>, x: int, y: int, k: int)
  {
    // The subdeck must be non-empty: x + y < |a|
    0 <= x && 0 <= y && x + y < |a| &&
    // The product of the subdeck elements is divisible by k
    SubdeckProductDivisible(a, x, y, k)
  }

  predicate SubdeckProductDivisible(a: seq<int>, x: int, y: int, k: int)
  {
    0 <= x && 0 <= y && x + y < |a| &&
    // Define the subdeck by slicing the sequence
    var subdeck := a[x .. |a| - y];

    // Divisibility condition: k divides the product of subdeck's elements
    k != 0 && Product(subdeck) % k == 0
  }
}
