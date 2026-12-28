include "Algorithm63Spec.dfy"
include "Algorithm63Schema.dfy"
include "../../core/IO.dfy"
module Algorithm63Core {
  import BenchIO
  import BenchWorld
  import Schema = Algorithm63Schema
  import CliSpec = Algorithm63Spec
  import AlgorithmIO

  twostate predicate CoreSummary(raw: Schema.Algorithm63CmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdoutRegion, io.stderrRegion
  {
    if CliSpec.Valid(raw) then
      exists result: int ::
        CliSpec.Answer(raw.n, raw.k, raw.a, result) && AlgorithmIO.Answered(io, CliSpec.OutputText(result), exit)
    else
      AlgorithmIO.InvalidInput(io, CliSpec.InvalidInputText(), exit)
  }

  method RunCore(raw: Schema.Algorithm63CmdRaw, io: BenchIO.IO) returns (exit: int)
    modifies io.stdoutRegion, io.stderrRegion
    ensures CoreSummary(raw, io, exit)
  {
    if !CliSpec.Valid(raw) {
      var written := io.WriteStderr(CliSpec.InvalidInputText());
      exit := if written.Err? then 1 else 2;
      return;
    }
    var result := Solve(raw.n, raw.k, raw.a);
    var text := CliSpec.OutputText(result);
    var written := io.WriteStdout(text);
    exit := if written.Err? then 1 else 0;
  }

  // Only the remainder of a factor matters for the remainder of a product.
  lemma MulRemainder(x: int, y: int, k: int)
    requires k > 0
    ensures (x * (y % k)) % k == (x * y) % k
  {
    var low, q := x * (y % k), x * (y / k);
    assert x * y == low + q * k by {
      assert y == y % k + (y / k) * k;
    }
    var d := low / k + q - (x * y) / k;
    assert (x * y) % k - low % k == d * k;
    assert d > 0 ==> d * k >= k;
    assert d < 0 ==> d * k <= -k;
  }

  // One step of Product. The proofs below hide the recursive definition, which unfolds far.
  lemma ProductFirst(s: seq<int>)
    requires s != []
    ensures CliSpec.Product(s) == s[0] * CliSpec.Product(s[1..])
  {
  }

  lemma ProductNone(s: seq<int>)
    requires s == []
    ensures CliSpec.Product(s) == 1
  {
  }

  lemma ProductAppend(s: seq<int>, t: seq<int>)
    ensures CliSpec.Product(s + t) == CliSpec.Product(s) * CliSpec.Product(t)
    decreases |s|
  {
    hide CliSpec.Product;
    if s == [] {
      assert s + t == t;
      ProductNone(s);
    } else {
      assert (s + t)[1..] == s[1..] + t;
      ProductFirst(s);
      ProductFirst(s + t);
      ProductAppend(s[1..], t);
      Associative(s[0], CliSpec.Product(s[1..]), CliSpec.Product(t));
    }
  }

  lemma Associative(x: int, y: int, z: int)
    ensures x * (y * z) == (x * y) * z
  {
  }

  // The remainder of a range that is one element longer at its end.
  lemma ExtendEnd(a: seq<int>, k: int, i: int, j: int)
    requires k > 0 && 0 <= i <= j < |a|
    ensures (CliSpec.Product(a[i..j]) % k * a[j]) % k == CliSpec.Product(a[i..j + 1]) % k
  {
    hide CliSpec.Product;
    assert a[i..j + 1] == a[i..j] + [a[j]];
    ProductAppend(a[i..j], [a[j]]);
    ProductFirst([a[j]]);
    ProductNone([a[j]][1..]);
    MulRemainder(a[j], CliSpec.Product(a[i..j]), k);
  }

  // The remainder of a range that is one element longer at its start.
  lemma ExtendStart(a: seq<int>, k: int, i: int, j: int)
    requires k > 0 && 0 <= i < j <= |a|
    ensures (a[i] * (CliSpec.Product(a[i + 1..j]) % k)) % k == CliSpec.Product(a[i..j]) % k
  {
    hide CliSpec.Product;
    assert a[i..j][1..] == a[i + 1..j];
    ProductFirst(a[i..j]);
    MulRemainder(a[i], CliSpec.Product(a[i + 1..j]), k);
  }

  // The remainder of two neighboring ranges from their remainders.
  lemma JoinRanges(a: seq<int>, k: int, i: int, m: int, j: int)
    requires k > 0 && 0 <= i <= m <= j <= |a|
    ensures (CliSpec.Product(a[i..m]) % k * (CliSpec.Product(a[m..j]) % k)) % k == CliSpec.Product(a[i..j]) % k
  {
    hide CliSpec.Product;
    var p, q := CliSpec.Product(a[i..m]), CliSpec.Product(a[m..j]);
    assert a[i..j] == a[i..m] + a[m..j];
    ProductAppend(a[i..m], a[m..j]);
    MulRemainder(p % k, q, k);
    MulRemainder(q, p, k);
  }

  // A range that holds a range with a product divisible by k has such a product too.
  lemma DivisibleWider(a: seq<int>, k: int, i: int, j: int, from: int, to: int)
    requires k > 0 && 0 <= from <= i <= j <= to <= |a|
    requires CliSpec.Product(a[i..j]) % k == 0
    ensures CliSpec.Product(a[from..to]) % k == 0
  {
    hide CliSpec.Product;
    var before, inner, after := CliSpec.Product(a[from..i]), CliSpec.Product(a[i..j]), CliSpec.Product(a[j..to]);
    assert a[from..to] == a[from..i] + a[i..j] + a[j..to];
    ProductAppend(a[from..i] + a[i..j], a[j..to]);
    ProductAppend(a[from..i], a[i..j]);
    var outer := before * after;
    assert CliSpec.Product(a[from..to]) == outer * inner by {
      Reorder(before, inner, after);
    }
    MulRemainder(outer, inner, k);
    assert (outer * (inner % k)) % k == 0;
  }

  lemma Reorder(x: int, y: int, z: int)
    ensures (x * y) * z == (x * z) * y
  {
  }

  // The valid decks that start below card x.
  ghost function DecksBelow(a: seq<int>, k: int, x: int): set<(int, int)>
  {
    set p | p in CliSpec.ValidSubdecks(a, k) && p.0 < x
  }

  lemma RowSize(x: int, count: nat)
    ensures |set y: int | 0 <= y < count :: (x, y)| == count
  {
    if count > 0 {
      RowSize(x, count - 1);
      assert (set y: int | 0 <= y < count :: (x, y)) ==
             (set y: int | 0 <= y < count - 1 :: (x, y)) + {(x, count - 1)};
    }
  }

  // Let `end` be the first end of a divisible deck that starts at x, or |a|. Then the valid bottom cuts for x are
  // those that leave at least the cards up to `end`.
  lemma CountStart(a: seq<int>, k: int, x: int, end: int)
    requires k > 0 && 0 <= x < end <= |a|
    requires forall e | x < e < end :: CliSpec.Product(a[x..e]) % k != 0
    requires end < |a| ==> CliSpec.Product(a[x..end]) % k == 0
    ensures |DecksBelow(a, k, x + 1)| ==
            |DecksBelow(a, k, x)| + if CliSpec.Product(a[x..end]) % k == 0 then |a| - end + 1 else 0
  {
    var count: nat := if CliSpec.Product(a[x..end]) % k == 0 then |a| - end + 1 else 0;
    var row := set y: int | 0 <= y < count :: (x, y);
    forall y: int
      ensures (x, y) in CliSpec.ValidSubdecks(a, k) <==> 0 <= y < count
    {
      if 0 <= y < count {
        DivisibleWider(a, k, x, end, x, |a| - y);
        assert CliSpec.IsValidSubdeck(a, x, y, k);
      } else if (x, y) in CliSpec.ValidSubdecks(a, k) {
        assert CliSpec.IsValidSubdeck(a, x, y, k);
        assert CliSpec.Product(a[x..|a| - y]) % k == 0;
      }
    }
    assert DecksBelow(a, k, x + 1) == DecksBelow(a, k, x) + row;
    assert DecksBelow(a, k, x) !! row;
    RowSize(x, count);
  }

  // A window over the cards moves to the right. Its cards from `front` on are kept as one remainder, and for
  // each card before `front` the remainder of the cards from it to `front` is stored.
  method Solve(n: int, k: int, a: seq<int>) returns (result: int)
    requires 0 <= n && |a| == n && k > 0
    ensures CliSpec.Answer(n, k, a, result)
  {
    hide CliSpec.Product;
    var stored := new int[n];
    var front, end, back := 0, 0, 1 % k;
    assert back == CliSpec.Product(a[0..0]) % k by {
      reveal CliSpec.Product;
    }
    result := 0;
    assert DecksBelow(a, k, 0) == {};
    for x := 0 to n
      invariant x <= front <= end <= n
      invariant back == CliSpec.Product(a[front..end]) % k
      invariant forall i | x <= i < front :: stored[i] == CliSpec.Product(a[i..front]) % k
      invariant forall e | x < e < end :: CliSpec.Product(a[x..e]) % k != 0
      invariant result == |DecksBelow(a, k, x)|
    {
      var window := back;
      if x < front {
        JoinRanges(a, k, x, front, end);
        window := stored[x] * back % k;
      }
      while end == x || (end < n && window != 0)
        invariant front <= end <= n && x <= end
        invariant back == CliSpec.Product(a[front..end]) % k
        invariant window == CliSpec.Product(a[x..end]) % k
        invariant forall i | x <= i < front :: stored[i] == CliSpec.Product(a[i..front]) % k
        invariant forall e | x < e < end :: CliSpec.Product(a[x..e]) % k != 0
        decreases n - end
      {
        ExtendEnd(a, k, front, end);
        back := back * a[end] % k;
        end := end + 1;
        window := back;
        if x < front {
          JoinRanges(a, k, x, front, end);
          window := stored[x] * back % k;
        }
      }
      CountStart(a, k, x, end);
      if window == 0 {
        result := result + (n - end + 1);
      }
      if x == front {
        var i, rest := end, 1 % k;
        assert rest == CliSpec.Product(a[end..end]) % k by {
          reveal CliSpec.Product;
        }
        while i > x + 1
          invariant x + 1 <= i <= end
          invariant rest == CliSpec.Product(a[i..end]) % k
          invariant forall j | i <= j < end :: stored[j] == CliSpec.Product(a[j..end]) % k
        {
          i := i - 1;
          ExtendStart(a, k, i, end);
          rest := a[i] * rest % k;
          stored[i] := rest;
        }
        assert forall j | x + 1 <= j < end :: stored[j] == CliSpec.Product(a[j..end]) % k;
        front, back := end, 1 % k;
        assert back == CliSpec.Product(a[front..end]) % k by {
          reveal CliSpec.Product;
        }
      }
      forall e {:trigger a[x + 1..e]} | x + 1 < e < end
        ensures CliSpec.Product(a[x + 1..e]) % k != 0
      {
        if CliSpec.Product(a[x + 1..e]) % k == 0 {
          DivisibleWider(a, k, x + 1, e, x, e);
        }
      }
    }
    assert DecksBelow(a, k, n) == CliSpec.ValidSubdecks(a, k);
  }
}
