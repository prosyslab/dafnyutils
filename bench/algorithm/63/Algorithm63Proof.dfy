include "Algorithm63Spec.dfy"
include "Algorithm63Core.dfy"

module Algorithm63Proof {
  import BenchIO
  import AlgorithmIO
  import Schema = Algorithm63Schema
  import CliSpec = Algorithm63Spec
  import CliCore = Algorithm63Core

  twostate lemma CoreSummaryImpliesSpec(raw: Schema.Algorithm63CmdRaw, io: BenchIO.IO, exit: int)
    requires CliCore.CoreSummary(raw, io, exit)
    ensures CliSpec.Spec(raw, io, exit)
  {
    if CliSpec.Valid(raw) {
      var result :| CliCore.AnswerSummary(raw.n, raw.k, raw.a, result) &&
                    AlgorithmIO.Answered(io, CliSpec.OutputText(result), exit);
      AnswerSummaryImpliesAnswer(raw.n, raw.k, raw.a, result);
    }
  }

  ghost function ValidYs(
    n: int, k: int, a: seq<int>, x: int, lo: int): set<int>
    requires 0 <= lo <= n
  {
    set y: int |
      lo <= y < n &&
      0 <= x && x + y < n &&
      CliSpec.IsValidSubdeck(a, x, y, k)
      :: y
  }

  ghost function ValidPairs(
    n: int, k: int, a: seq<int>, lo: int): set<(int, int)>
    requires 0 <= lo <= n
  {
    set x: int, y: int |
      lo <= x < n && 0 <= y < n && x + y < n &&
      CliSpec.IsValidSubdeck(a, x, y, k)
      :: (x, y)
  }

  ghost function PairRow(x: int, ys: set<int>): set<(int, int)>
  {
    set y | y in ys :: (x, y)
  }

  lemma PairRowCardinality(x: int, ys: set<int>)
    ensures |PairRow(x, ys)| == |ys|
    decreases |ys|
  {
    if ys != {} {
      var y :| y in ys;
      PairRowCardinality(x, ys - {y});
      assert PairRow(x, ys) == {(x, y)} + PairRow(x, ys - {y}) by {
        assert forall p ::
            p in PairRow(x, ys) <==>
                 p in {(x, y)} + PairRow(x, ys - {y});
      }
      assert (x, y) !in PairRow(x, ys - {y});
    }
  }

  lemma InnerFoldCardinality(n: int, k: int, a: seq<int>, x: int, lo: int, acc: int)
    requires 0 <= lo <= n
    ensures CliCore.Fold(
              CliCore.Range(lo, n),
              acc,
              (accy: int, y: int) =>
                accy +
                (if 0 <= x && 0 <= y && x + y < n &&
                    CliSpec.IsValidSubdeck(a, x, y, k) then 1 else 0)) ==
            acc + |ValidYs(n, k, a, x, lo)|
    decreases n - lo
  {
    if lo < n {
      var rest := ValidYs(n, k, a, x, lo + 1);
      var isValid :=
        0 <= x && x + lo < n && CliSpec.IsValidSubdeck(a, x, lo, k);
      if isValid {
        assert ValidYs(n, k, a, x, lo) == {lo} + rest by {
          assert forall y ::
              y in ValidYs(n, k, a, x, lo) <==> y in {lo} + rest;
        }
        assert lo !in rest;
      } else {
        assert ValidYs(n, k, a, x, lo) == rest by {
          assert forall y ::
              y in ValidYs(n, k, a, x, lo) <==> y in rest;
        }
      }
      InnerFoldCardinality(n, k, a, x, lo + 1, acc + (if isValid then 1 else 0));
    }
  }

  lemma InnerCountCardinality(n: int, k: int, a: seq<int>, x: int)
    requires 0 <= n
    ensures CliCore.InnerCount(n, k, a, x) == |ValidYs(n, k, a, x, 0)|
  {
    InnerFoldCardinality(n, k, a, x, 0, 0);
  }

  lemma OuterFoldCardinality(n: int, k: int, a: seq<int>, lo: int, acc: int)
    requires 0 <= lo <= n
    ensures CliCore.Fold(
              CliCore.Range(lo, n),
              acc,
              (accx: int, x: int) => accx + CliCore.InnerCount(n, k, a, x)) ==
            acc + |ValidPairs(n, k, a, lo)|
    decreases n - lo
  {
    if lo < n {
      InnerCountCardinality(n, k, a, lo);
      var ys := ValidYs(n, k, a, lo, 0);
      var row := PairRow(lo, ys);
      var rest := ValidPairs(n, k, a, lo + 1);
      PairRowCardinality(lo, ys);
      assert ValidPairs(n, k, a, lo) == row + rest by {
        assert forall p ::
            p in ValidPairs(n, k, a, lo) <==> p in row + rest;
      }
      assert row * rest == {};
      var step := (accx: int, x: int) => accx + CliCore.InnerCount(n, k, a, x);
      calc {
         CliCore.Fold(CliCore.Range(lo, n), acc, step);
      == CliCore.Fold(CliCore.Range(lo + 1, n), acc + CliCore.InnerCount(n, k, a, lo), step);
      == {
           OuterFoldCardinality(n, k, a, lo + 1, acc + CliCore.InnerCount(n, k, a, lo));
         } acc + CliCore.InnerCount(n, k, a, lo) + |rest|;
      == acc + |ValidPairs(n, k, a, lo)|;
      }
    }
  }

  lemma CountCardinality(n: int, k: int, a: seq<int>)
    requires 0 <= n
    ensures CliCore.Count(n, k, a) == |ValidPairs(n, k, a, 0)|
  {
    OuterFoldCardinality(n, k, a, 0, 0);
  }

  lemma ValidPairsMatchSpec(n: int, k: int, a: seq<int>)
    requires 0 <= n
    requires |a| == n
    ensures ValidPairs(n, k, a, 0) == CliSpec.ValidSubdecks(a, k)
  {
    assert forall p :: p in ValidPairs(n, k, a, 0) <==> p in CliSpec.ValidSubdecks(a, k);
  }

  lemma AnswerSummaryImpliesAnswer(n: int, k: int, a: seq<int>, result: int)
    ensures CliCore.AnswerSummary(n, k, a, result) ==>
              CliSpec.Answer(n, k, a, result)
  {
    if CliCore.AnswerSummary(n, k, a, result) {
      CountCardinality(n, k, a);
      ValidPairsMatchSpec(n, k, a);
    }
  }
}
