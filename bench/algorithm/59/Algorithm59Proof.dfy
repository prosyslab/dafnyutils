include "Algorithm59Spec.dfy"
include "Algorithm59Core.dfy"

module Algorithm59Proof {
  import BenchIO
  import AlgorithmIO
  import Schema = Algorithm59Schema
  import CliSpec = Algorithm59Spec
  import CliCore = Algorithm59Core

  twostate lemma CoreSummaryImpliesSpec(raw: Schema.Algorithm59CmdRaw, io: BenchIO.IO, exit: int)
    requires CliCore.CoreSummary(raw, io, exit)
    ensures CliSpec.Spec(raw, io, exit)
  {
    if CliSpec.Valid(raw) {
      var output :| CliCore.AnswerSummary(raw.a, raw.s, output) &&
                    AlgorithmIO.Answered(io, CliSpec.OutputText(output), exit);
      SameElementsArePermutation(raw.a);
      AnswerSummaryImpliesAnswer(raw.a, raw.s, output);
    }
  }

  // Each integer from 1 to |a|, once.
  ghost predicate Permutation(a: seq<int>)
  {
    (forall i :: 0 <= i < |a| ==> 1 <= a[i] <= |a|) &&
    (forall i, j :: 0 <= i < j < |a| ==> a[i] != a[j])
  }

  lemma AscendingCounts(n: nat, v: int)
    ensures multiset(CliSpec.Ascending(n))[v] == if 1 <= v <= n then 1 else 0
  {
    if n > 0 {
      assert CliSpec.Ascending(n) == CliSpec.Ascending(n - 1) + [n];
      AscendingCounts(n - 1, v);
    }
  }

  lemma SameElementsArePermutation(a: seq<int>)
    requires multiset(a) == multiset(CliSpec.Ascending(|a|))
    ensures Permutation(a)
  {
    forall i | 0 <= i < |a|
      ensures 1 <= a[i] <= |a|
    {
      AscendingCounts(|a|, a[i]);
      assert a[i] in multiset(a);
    }
    forall i, j | 0 <= i < j < |a|
      ensures a[i] != a[j]
    {
      if a[i] == a[j] {
        assert a == a[..j] + a[j..];
        assert a[..j][i] == a[i] && a[j..][0] == a[j];
        assert a[i] in multiset(a[..j]) && a[j] in multiset(a[j..]);
        AscendingCounts(|a|, a[i]);
        assert multiset(a)[a[i]] == multiset(a[..j])[a[i]] + multiset(a[j..])[a[i]];
        assert false;
      }
    }
  }

  lemma SwapKeepsClosed(a: seq<int>, s: string, i: int)
    requires |s| == |a| - 1 && 0 <= i < |s| && s[i] == '1' && CliCore.Closed(a, s)
    ensures CliCore.Closed(CliSpec.Swapped(a, i), s)
  {
    var next := CliSpec.Swapped(a, i);
    forall b, k | 0 <= b <= k < |s| && s[k] != '1'
      ensures next[b] <= k + 1
    {
      assert k != i;
      if b == i {
        assert a[i + 1] <= k + 1;
      } else if b == i + 1 {
        assert a[i] <= k + 1;
      }
    }
  }

  // Swaps do not move an element over a forbidden position, so the sorted array shows where each one was.
  lemma ClosedIfSwapsSort(arrays: seq<seq<int>>, s: string, n: nat)
    requires |arrays| > 0 && arrays[|arrays| - 1] == CliSpec.Ascending(n) && |s| == n - 1
    requires forall k :: 0 <= k < |arrays| - 1 ==> CliSpec.SwapStep(s, arrays[k], arrays[k + 1])
    ensures |arrays[0]| == n && CliCore.Closed(arrays[0], s)
  {
    if |arrays| > 1 {
      var rest := arrays[1..];
      forall k | 0 <= k < |rest| - 1
        ensures CliSpec.SwapStep(s, rest[k], rest[k + 1])
      {
        assert rest[k] == arrays[k + 1] && rest[k + 1] == arrays[k + 2];
      }
      ClosedIfSwapsSort(rest, s, n);
      assert CliSpec.SwapStep(s, arrays[0], arrays[1]);
      var i :| 0 <= i < |arrays[0]| - 1 && i < |s| && s[i] == '1' && arrays[1] == CliSpec.Swapped(arrays[0], i);
      assert CliSpec.Swapped(arrays[1], i) == arrays[0];
      SwapKeepsClosed(arrays[1], s, i);
    }
  }

  // The sum of the elements times their positions. Exchanging neighbors that are out of order raises it.
  ghost function Weight(a: seq<int>): int
  {
    if a == [] then 0 else Weight(a[..|a| - 1]) + (|a| - 1) * a[|a| - 1]
  }

  lemma SwapWeight(a: seq<int>, i: int)
    requires 0 <= i < |a| - 1
    ensures Weight(CliSpec.Swapped(a, i)) == Weight(a) + a[i] - a[i + 1]
  {
    var next := CliSpec.Swapped(a, i);
    var last := |a| - 1;
    if i + 1 < last {
      assert next[..last] == CliSpec.Swapped(a[..last], i);
      SwapWeight(a[..last], i);
    } else {
      var front := a[..last][..last - 1];
      assert next[..last][..last - 1] == front;
      assert Weight(a) == Weight(front) + (last - 1) * a[last - 1] + last * a[last];
      assert Weight(next) == Weight(front) + (last - 1) * a[last] + last * a[last - 1];
    }
  }

  lemma WeightBound(a: seq<int>, largest: nat)
    requires forall i :: 0 <= i < |a| ==> 0 <= a[i] <= largest
    ensures Weight(a) <= |a| * |a| * largest
  {
    if a != [] {
      var n := |a| - 1;
      WeightBound(a[..n], largest);
      assert n * a[n] <= n * largest;
      assert n * n * largest + n * largest <= (n + 1) * (n + 1) * largest;
    }
  }

  ghost function UpTo(n: nat): (values: set<int>)
    ensures |values| == n
    ensures forall v :: v in values <==> 1 <= v <= n
  {
    if n == 0 then {} else UpTo(n - 1) + {n}
  }

  lemma DistinctCount(a: seq<int>)
    requires forall i, j :: 0 <= i < j < |a| ==> a[i] != a[j]
    ensures |set v | v in a| == |a|
  {
    if a != [] {
      var n := |a| - 1;
      DistinctCount(a[..n]);
      assert a == a[..n] + [a[n]];
      assert (set v | v in a) == (set v | v in a[..n]) + {a[n]};
      assert a[n] !in a[..n];
    }
  }

  // |a| distinct integers from 1 to |a| are all of them.
  lemma AllPresent(a: seq<int>)
    requires Permutation(a)
    ensures forall v :: 1 <= v <= |a| ==> v in a
  {
    var present := set v | v in a;
    DistinctCount(a);
    var missing := UpTo(|a|) - present;
    assert UpTo(|a|) == present + missing;
    assert present !! missing;
    assert missing == {};
    forall v | 1 <= v <= |a|
      ensures v in a
    {
      assert v in present + missing;
    }
  }

  lemma IncreasingAtLeast(a: seq<int>, j: int)
    requires Permutation(a) && forall i :: 0 <= i < |a| - 1 ==> a[i] < a[i + 1]
    requires 0 <= j < |a|
    ensures a[j] >= j + 1
  {
    if j > 0 {
      IncreasingAtLeast(a, j - 1);
    }
  }

  lemma IncreasingAtMost(a: seq<int>, j: int)
    requires Permutation(a) && forall i :: 0 <= i < |a| - 1 ==> a[i] < a[i + 1]
    requires 0 <= j < |a|
    ensures a[j] <= j + 1
    decreases |a| - j
  {
    if j < |a| - 1 {
      IncreasingAtMost(a, j + 1);
    }
  }

  lemma SortableIfClosed(a: seq<int>, s: string)
    requires Permutation(a) && |s| == |a| - 1 && CliCore.Closed(a, s)
    ensures CliSpec.Sortable(a, s)
    decreases |a| * |a| * |a| - Weight(a)
  {
    WeightBound(a, |a|);
    if forall i :: 0 <= i < |a| - 1 ==> a[i] < a[i + 1] {
      forall j | 0 <= j < |a|
        ensures a[j] == j + 1
      {
        IncreasingAtLeast(a, j);
        IncreasingAtMost(a, j);
      }
      var arrays := [a];
      assert arrays[|arrays| - 1] == CliSpec.Ascending(|a|);
    } else {
      var i :| 0 <= i < |a| - 1 && !(a[i] < a[i + 1]);
      if s[i] != '1' {
        // The first i + 1 elements are 1 to i + 1, so the next one is larger than all of them.
        var front := a[..i + 1];
        assert Permutation(front);
        AllPresent(front);
        assert a[i + 1] !in front;
        assert a[i + 1] > i + 1 >= a[i];
        assert false;
      }
      var next := CliSpec.Swapped(a, i);
      SwapKeepsClosed(a, s, i);
      SwapWeight(a, i);
      assert Permutation(next);
      SortableIfClosed(next, s);
      var arrays: seq<seq<int>> :|
        |arrays| > 0 && arrays[0] == next && arrays[|arrays| - 1] == CliSpec.Ascending(|next|) &&
        forall k :: 0 <= k < |arrays| - 1 ==> CliSpec.SwapStep(s, arrays[k], arrays[k + 1]);
      var longer := [a] + arrays;
      assert CliSpec.SwapStep(s, a, next);
      forall k | 0 <= k < |longer| - 1
        ensures CliSpec.SwapStep(s, longer[k], longer[k + 1])
      {
        if k > 0 {
          assert longer[k] == arrays[k - 1] && longer[k + 1] == arrays[k];
        }
      }
      assert longer[0] == a && longer[|longer| - 1] == CliSpec.Ascending(|a|);
    }
  }

  lemma AnswerSummaryImpliesAnswer(a: seq<int>, s: string, output: string)
    requires Permutation(a)
    ensures CliCore.AnswerSummary(a, s, output) ==> CliSpec.Answer(a, s, output)
  {
    if CliCore.AnswerSummary(a, s, output) {
      if CliCore.Closed(a, s) {
        SortableIfClosed(a, s);
      } else if CliSpec.Sortable(a, s) {
        var arrays: seq<seq<int>> :|
          |arrays| > 0 && arrays[0] == a && arrays[|arrays| - 1] == CliSpec.Ascending(|a|) &&
          forall k :: 0 <= k < |arrays| - 1 ==> CliSpec.SwapStep(s, arrays[k], arrays[k + 1]);
        ClosedIfSwapsSort(arrays, s, |a|);
        assert false;
      }
    }
  }
}
