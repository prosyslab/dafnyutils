include "Algorithm4004Spec.dfy"
include "Algorithm4004Core.dfy"

module Algorithm4004Proof {
  import BenchIO
  import AlgorithmIO
  import Schema = Algorithm4004Schema
  import CliSpec = Algorithm4004Spec
  import CliCore = Algorithm4004Core

  twostate lemma CoreSummaryImpliesSpec(raw: Schema.Algorithm4004CmdRaw, io: BenchIO.IO, exit: int)
    requires CliCore.CoreSummary(raw, io, exit)
    ensures CliSpec.Spec(raw, io, exit)
  {
    if CliSpec.Valid(raw) {
      var out :| CliCore.AnswerSummary(raw.a, out) &&
                 AlgorithmIO.Answered(io, CliSpec.OutputText(out), exit);
      AnswerSummaryImpliesAnswer(raw.a, out);
    }
  }

  lemma SingletonFeasible(a: seq<int>)
    requires |a| <= 1
    ensures CliSpec.IsFeasible(a, 0)
  {
    reveal CliSpec.IsFeasible();
    reveal CliSpec.AllCanAdjustTo();
    reveal CliSpec.CanAdjustTo();
    if |a| == 0 {
      assert forall i :: 0 <= i < |a| ==> CliSpec.CanAdjustTo(a[i], 0, 0);
      assert forall i | 0 <= i < |a| :: CliSpec.CanAdjustTo(a[i], 0, 0);
      assert CliSpec.AllCanAdjustTo(a, 0, 0);
      assert CliSpec.IsFeasible(a, 0);
    } else {
      assert forall i :: 0 <= i < |a| ==> CliSpec.CanAdjustTo(a[i], 0, a[0]);
      assert forall i | 0 <= i < |a| :: CliSpec.CanAdjustTo(a[i], 0, a[0]);
      assert CliSpec.AllCanAdjustTo(a, 0, a[0]);
      assert CliSpec.IsFeasible(a, 0);
    }
  }

  lemma TwoValueFeasible(a: seq<int>, lo: int, hi: int, out: int)
    requires CliCore.AllInTwo(a, lo, hi)
    requires lo <= hi
    requires out >= 0
    requires hi - lo == out || hi - lo == 2 * out
    ensures CliSpec.IsFeasible(a, out)
  {
    reveal CliSpec.IsFeasible();
    reveal CliSpec.AllCanAdjustTo();
    reveal CliSpec.CanAdjustTo();
    var target := if hi - lo == 2 * out then lo + out else lo;
    forall i | 0 <= i < |a|
      ensures CliSpec.CanAdjustTo(a[i], out, target)
    {
      assert a[i] == lo || a[i] == hi;
      if hi - lo == 2 * out {
        if a[i] == lo {
          assert target == a[i] + out;
        } else {
          assert target == a[i] - out;
        }
      } else {
        if a[i] == lo {
          assert target == a[i];
        } else {
          assert hi - out == lo;
          assert target == a[i] - out;
        }
      }
    }
    assert CliSpec.AllCanAdjustTo(a, out, target);
    assert CliSpec.IsFeasible(a, out);
  }

  lemma ThreeValueFeasible(a: seq<int>, lo: int, hi: int, out: int)
    requires CliCore.AllInThree(a, lo, lo + out, hi)
    requires hi - lo == 2 * out
    requires out >= 0
    ensures CliSpec.IsFeasible(a, out)
  {
    reveal CliSpec.IsFeasible();
    reveal CliSpec.AllCanAdjustTo();
    reveal CliSpec.CanAdjustTo();
    var target := lo + out;
    forall i | 0 <= i < |a|
      ensures CliSpec.CanAdjustTo(a[i], out, target)
    {
      assert a[i] == lo || a[i] == target || a[i] == hi;
      if a[i] == lo {
        assert target == a[i] + out;
      } else if a[i] == target {
        assert target == a[i];
      } else {
        assert target == a[i] - out;
      }
    }
    assert CliSpec.AllCanAdjustTo(a, out, target);
    assert CliSpec.IsFeasible(a, out);
  }

  lemma FeasibleShape(a: seq<int>, lo: int, hi: int, D: int)
    requires CliCore.IsMin(a, lo)
    requires CliCore.IsMax(a, hi)
    requires lo < hi
    requires D >= 0
    requires CliSpec.IsFeasible(a, D)
    ensures (hi - lo == D && CliCore.AllInTwo(a, lo, hi)) ||
            (hi - lo == 2 * D && CliCore.AllInThree(a, lo, lo + D, hi))
  {
    reveal CliSpec.IsFeasible();
    reveal CliSpec.AllCanAdjustTo();
    reveal CliSpec.CanAdjustTo();
    var T :| CliSpec.AllCanAdjustTo(a, D, T);
    assert forall i :: 0 <= i < |a| ==> CliSpec.CanAdjustTo(a[i], D, T);
    var loIndex :| 0 <= loIndex < |a| && a[loIndex] == lo;
    var hiIndex :| 0 <= hiIndex < |a| && a[hiIndex] == hi;
    assert CliSpec.CanAdjustTo(lo, D, T);
    assert CliSpec.CanAdjustTo(hi, D, T);

    if T == lo {
      assert hi - D == T;
      assert hi - lo == D;
      forall i | 0 <= i < |a|
        ensures a[i] == lo || a[i] == hi
      {
        assert lo <= a[i] <= hi;
        assert CliSpec.CanAdjustTo(a[i], D, T);
        if T == a[i] - D {
          assert a[i] == hi;
        } else if T == a[i] {
          assert a[i] == lo;
        } else {
          assert T == a[i] + D;
          assert a[i] <= lo;
          assert a[i] == lo;
        }
      }
      assert CliCore.AllInTwo(a, lo, hi);
    } else {
      assert T == lo + D;
      if T == hi {
        assert hi - lo == D;
        forall i | 0 <= i < |a|
          ensures a[i] == lo || a[i] == hi
        {
          assert lo <= a[i] <= hi;
          assert CliSpec.CanAdjustTo(a[i], D, T);
          if T == a[i] - D {
            assert a[i] >= hi;
            assert a[i] == hi;
          } else if T == a[i] {
            assert a[i] == hi;
          } else {
            assert T == a[i] + D;
            assert a[i] == lo;
          }
        }
        assert CliCore.AllInTwo(a, lo, hi);
      } else {
        assert T == hi - D;
        assert hi - lo == 2 * D;
        assert lo + D == T;
        forall i | 0 <= i < |a|
          ensures a[i] == lo || a[i] == lo + D || a[i] == hi
        {
          assert lo <= a[i] <= hi;
          assert CliSpec.CanAdjustTo(a[i], D, T);
          if T == a[i] - D {
            assert a[i] == hi;
          } else if T == a[i] {
            assert a[i] == lo + D;
          } else {
            assert T == a[i] + D;
            assert a[i] == lo;
          }
        }
        assert CliCore.AllInThree(a, lo, lo + D, hi);
      }
    }
  }

  lemma FeasibleGapLowerBound(a: seq<int>, lo: int, hi: int, D: int)
    requires CliCore.IsMin(a, lo)
    requires CliCore.IsMax(a, hi)
    requires lo < hi
    requires D >= 0
    requires CliSpec.IsFeasible(a, D)
    ensures hi - lo <= 2 * D
  {
    FeasibleShape(a, lo, hi, D);
  }

  lemma AnswerSummaryImpliesAnswer(a: seq<int>, out: int)
    ensures CliCore.AnswerSummary(a, out) ==> CliSpec.Answer(a, out)
  {
    if CliCore.AnswerSummary(a, out) {
      if |a| <= 1 {
        assert out == 0;
        SingletonFeasible(a);
        assert forall D: int :: 0 <= D < out ==> !CliSpec.IsFeasible(a, D);
        assert CliSpec.Answer(a, out);
        return;
      }

      var lo, hi :| CliCore.IsMin(a, lo) &&
                    CliCore.IsMax(a, hi) &&
                    lo <= hi &&
                    var diff := hi - lo;
                    var mid := lo + diff / 2;
                    (
                      (CliCore.AllInTwo(a, lo, hi) &&
                       ((diff % 2 == 0 && out == diff / 2) ||
                        (diff % 2 != 0 && out == diff))) ||
                      (!CliCore.AllInTwo(a, lo, hi) &&
                       diff % 2 == 0 &&
                       CliCore.AllInThree(a, lo, mid, hi) &&
                       out == diff / 2) ||
                      (!CliCore.AllInTwo(a, lo, hi) &&
                       !(diff % 2 == 0 && CliCore.AllInThree(a, lo, mid, hi)) &&
                       out == -1)
                    );
      var diff := hi - lo;
      var mid := lo + diff / 2;

      if out == -1 {
        assert !CliCore.AllInTwo(a, lo, hi);
        assert !(diff % 2 == 0 && CliCore.AllInThree(a, lo, mid, hi));
        assert lo < hi;
        forall D: int | D >= 0
          ensures !CliSpec.IsFeasible(a, D)
        {
          if CliSpec.IsFeasible(a, D) {
            FeasibleShape(a, lo, hi, D);
            if hi - lo == D && CliCore.AllInTwo(a, lo, hi) {
              assert false;
            } else {
              assert hi - lo == 2 * D;
              assert diff == 2 * D;
              assert diff % 2 == 0;
              assert mid == lo + D;
              assert CliCore.AllInThree(a, lo, mid, hi);
              assert false;
            }
          }
        }
        assert CliSpec.Answer(a, out);
      } else {
        assert out >= 0;
        if CliCore.AllInTwo(a, lo, hi) {
          if diff % 2 == 0 {
            assert out == diff / 2;
            assert diff == 2 * out;
            TwoValueFeasible(a, lo, hi, out);
            if out > 0 {
              assert lo < hi;
              forall D: int | 0 <= D < out
                ensures !CliSpec.IsFeasible(a, D)
              {
                if CliSpec.IsFeasible(a, D) {
                  FeasibleGapLowerBound(a, lo, hi, D);
                  assert 2 * D < 2 * out;
                  assert false;
                }
              }
            }
          } else {
            assert out == diff;
            TwoValueFeasible(a, lo, hi, out);
            assert lo < hi;
            forall D: int | 0 <= D < out
              ensures !CliSpec.IsFeasible(a, D)
            {
              if CliSpec.IsFeasible(a, D) {
                FeasibleShape(a, lo, hi, D);
                if diff == D {
                  assert false;
                } else {
                  assert diff == 2 * D;
                  assert diff % 2 == 0;
                  assert false;
                }
              }
            }
          }
        } else {
          assert diff % 2 == 0;
          assert CliCore.AllInThree(a, lo, mid, hi);
          assert out == diff / 2;
          assert diff == 2 * out;
          ThreeValueFeasible(a, lo, hi, out);
          assert lo < hi;
          forall D: int | 0 <= D < out
            ensures !CliSpec.IsFeasible(a, D)
          {
            if CliSpec.IsFeasible(a, D) {
              FeasibleGapLowerBound(a, lo, hi, D);
              assert 2 * D < 2 * out;
              assert false;
            }
          }
        }
        assert CliSpec.Answer(a, out);
      }
    }
  }
}
