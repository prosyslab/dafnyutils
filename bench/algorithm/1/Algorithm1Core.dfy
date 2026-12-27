include "Algorithm1Spec.dfy"
include "Algorithm1Schema.dfy"
include "../../core/IO.dfy"
module Algorithm1Core {
  import BenchIO
  import BenchWorld
  import Schema = Algorithm1Schema
  import CliSpec = Algorithm1Spec
  import AlgorithmIO

  twostate predicate CoreSummary(raw: Schema.Algorithm1CmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdoutRegion, io.stderrRegion
  {
    if CliSpec.Valid(raw) then
      exists result: int ::
        AnswerSummary(raw.x, result) && AlgorithmIO.Answered(io, CliSpec.OutputText(result), exit)
    else
      AlgorithmIO.InvalidInput(io, CliSpec.InvalidInputText(), exit)
  }

  method RunCore(raw: Schema.Algorithm1CmdRaw, io: BenchIO.IO) returns (exit: int)
    modifies io.stdoutRegion, io.stderrRegion
    ensures CoreSummary(raw, io, exit)
  {
    if !CliSpec.Valid(raw) {
      var written := io.WriteStderr(CliSpec.InvalidInputText());
      exit := if written.Err? then 1 else 2;
      return;
    }
    var result := Solve(raw.x);
    var text := CliSpec.OutputText(result);
    var written := io.WriteStdout(text);
    exit := if written.Err? then 1 else 0;
  }

  function BetterOrEqual(a: int, b: int): bool
  {
    CliSpec.SumOfDigits(a) > CliSpec.SumOfDigits(b) ||
    (CliSpec.SumOfDigits(a) == CliSpec.SumOfDigits(b) && a >= b)
  }

  function Best(x: int): int
    requires x >= 1
    decreases x
  {
    if x < 10 then x else
    var prefix := x / 10;
    var fallback := if prefix == 1 then 9 else 10 * Best(prefix - 1) + 9;
    if BetterOrEqual(x, fallback) then x else fallback
  }

  lemma SumOfDigitsNonnegative(n: int)
    ensures CliSpec.SumOfDigits(n) >= 0
    decreases if n <= 0 then 0 else n
  {
    if n > 0 {
      SumOfDigitsNonnegative(n / 10);
    }
  }

  lemma SumAppendDigit(n: int, d: int)
    requires n >= 0
    requires 0 <= d < 10
    ensures CliSpec.SumOfDigits(10 * n + d) == CliSpec.SumOfDigits(n) + d
  {
    assert (10 * n + d) % 10 == d;
    assert (10 * n + d) / 10 == n;
  }

  lemma BestIsOptimal(x: int)
    requires x >= 1
    ensures 1 <= Best(x) <= x
    ensures forall t :: 1 <= t <= x ==> CliSpec.SumOfDigits(Best(x)) >= CliSpec.SumOfDigits(t)
    ensures forall t :: 1 <= t <= x && CliSpec.SumOfDigits(t) == CliSpec.SumOfDigits(Best(x)) ==> t <= Best(x)
    decreases x
  {
    if x < 10 {
      assert Best(x) == x;
      forall t | 1 <= t <= x
        ensures CliSpec.SumOfDigits(Best(x)) >= CliSpec.SumOfDigits(t)
        ensures CliSpec.SumOfDigits(t) == CliSpec.SumOfDigits(Best(x)) ==> t <= Best(x)
      {
        assert t < 10;
        assert CliSpec.SumOfDigits(t) == t;
      }
      return;
    }

    var prefix := x / 10;
    var digit := x % 10;
    assert prefix >= 1;
    assert 0 <= digit < 10;
    assert x == 10 * prefix + digit;
    SumAppendDigit(prefix, digit);

    var fallback := if prefix == 1 then 9 else 10 * Best(prefix - 1) + 9;
    if prefix > 1 {
      BestIsOptimal(prefix - 1);
      SumAppendDigit(Best(prefix - 1), 9);
      assert 1 <= Best(prefix - 1) <= prefix - 1;
      assert fallback <= 10 * (prefix - 1) + 9;
      assert fallback < x;
    } else {
      assert fallback == 9;
      assert fallback < x;
    }

    assert 1 <= fallback <= x;
    assert 1 <= Best(x) <= x;

    forall t | 1 <= t <= x
      ensures CliSpec.SumOfDigits(fallback) >= CliSpec.SumOfDigits(t) || CliSpec.SumOfDigits(x) >= CliSpec.SumOfDigits(t)
      ensures CliSpec.SumOfDigits(t) == CliSpec.SumOfDigits(fallback) && CliSpec.SumOfDigits(fallback) > CliSpec.SumOfDigits(x) ==> t <= fallback
      ensures CliSpec.SumOfDigits(t) == CliSpec.SumOfDigits(x) && CliSpec.SumOfDigits(x) >= CliSpec.SumOfDigits(fallback) ==> t <= x
    {
      var q := t / 10;
      var d := t % 10;
      assert 0 <= d < 10;
      assert t == 10 * q + d;
      SumAppendDigit(q, d);

      if q == prefix {
        assert d <= digit;
        assert CliSpec.SumOfDigits(t) <= CliSpec.SumOfDigits(x);
        assert t <= x;
      } else {
        assert q < prefix;
        if prefix == 1 {
          assert q == 0;
          assert t < 10;
          assert CliSpec.SumOfDigits(t) == t;
          assert t <= fallback;
          assert CliSpec.SumOfDigits(t) <= CliSpec.SumOfDigits(fallback);
        } else {
          if q == 0 {
            assert CliSpec.SumOfDigits(q) == 0;
            SumOfDigitsNonnegative(Best(prefix - 1));
            assert CliSpec.SumOfDigits(q) <= CliSpec.SumOfDigits(Best(prefix - 1));
            assert CliSpec.SumOfDigits(t) <= CliSpec.SumOfDigits(fallback);
          } else {
            assert 1 <= q <= prefix - 1;
            assert CliSpec.SumOfDigits(Best(prefix - 1)) >= CliSpec.SumOfDigits(q);
            assert CliSpec.SumOfDigits(t) <= CliSpec.SumOfDigits(fallback);
            if CliSpec.SumOfDigits(t) == CliSpec.SumOfDigits(fallback) {
              assert d == 9;
              assert CliSpec.SumOfDigits(q) == CliSpec.SumOfDigits(Best(prefix - 1));
              assert q <= Best(prefix - 1);
              assert t <= fallback;
            }
          }
        }
      }
    }

    if BetterOrEqual(x, fallback) {
      assert Best(x) == x;
      forall t | 1 <= t <= x
        ensures CliSpec.SumOfDigits(Best(x)) >= CliSpec.SumOfDigits(t)
        ensures CliSpec.SumOfDigits(t) == CliSpec.SumOfDigits(Best(x)) ==> t <= Best(x)
      {
        assert CliSpec.SumOfDigits(fallback) >= CliSpec.SumOfDigits(t) || CliSpec.SumOfDigits(x) >= CliSpec.SumOfDigits(t);
        assert CliSpec.SumOfDigits(x) >= CliSpec.SumOfDigits(fallback);
        assert CliSpec.SumOfDigits(Best(x)) >= CliSpec.SumOfDigits(t);
        assert t <= x;
      }
    } else {
      assert Best(x) == fallback;
      assert CliSpec.SumOfDigits(fallback) > CliSpec.SumOfDigits(x) ||
             (CliSpec.SumOfDigits(fallback) == CliSpec.SumOfDigits(x) && fallback > x);
      assert CliSpec.SumOfDigits(fallback) > CliSpec.SumOfDigits(x);
      forall t | 1 <= t <= x
        ensures CliSpec.SumOfDigits(Best(x)) >= CliSpec.SumOfDigits(t)
        ensures CliSpec.SumOfDigits(t) == CliSpec.SumOfDigits(Best(x)) ==> t <= Best(x)
      {
        assert CliSpec.SumOfDigits(fallback) >= CliSpec.SumOfDigits(t) || CliSpec.SumOfDigits(x) >= CliSpec.SumOfDigits(t);
        if CliSpec.SumOfDigits(x) >= CliSpec.SumOfDigits(t) {
          assert CliSpec.SumOfDigits(fallback) >= CliSpec.SumOfDigits(t);
        }
        if CliSpec.SumOfDigits(t) == CliSpec.SumOfDigits(Best(x)) {
          assert t <= fallback;
        }
      }
    }
  }

  method Solve(x: int) returns (result: int)
    requires x >= 1
    ensures AnswerSummary(x, result)
  {
    result := Best(x);
  }

  ghost predicate AnswerSummary(x: int, result: int)
  {
    x >= 1 && result == Best(x)
  }
}
