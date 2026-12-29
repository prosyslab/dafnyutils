include "../Spec/FactorSpec.dfy"

module FactorProof {
  import BenchIO
  import Decimal
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened Emission
  import opened Sequences
  import opened FactorSchema
  import opened FactorSpec

  // Divisibility.

  lemma ProductDivisible(d: nat, q: nat)
    requires d > 0
    ensures (d * q) % d == 0
  {
    var quotient := (d * q) / d;
    var rest := (d * q) % d;
    assert d * q == d * quotient + rest;
    assert d * (q - quotient) == rest;
    if q - quotient >= 1 {
      assert d * (q - quotient) >= d * 1;
    } else if q - quotient <= -1 {
      assert d * (q - quotient) <= d * (-1);
    }
  }

  lemma DividesTransitive(a: nat, b: nat, c: nat)
    requires a > 0 && b > 0 && Divides(a, b) && Divides(b, c)
    ensures Divides(a, c)
  {
    assert b == a * (b / a);
    assert c == b * (c / b);
    assert c == a * ((b / a) * (c / b));
    ProductDivisible(a, (b / a) * (c / b));
  }

  // No number from 2 up to `bound` divides `n`.
  ghost predicate NoDivisorBelow(n: nat, bound: nat)
  {
    forall d: nat {:trigger Divides(d, n)} | 2 <= d < bound :: !Divides(d, n)
  }

  // The first number above 1 that divides `n` is a prime.
  lemma FirstDivisorPrime(n: nat, d: nat)
    requires d >= 2 && Divides(d, n) && NoDivisorBelow(n, d)
    ensures Prime(d)
  {
    forall e: nat | 2 <= e < d
      ensures !Divides(e, d)
    {
      if Divides(e, d) {
        DividesTransitive(e, d, n);
      }
    }
  }

  lemma QuotientKeepsNoDivisor(n: nat, d: nat, bound: nat)
    requires d > 0 && Divides(d, n) && NoDivisorBelow(n, bound)
    ensures NoDivisorBelow(n / d, bound)
  {
    var quotient := n / d;
    assert n == d * quotient;
    forall e: nat | 2 <= e < bound
      ensures !Divides(e, quotient)
    {
      if Divides(e, quotient) {
        ProductDivisible(quotient, d);
        assert Divides(quotient, n);
        DividesTransitive(e, quotient, n);
      }
    }
  }

  // After 2 only odd numbers have to be tried.
  lemma NextCandidate(n: nat, d: nat)
    requires d >= 2 && (d == 2 || d % 2 == 1) && !Divides(d, n) && NoDivisorBelow(n, d)
    ensures NoDivisorBelow(n, if d == 2 then 3 else d + 2)
  {
    if d != 2 {
      var even: nat := d + 1;
      if Divides(even, n) {
        assert even == 2 * (even / 2);
        ProductDivisible(2, even / 2);
        assert Divides(2, even);
        DividesTransitive(2, even, n);
      }
      assert !Divides(even, n);
    }
  }

  // A number with no divisor up to its square root is a prime.
  lemma SquareBoundPrime(n: nat, d: nat)
    requires n >= 2 && d >= 2 && d * d > n && NoDivisorBelow(n, d)
    ensures Prime(n)
  {
    forall e: nat | 2 <= e < n
      ensures !Divides(e, n)
    {
      if Divides(e, n) {
        var cofactor: nat := n / e;
        assert n == e * cofactor;
        assert e >= d;
        if cofactor < 2 {
          if cofactor == 1 {
            assert false;
          }
          assert false;
        }
        if cofactor >= d {
          assert e * cofactor >= d * cofactor >= d * d;
          assert false;
        }
        ProductDivisible(cofactor, e);
        assert Divides(cofactor, n);
      }
    }
  }

  lemma ProductAppend(values: seq<nat>, value: nat)
    ensures Product(values + [value]) == Product(values) * value
  {
    assert (values + [value])[..|values|] == values;
  }

  // Trial division: `factors` are the primes that were divided out, `remaining` is what is left, and no number below
  // `divisor` divides it.
  ghost predicate Trial(n: nat, factors: seq<nat>, remaining: nat, divisor: nat)
  {
    n >= 1 && remaining >= 1 && divisor >= 2 && (divisor == 2 || divisor % 2 == 1) &&
    Product(factors) * remaining == n && Ascending(factors) &&
    (forall p | p in factors :: Prime(p) && p <= divisor) &&
    NoDivisorBelow(remaining, divisor)
  }

  lemma TrialStart(n: nat)
    requires n >= 1
    ensures Trial(n, [], n, 2)
  {
  }

  lemma Associative(a: int, b: int, c: int)
    ensures (a * b) * c == a * (b * c)
  {
  }

  lemma TrialDivide(n: nat, factors: seq<nat>, remaining: nat, divisor: nat)
    requires Trial(n, factors, remaining, divisor) && Divides(divisor, remaining)
    ensures remaining / divisor < remaining && Trial(n, factors + [divisor], remaining / divisor, divisor)
  {
    var quotient: nat := remaining / divisor;
    assert remaining == divisor * quotient;
    assert quotient >= 1;
    assert divisor * quotient >= 2 * quotient;
    FirstDivisorPrime(remaining, divisor);
    QuotientKeepsNoDivisor(remaining, divisor, divisor);
    ProductAppend(factors, divisor);
    Associative(Product(factors), divisor, quotient);
    var next := factors + [divisor];
    forall i, j | 0 <= i < j < |next|
      ensures next[i] <= next[j]
    {
      assert next[i] == factors[i] && factors[i] in factors;
    }
  }

  lemma TrialSkip(n: nat, factors: seq<nat>, remaining: nat, divisor: nat)
    requires Trial(n, factors, remaining, divisor) && !Divides(divisor, remaining)
    ensures Trial(n, factors, remaining, if divisor == 2 then 3 else divisor + 2)
  {
    NextCandidate(remaining, divisor);
  }

  lemma TrialEnd(n: nat, factors: seq<nat>, remaining: nat, divisor: nat)
    requires Trial(n, factors, remaining, divisor) && divisor * divisor > remaining
    ensures Factorization(n, if remaining > 1 then factors + [remaining] else factors)
  {
    if remaining > 1 {
      SquareBoundPrime(remaining, divisor);
      if remaining < divisor {
        ProductDivisible(remaining, 1);
        assert Divides(remaining, remaining);
        assert false;
      }
      ProductAppend(factors, remaining);
      var next := factors + [remaining];
      forall i, j | 0 <= i < j < |next|
        ensures next[i] <= next[j]
      {
        assert next[i] == factors[i] && factors[i] in factors;
      }
      assert forall p | p in next :: p in factors || p == remaining;
    }
  }

  // Sequences.

  lemma ConcatAppend<T>(pieces: seq<seq<T>>, piece: seq<T>)
    ensures Concat(pieces + [piece]) == Concat(pieces) + piece
  {
    assert (pieces + [piece])[..|pieces|] == pieces;
  }

  // The runs of equal factors before `from` have the values `primes`.
  ghost predicate Runs(factors: seq<nat>, from: nat, primes: seq<nat>)
  {
    from <= |factors| &&
    (forall i, j | 0 <= i < j < |primes| :: primes[i] < primes[j]) &&
    (forall p: nat :: p in primes <==> p in factors[..from]) &&
    (from < |factors| ==> forall p | p in primes :: p < factors[from])
  }

  lemma RunStart(factors: seq<nat>)
    ensures Runs(factors, 0, [])
  {
  }

  lemma RunEnd(factors: seq<nat>, primes: seq<nat>)
    requires Runs(factors, |factors|, primes)
    ensures forall i, j | 0 <= i < j < |primes| :: primes[i] < primes[j]
    ensures forall p: nat :: p in primes <==> p in factors
  {
    assert factors[..|factors|] == factors;
  }

  // The next run holds every occurrence of its value.
  lemma RunStep(factors: seq<nat>, from: nat, to: nat, primes: seq<nat>)
    requires Ascending(factors) && from < to <= |factors| && Runs(factors, from, primes)
    requires forall i | from <= i < to :: factors[i] == factors[from]
    requires to == |factors| || factors[to] != factors[from]
    ensures Runs(factors, to, primes + [factors[from]])
    ensures multiset(factors)[factors[from]] == to - from
  {
    var value := factors[from];
    var before, run, after := factors[..from], factors[from..to], factors[to..];
    assert factors == before + run + after;
    assert factors[..to] == before + run;
    assert run[0] == value;
    assert forall p: nat :: p in run <==> p == value;
    assert value !in primes;
    assert value !in before;
    if to < |factors| {
      assert value <= factors[to];
    }
    forall i | 0 <= i < |after|
      ensures after[i] != value
    {
      assert factors[to] <= factors[to + i];
    }
    assert value !in after;
    EqualCount(run, value);
    var next := primes + [value];
    forall i, j | 0 <= i < j < |next|
      ensures next[i] < next[j]
    {
      assert next[i] == primes[i] && primes[i] in primes;
    }
    forall p: nat
      ensures p in next <==> p in factors[..to]
    {
    }
    if to < |factors| {
      forall p | p in next
        ensures p < factors[to]
      {
      }
    }
  }

  lemma EqualCount(values: seq<nat>, value: nat)
    requires forall i | 0 <= i < |values| :: values[i] == value
    ensures multiset(values)[value] == |values|
  {
    if values != [] {
      var last := |values| - 1;
      assert values == values[..last] + [value];
      EqualCount(values[..last], value);
    }
  }

  // Digits.

  lemma PrefixValue(digits: Bytes, n: nat)
    requires AllDigits(digits) && n <= |digits|
    ensures AllDigits(digits[..n]) && DigitsValue(digits[..n]) <= DigitsValue(digits)
    decreases |digits|
  {
    if n < |digits| {
      var shorter := digits[..|digits| - 1];
      PrefixValue(shorter, n);
      assert shorter[..n] == digits[..n];
    } else {
      assert digits[..n] == digits;
    }
  }

  // Without a run of digits that reaches 2^128, GNU does not hand the text to GMP.
  lemma SmallStart(text: Bytes, end: nat)
    requires end <= |text| && AllDigits(text[..end]) && DigitsValue(text[..end]) < TwoTo128
    requires end == |text| || !('0' <= text[end] <= '9')
    ensures !HugeStart(text)
  {
    forall n: nat | n <= |text| && AllDigits(text[..n])
      ensures DigitsValue(text[..n]) < TwoTo128
    {
      if n > end {
        assert text[..n][end] == text[end];
        assert false;
      }
      PrefixValue(text[..end], n);
      assert text[..end][..n] == text[..n];
    }
  }

  function DigitChar(digit: nat): char
    requires digit < 10
  {
    (('0' as int) + digit) as char
  }

  // Decimal.NatText one digit at a time.
  lemma LastDigit(value: nat)
    ensures Decimal.NatText(value) ==
            (if value < 10 then "" else Decimal.NatText(value / 10)) + [DigitChar(value % 10)]
  {
    assert "0123456789" == ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9'];
  }

  lemma AsciiBytes(text: string)
    requires forall i | 0 <= i < |text| :: text[i] < '\U{80}'
    ensures Utf8.Encode(text) == text
  {
    if text != [] {
      AsciiBytes(text[1..]);
    }
  }

  twostate lemma ReportImpliesSpec(raw: FactorCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
    ensures Spec(raw, io, exit)
  {
  }
}
