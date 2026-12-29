include "../Spec/SeqSpec.dfy"

module SeqProof {
  import BenchIO
  import Decimal
  import Utf8 = Utf8Semantics
  import opened Emission
  import opened SeqSchema
  import opened SeqSpec

  // text[from..end] are digits and no digit follows them.
  predicate MaximalRun(text: string, hex: bool, from: nat, end: nat)
  {
    from <= end <= |text| && (forall i | from <= i < end :: IsDigit(hex, text[i])) &&
    (end == |text| || !IsDigit(hex, text[end]))
  }

  lemma RunUnique(text: string, hex: bool, from: nat, end: nat, other: nat)
    requires MaximalRun(text, hex, from, end) && MaximalRun(text, hex, from, other)
    ensures end == other
  {
  }

  // The parts of a numeral stand where a scan of maximal runs of digits looks for them.
  lemma SpellingParts(hex: bool, n: Numeral, text: string)
    requires WellFormed(hex, n) && text == Spelled(n)
    ensures |n.whole| <= |text| && text[..|n.whole|] == n.whole && MaximalRun(text, hex, 0, |n.whole|)
    ensures n.point <==> |n.whole| < |text| && text[|n.whole|] == '.'
    ensures var end := |n.whole| + (if n.point then 1 + |n.fraction| else 0);
            end <= |text| && (n.point ==> text[|n.whole| + 1..end] == n.fraction &&
                                          MaximalRun(text, hex, |n.whole| + 1, end)) &&
            (n.exponent.NoExponent? ==> end == |text|) &&
            (n.exponent.Exponent? ==>
               var digits := end + 1 + |n.exponent.sign|;
               digits < |text| && text[end] == n.exponent.marker && text[end + 1..digits] == n.exponent.sign &&
               text[digits..] == n.exponent.digits && MaximalRun(text, false, digits, |text|) &&
               (n.exponent.sign == "" ==> text[end + 1] != '+' && text[end + 1] != '-'))
  {
    hide *;
    reveal WellFormed, Spelled, AllDigits, IsDigit, MaximalRun;
    var mantissa := n.whole + (if n.point then "." + n.fraction else "");
    var exponent := if n.exponent.NoExponent? then "" else [n.exponent.marker] + n.exponent.sign + n.exponent.digits;
    assert text == mantissa + exponent;
    var end := |mantissa|;
    assert text[..|n.whole|] == n.whole;
    assert text[end..] == exponent;
    if n.exponent.Exponent? {
      assert text[end] == n.exponent.marker;
      var digits := end + 1 + |n.exponent.sign|;
      assert text[end + 1..digits] == n.exponent.sign;
      assert text[digits..] == n.exponent.digits;
      assert n.exponent.sign == "" ==> text[end + 1] == n.exponent.digits[0];
      forall i | digits <= i < |text|
        ensures IsDigit(false, text[i])
      {
        assert text[i] == n.exponent.digits[i - digits];
      }
    }
    forall i | 0 <= i < |n.whole|
      ensures IsDigit(hex, text[i])
    {
      assert text[i] == n.whole[i];
    }
    if n.point {
      assert text[|n.whole| + 1..end] == n.fraction;
      forall i | |n.whole| + 1 <= i < end
        ensures IsDigit(hex, text[i])
      {
        assert text[i] == n.fraction[i - |n.whole| - 1];
      }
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

  lemma QuotientNonnegative(number: int, divisor: int)
    requires number >= 0 && divisor > 0
    ensures number / divisor >= 0
  {
  }

  lemma TermNext(b: Bounds, i: nat)
    ensures Term(b, i + 1) == Term(b, i) + b.increment.units * Pow10(Precision(b) - b.increment.decimals)
  {
    var step := b.increment.units * Pow10(Precision(b) - b.increment.decimals);
    assert (i + 1) * step == i * step + step;
  }

  // Every number is closer to LAST than the one before it.
  lemma Progress(term: int, increment: int, stepScale: nat, lastScale: nat, bound: int)
    requires increment != 0 && stepScale > 0 && lastScale > 0
    ensures ((term + increment * stepScale) * lastScale - bound) * increment >
            (term * lastScale - bound) * increment
  {
    var scales := stepScale * lastScale;
    var square := increment * increment;
    assert scales > 0 && square > 0;
    assert ((term + increment * stepScale) * lastScale - bound) * increment ==
           (term * lastScale - bound) * increment + square * scales;
  }

  twostate lemma ReportImpliesSpec(raw: SeqCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(raw, report) && Emitted(io, report, OnWriteError, exit)
    ensures Spec(raw, io, exit)
  {
  }
}
