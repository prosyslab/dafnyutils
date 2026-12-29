include "../Spec/HeadSpec.dfy"

module HeadProof {
  import BenchIO
  import opened BenchWorld
  import opened Emission
  import opened Sequences
  import opened HeadSchema
  import opened HeadSpec

  // A count that GNU cannot hold is kept as one more than the largest count.
  ghost function Saturated(value: nat): nat
  {
    if value <= MaxCount then value else MaxCount + 1
  }

  lemma DigitCountIs(text: string, count: nat)
    requires count <= |text| && (count < |text| ==> !IsDigit(text[count]))
    requires forall i | 0 <= i < count :: IsDigit(text[i])
    ensures DigitCount(text) == count
  {
    var found := DigitCount(text);
    if found < count {
      assert IsDigit(text[found]);
    } else if count < found {
      assert IsDigit(text[count]);
    }
  }

  lemma PowerPositive(base: nat, exponent: nat)
    requires base >= 1
    ensures Power(base, exponent) >= 1
  {
    if exponent > 0 {
      PowerPositive(base, exponent - 1);
    }
  }

  lemma ClampSaturated(value: nat, multiplier: nat)
    requires multiplier >= 1
    ensures Clamp(Saturated(value) * multiplier) == Clamp(value * multiplier)
  {
    if value > MaxCount {
      assert value * multiplier == value * (multiplier - 1) + value;
      assert (MaxCount + 1) * multiplier == (MaxCount + 1) * (multiplier - 1) + (MaxCount + 1);
    }
  }

  lemma MultiplierPositive(suffix: string)
    requires IsSuffix(suffix)
    ensures Multiplier(suffix) >= 1
  {
    if suffix != "" && suffix != "b" {
      PowerPositive(if suffix[1..] in ["B", "D"] then 1000 else 1024, Exponent(suffix[0]));
    }
  }

  lemma ConcatSplit<T>(pieces: seq<seq<T>>, i: nat)
    requires i <= |pieces|
    ensures Concat(pieces) == Concat(pieces[..i]) + Concat(pieces[i..])
    decreases |pieces|
  {
    if i == |pieces| {
      assert pieces[..i] == pieces;
    } else {
      var last := |pieces| - 1;
      ConcatSplit(pieces[..last], i);
      assert pieces[..last][..i] == pieces[..i];
      assert pieces[i..][..|pieces[i..]| - 1] == pieces[..last][i..];
    }
  }

  twostate lemma ReportImpliesSpec(raw: HeadCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
    ensures Spec(raw, io, exit)
  {
  }
}
