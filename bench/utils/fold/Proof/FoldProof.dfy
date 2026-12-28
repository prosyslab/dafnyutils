include "../Spec/FoldSpec.dfy"

module FoldProof {
  import BenchIO
  import opened BenchWorld
  import opened Emission
  import opened Sequences
  import opened FoldSchema
  import opened FoldSpec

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

  lemma FoldedStep(screens: seq<Bytes>, screen: Bytes)
    ensures Folded(screens + [screen]) ==
            Concat(seq(|screens|, i requires 0 <= i < |screens| => Broken(screens[i]))) + screen
    ensures Concat(seq(|screens| + 1, i requires 0 <= i < |screens| + 1 => Broken((screens + [screen])[i]))) ==
            Concat(seq(|screens|, i requires 0 <= i < |screens| => Broken(screens[i]))) + Broken(screen)
  {
    var next := screens + [screen];
    var old_ := seq(|screens|, i requires 0 <= i < |screens| => Broken(screens[i]));
    assert seq(|screens|, i requires 0 <= i < |screens| => Broken(next[i])) == old_;
    assert seq(|screens| + 1, i requires 0 <= i < |screens| + 1 => Broken(next[i])) == old_ + [Broken(screen)];
    assert (old_ + [Broken(screen)])[..|screens|] == old_;
  }

  twostate lemma ReportImpliesSpec(raw: FoldCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
    ensures Spec(raw, io, exit)
  {
  }
}
