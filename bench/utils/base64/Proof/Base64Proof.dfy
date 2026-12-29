include "../Spec/Base64Spec.dfy"

module Base64Proof {
  import BenchIO
  import opened BenchWorld
  import opened Emission
  import opened Sequences
  import opened Base64Schema
  import opened Base64Spec

  // One more piece at the end of a concatenation.
  lemma ConcatAdd(pieces: seq<Bytes>, piece: Bytes)
    ensures Concat(pieces + [piece]) == Concat(pieces) + piece
  {
    assert (pieces + [piece])[..|pieces|] == pieces;
  }

  lemma ValueNext(text: string, i: nat)
    requires i < |text|
    ensures Value(text[..i + 1]) ==
            if IsDigit(text[i]) then Value(text[..i]) * 10 + (text[i] as int - '0' as int) else Value(text[..i])
  {
    assert text[..i + 1][..i] == text[..i];
  }

  twostate lemma ReportImpliesSpec(raw: Base64CmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
    ensures Spec(raw, io, exit)
  {
  }
}
