include "../Spec/CatSpec.dfy"

module CatProof {
  import BenchIO
  import opened BenchWorld
  import opened CatSchema
  import opened CatSpec
  import opened Emission
  import opened InputFiles
  import opened Sequences

  lemma ConcatAppend<T>(first: seq<seq<T>>, second: seq<seq<T>>)
    ensures Concat(first + second) == Concat(first) + Concat(second)
  {
    if second == [] {
      assert first + second == first;
    } else {
      var all := first + second;
      assert all[..|all| - 1] == first + second[..|second| - 1];
      ConcatAppend(first, second[..|second| - 1]);
    }
  }

  // The whole data is the data before input `i`, its own data and the data after it.
  lemma DataAround(texts: seq<Bytes>, i: nat)
    requires i < |texts|
    ensures Concat(texts) == Concat(texts[..i]) + texts[i] + Concat(texts[i + 1..])
  {
    assert texts == (texts[..i] + [texts[i]]) + texts[i + 1..];
    assert Concat([texts[i]]) == Concat([texts[i]][..0]) + texts[i] == texts[i];
    ConcatAppend(texts[..i], [texts[i]]);
    ConcatAppend(texts[..i] + [texts[i]], texts[i + 1..]);
  }

  // Without options, every byte is printed as it is.
  lemma PlainBytes(text: Bytes, pieces: seq<Bytes>)
    requires |pieces| == |text| && forall k: nat | k < |text| :: pieces[k] == [text[k]]
    ensures Concat(pieces) == text
  {
    if text != [] {
      PlainBytes(text[..|text| - 1], pieces[..|pieces| - 1]);
    }
  }

  ghost function NumberedBefore(cmd: CatCmdRaw, data: Bytes, p: nat): set<nat>
    requires p <= |data|
  {
    set q: nat | q < p && Numbered(cmd, data, q)
  }

  lemma NumberedBeforeNext(cmd: CatCmdRaw, data: Bytes, p: nat)
    requires p < |data|
    ensures |NumberedBefore(cmd, data, p + 1)| ==
            |NumberedBefore(cmd, data, p)| + if Numbered(cmd, data, p) then 1 else 0
    ensures Numbered(cmd, data, p) ==>
              |set q: nat | q <= p && Numbered(cmd, data, q)| == |NumberedBefore(cmd, data, p)| + 1
  {
    var before := NumberedBefore(cmd, data, p);
    assert NumberedBefore(cmd, data, p + 1) == if Numbered(cmd, data, p) then before + {p} else before;
    assert (set q: nat | q <= p && Numbered(cmd, data, q)) == NumberedBefore(cmd, data, p + 1);
  }

  // Printing the whole data at once gives the pieces that nothing follows.
  lemma AlonePieces(cmd: CatCmdRaw, data: Bytes, pieces: seq<Bytes>)
    requires |pieces| == |data| && forall k: nat | k < |data| :: pieces[k] == PrintedByte(cmd, data, k)
    ensures pieces == PiecesAlone(cmd, data)
  {
    var alone := PiecesAlone(cmd, data);
    assert |alone| == |pieces|;
    forall k | 0 <= k < |pieces|
      ensures pieces[k] == alone[k]
    {
    }
  }

  // What the inputs have delivered after one more of them.
  lemma MoreTaken(inputs: seq<Input>, outcomes: seq<Outcome>, outcome: Outcome)
    requires |outcomes| < |inputs|
    ensures Concat(Delivered(outcomes + [outcome])) == Concat(Delivered(outcomes)) + DataOf(outcome)
    ensures Concat(FromStdin(inputs, Delivered(outcomes + [outcome]))) ==
            Concat(FromStdin(inputs, Delivered(outcomes))) + if inputs[|outcomes|].Stdin? then DataOf(outcome) else []
  {
    var texts := Delivered(outcomes);
    var more := Delivered(outcomes + [outcome]);
    assert more == texts + [DataOf(outcome)];
    assert more[..|texts|] == texts;
    assert FromStdin(inputs, more)[..|texts|] == FromStdin(inputs, texts);
  }

  twostate lemma ReportImpliesSpec(raw: CatCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
    ensures Spec(raw, io, exit)
  {
  }
}
