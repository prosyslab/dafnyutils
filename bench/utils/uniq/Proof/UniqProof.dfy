include "../Spec/UniqSpec.dfy"

module UniqProof {
  import BenchIO
  import opened BenchWorld
  import opened Emission
  import opened Sequences
  import opened UniqSchema
  import opened UniqSpec

  lemma TerminatedAppend(lines: seq<Bytes>, line: Bytes)
    ensures Terminated(lines + [line]) == Terminated(lines) + line + "\n"
  {
    var all := lines + [line];
    var pieces: seq<Bytes> := seq(|all|, i requires 0 <= i < |all| => all[i] + "\n");
    var before: seq<Bytes> := seq(|lines|, i requires 0 <= i < |lines| => lines[i] + "\n");
    assert pieces[..|pieces| - 1] == before;
    assert Terminated(all) == Concat(pieces);
    assert Terminated(lines) == Concat(before);
  }

  // A run of blanks and then a run of other bytes, as far as it goes, reach at most one more field end.
  lemma OneMoreField(line: Bytes, from: nat, middle: nat, end: nat)
    requires from <= middle <= end <= |line|
    requires forall p | from <= p < middle :: IsBlank(line[p])
    requires forall p | middle <= p < end :: !IsBlank(line[p])
    requires end == |line| || IsBlank(line[end])
    ensures middle < end ==> FieldEnd(line, end) && |FieldEnds(line, end)| == |FieldEnds(line, from)| + 1
    ensures middle == end ==> |FieldEnds(line, end)| == |FieldEnds(line, from)|
  {
    forall at: nat | from < at <= end && FieldEnd(line, at)
      ensures at == end && middle < end
    {
      assert middle < at;
    }
    if middle < end {
      assert FieldEnd(line, end);
      assert end !in FieldEnds(line, from);
      assert FieldEnds(line, end) == FieldEnds(line, from) + {end};
    } else {
      assert FieldEnds(line, end) == FieldEnds(line, from);
    }
  }

  twostate lemma ReportImpliesSpec(raw: UniqCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
    ensures Spec(raw, io, exit)
  {
  }
}
