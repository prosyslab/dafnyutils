include "../Spec/NlSpec.dfy"

module NlProof {
  import BenchIO
  import opened BenchWorld
  import opened NlSchema
  import opened NlSpec
  import opened Emission
  import opened Sequences

  lemma ConcatSnoc<T>(pieces: seq<seq<T>>, last: seq<T>)
    ensures Concat(pieces + [last]) == Concat(pieces) + last
  {
    assert (pieces + [last])[..|pieces|] == pieces;
  }

  lemma TerminatedSnoc(lines: seq<Bytes>, line: Bytes)
    ensures Concat(Terminated(lines + [line])) == Concat(Terminated(lines)) + line + ['\n']
  {
    assert Terminated(lines + [line]) == Terminated(lines) + [line + ['\n']];
    ConcatSnoc(Terminated(lines), line + ['\n']);
  }

  // A numbered line moves the next number by one.
  lemma NextNumberSnoc(raw: NlCmdRaw, earlier: seq<Bytes>, line: Bytes)
    ensures NextNumber(raw, earlier + [line]) == NextNumber(raw, earlier) + if NumbersLine(raw, line) then 1 else 0
  {
    var all := earlier + [line];
    var before := set j: nat | j < |earlier| && NumbersLine(raw, earlier[j]);
    var after := set j: nat | j < |all| && NumbersLine(raw, all[j]);
    var last: set<nat> := if NumbersLine(raw, line) then {|earlier|} else {};
    assert forall j: nat | j < |earlier| :: all[j] == earlier[j];
    assert after == before + last;
    assert before !! last;
  }

  lemma NextNumberEmpty(raw: NlCmdRaw)
    ensures NextNumber(raw, []) == 1
  {
    var none: seq<Bytes> := [];
    assert (set j: nat | j < |none| && NumbersLine(raw, none[j])) == {};
  }

  twostate lemma ReportImpliesSpec(raw: NlCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
    ensures Spec(raw, io, exit)
  {
  }
}
