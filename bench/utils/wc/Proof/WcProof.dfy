include "../Spec/WcSpec.dfy"

module WcProof {
  import BenchIO
  import opened BenchWorld
  import opened Emission
  import opened WcSchema
  import opened WcSpec

  ghost function NewlinesBefore(data: Bytes, end: nat): set<nat>
    requires end <= |data|
  {
    set p: nat | p < end && data[p] == '\n'
  }

  ghost function WordStartsBefore(data: Bytes, posix: bool, end: nat): set<nat>
    requires end <= |data|
  {
    set p: nat | p < end && WordStart(data, posix, p)
  }

  lemma CountNext(data: Bytes, posix: bool, p: nat)
    requires p < |data|
    ensures |NewlinesBefore(data, p + 1)| == |NewlinesBefore(data, p)| + if data[p] == '\n' then 1 else 0
    ensures |WordStartsBefore(data, posix, p + 1)| ==
            |WordStartsBefore(data, posix, p)| + if WordStart(data, posix, p) then 1 else 0
  {
    var lines, words := NewlinesBefore(data, p), WordStartsBefore(data, posix, p);
    assert NewlinesBefore(data, p + 1) == if data[p] == '\n' then lines + {p} else lines;
    assert WordStartsBefore(data, posix, p + 1) == if WordStart(data, posix, p) then words + {p} else words;
  }

  lemma SumNext(values: seq<nat>, next: nat)
    ensures Sum(values + [next]) == Sum(values) + next
  {
    assert (values + [next])[..|values|] == values;
  }

  twostate lemma ReportImpliesSpec(raw: WcCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError(raw), exit)
    ensures Spec(raw, io, exit)
  {
  }
}
