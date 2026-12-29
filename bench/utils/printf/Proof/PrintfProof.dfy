include "../Spec/PrintfSpec.dfy"

module PrintfProof {
  import BenchIO
  import opened BenchWorld
  import opened Emission
  import opened PrintfSchema
  import opened PrintfSpec

  // A longest run ends where any run that nothing of `chars` follows ends.
  lemma RunEnd(data: Bytes, from: int, end: int, other: int, chars: Bytes)
    requires Run(data, from, end, chars)
    requires Span(data, from, other, chars) && (other < |data| ==> data[other] !in chars)
    ensures other == end
  {
    if other < end {
      assert data[other] in chars;
    } else if end < other {
      assert data[end] in chars;
    }
  }

  twostate lemma ReportImpliesSpec(raw: PrintfCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(raw, report) && Emitted(io, report, OnWriteError, exit)
    ensures Spec(raw, io, exit)
  {
  }
}
