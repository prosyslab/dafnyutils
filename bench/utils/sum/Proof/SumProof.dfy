include "../Spec/SumSpec.dfy"

module SumProof {
  import BenchIO
  import opened Emission
  import opened SumSchema
  import opened SumSpec

  twostate lemma ReportImpliesSpec(raw: SumCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
    ensures Spec(raw, io, exit)
  {
  }
}
