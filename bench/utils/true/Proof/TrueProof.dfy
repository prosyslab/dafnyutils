include "../Spec/TrueSpec.dfy"

module TrueProof {
  import BenchIO
  import opened Emission
  import opened TrueSchema
  import opened TrueSpec

  twostate lemma ReportImpliesSpec(raw: TrueCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(raw, report) && Emitted(io, report, OnWriteError, exit)
    ensures Spec(raw, io, exit)
  {
  }
}
