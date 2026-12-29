include "../Spec/LnSpec.dfy"

module LnProof {
  import BenchIO
  import opened Emission
  import opened LnSchema
  import opened LnSpec

  twostate lemma ReportImpliesSpec(raw: LnCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
    ensures Spec(raw, io, exit)
  {
  }
}
