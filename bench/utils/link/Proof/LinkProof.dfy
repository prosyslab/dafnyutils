include "../Spec/LinkSpec.dfy"

module LinkProof {
  import BenchIO
  import opened Emission
  import opened LinkSchema
  import opened LinkSpec

  twostate lemma ReportImpliesSpec(raw: LinkCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
    ensures Spec(raw, io, exit)
  {
  }
}
