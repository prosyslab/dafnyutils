include "../Spec/CommSpec.dfy"

module CommProof {
  import BenchIO
  import opened CommSchema
  import opened CommSpec
  import opened Emission

  twostate lemma ReportImpliesSpec(raw: CommCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
    ensures Spec(raw, io, exit)
  {}
}
