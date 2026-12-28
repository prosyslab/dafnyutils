include "../Spec/DirnameSpec.dfy"

module DirnameProof {
  import BenchIO
  import opened Emission
  import opened DirnameSchema
  import opened DirnameSpec

  twostate lemma ReportImpliesSpec(raw: DirnameCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(raw, report) && Emitted(io, report, OnWriteError, exit)
    ensures Spec(raw, io, exit)
  {
  }
}
