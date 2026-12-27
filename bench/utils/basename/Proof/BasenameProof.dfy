include "../Spec/BasenameSpec.dfy"

module BasenameProof {
  import BenchIO
  import opened BasenameSchema
  import opened BasenameSpec
  import opened Emission

  twostate lemma ReportImpliesSpec(raw: BasenameCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(raw, report) && Emitted(io, report, OnWriteError, exit)
    ensures Spec(raw, io, exit)
  {
  }
}
