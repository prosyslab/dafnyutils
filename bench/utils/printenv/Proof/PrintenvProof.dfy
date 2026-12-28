include "../Spec/PrintenvSpec.dfy"

module PrintenvProof {
  import BenchIO
  import opened Emission
  import opened PrintenvSchema
  import opened PrintenvSpec

  twostate lemma ReportImpliesSpec(raw: PrintenvCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
    ensures Spec(raw, io, exit)
  {
  }
}
