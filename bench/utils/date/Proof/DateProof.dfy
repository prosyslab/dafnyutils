include "../Spec/DateSpec.dfy"

module DateProof {
  import BenchIO
  import opened Emission
  import opened DateSchema
  import opened DateSpec

  twostate lemma ReportImpliesSpec(raw: DateCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(raw, io, report)
    requires Emitted(io, report, OnWriteError, exit)
    ensures Spec(raw, io, exit)
  {
  }
}
