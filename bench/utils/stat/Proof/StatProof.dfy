include "../Spec/StatSpec.dfy"

module StatProof {
  import BenchIO
  import opened Emission
  import opened StatSchema
  import opened StatSpec

  twostate lemma ReportImpliesSpec(raw: StatCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
    ensures Spec(raw, io, exit)
  {
  }
}
