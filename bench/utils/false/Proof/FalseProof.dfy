include "../Spec/FalseSpec.dfy"

module FalseProof {
  import BenchIO
  import opened Emission
  import opened FalseSchema
  import opened FalseSpec

  twostate lemma ReportImpliesSpec(raw: FalseCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(raw, report) && Emitted(io, report, OnWriteError, exit)
    ensures Spec(raw, io, exit)
  {
  }
}
