include "../Spec/LognameSpec.dfy"

module LognameProof {
  import BenchIO
  import opened Emission
  import opened LognameSchema
  import opened LognameSpec

  twostate lemma ReportImpliesSpec(raw: LognameCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(raw, old(io.props()), report) && Emitted(io, report, OnWriteError, exit)
    ensures Spec(raw, io, exit)
  {
  }
}
