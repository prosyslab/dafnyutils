include "../Spec/UnlinkSpec.dfy"

module UnlinkProof {
  import BenchIO
  import opened Emission
  import opened UnlinkSchema
  import opened UnlinkSpec

  twostate lemma ReportImpliesSpec(raw: UnlinkCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
    ensures Spec(raw, io, exit)
  {
  }
}
