include "../Spec/ReadlinkSpec.dfy"

module ReadlinkProof {
  import BenchIO
  import opened Emission
  import S = ReadlinkSchema
  import Spec = ReadlinkSpec

  twostate lemma ReportImpliesSpec(raw: S.ReadlinkCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires Spec.PreparedSpec(raw, io, report) && Emitted(io, report, Spec.OnWriteError, exit)
    ensures Spec.Spec(raw, io, exit)
  {
  }
}
