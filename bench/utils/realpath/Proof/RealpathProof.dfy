include "../Spec/RealpathSpec.dfy"

module RealpathProof {
  import BenchIO
  import opened Emission
  import S = RealpathSchema
  import Spec = RealpathSpec

  twostate lemma ReportImpliesSpec(raw: S.RealpathCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires Spec.PreparedSpec(raw, io, report) && Emitted(io, report, Spec.OnWriteError, exit)
    ensures Spec.Spec(raw, io, exit)
  {
  }
}
