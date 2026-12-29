include "CopySpec.dfy"

module CopyProof {
  import BenchIO
  import opened Emission
  import opened CopySpec

  twostate lemma ReportImpliesSpec(io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(io, report) && Emitted(io, report, OnWriteError, exit)
    ensures Spec(io, exit)
  {
  }
}
