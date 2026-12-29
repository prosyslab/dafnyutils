include "CopyCore.dfy"
include "CopyProof.dfy"

module Copy {
  import BenchIO
  import CopySpec
  import CopyCore
  import CopyProof

  method RunCore(io: BenchIO.IO) returns (exit: int)
    modifies io.stdinRegion, io.stdoutRegion, io.stderrRegion
    ensures CopySpec.Spec(io, exit)
  {
    ghost var report;
    exit, report := CopyCore.RunCore(io);
    CopyProof.ReportImpliesSpec(io, report, exit);
  }
}
