include "../../bench/core/Emission.dfy"

module CopySpec {
  import BenchIO
  import BenchWorld
  import C = IOContract
  import opened Emission

  // The line for a failed write, which gets the reason, and the exit status then.
  const OnWriteError := OutputFailure("copy: write error", 1, AtExit)

  // The run prints the bytes that the read gave, also after a failed read, which makes the status 1.
  twostate predicate PreparedSpec(io: BenchIO.IO, report: Report)
    reads io.stdinRegion
  {
    exists data: BenchWorld.Bytes, readErr: int ::
      C.ReadStdinSpec(old(io.stdin()), old(io.trustedStreams()), io.stdin(), data, readErr) &&
      report == Printed(data, if readErr == 0 then 0 else 1)
  }

  twostate predicate Spec(io: BenchIO.IO, exit: int)
    reads io.stdinRegion, io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(io, report) && Emitted(io, report, OnWriteError, exit)
  }
}
