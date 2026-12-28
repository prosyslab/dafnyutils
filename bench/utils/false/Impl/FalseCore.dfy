include "../Spec/FalseSpec.dfy"

module FalseCore {
  import BenchIO
  import C = IOContract
  import opened Emission
  import opened FalseSchema
  import opened FalseSpec

  method Prepare(raw: FalseCmdRaw) returns (report: Report)
    ensures PreparedSpec(raw, report)
  {
    if raw.arguments == ["--help"] {
      return Printed(HelpText(), 1);
    }
    if raw.arguments == ["--version"] {
      return Printed(VersionText(), 1);
    }
    return Report([], 1);
  }

  method Print(report: Report, io: BenchIO.IO) returns (exit: int)
    modifies io.stdoutRegion, io.stderrRegion
    ensures Emitted(io, report, OnWriteError, exit)
  {
    var output := Output(report.parts);
    var committed: nat, outErr := 0, 0;
    var reason := "";
    if output != [] {
      var result := io.WriteStdout(output);
      committed, outErr := C.WriteResultCommitted(result), C.ResultErrno(result);
      reason := io.GetCLocaleErrnoText(outErr);
    }
    var errors := ErrorOutput(report.parts, OnWriteError, committed, outErr, reason);
    var errCommitted: nat, errErr := 0, 0;
    if errors != [] {
      var result := io.WriteStderr(errors);
      errCommitted, errErr := C.WriteResultCommitted(result), C.ResultErrno(result);
    }
    exit := if outErr != 0 || errErr != 0 then OnWriteError.exit else report.exit;
    assert StdoutWritten(old(io.stdout()), io.trustedStreams(), io.stdout(), output, committed, outErr);
    assert StderrWritten(old(io.stderr()), io.trustedStreams(), io.stderr(),
                         ErrorOutput(report.parts, OnWriteError, committed, outErr, C.CLocaleErrnoTextResult(outErr)),
                         errCommitted, errErr);
  }

  method RunCore(raw: FalseCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.stdoutRegion, io.stderrRegion
    ensures PreparedSpec(raw, report) && Emitted(io, report, OnWriteError, exit)
  {
    var prepared := Prepare(raw);
    exit := Print(prepared, io);
    report := prepared;
  }
}
