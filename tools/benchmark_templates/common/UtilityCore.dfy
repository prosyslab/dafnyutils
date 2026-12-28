include "{{SPEC_PREFIX}}{{CLASS_NAME}}Spec.dfy"

module {{CLASS_NAME}}Core {
  import BenchIO
  import opened Emission
  import opened {{CLASS_NAME}}Schema
  import opened {{CLASS_NAME}}Spec

  // Computes what the run prints. Only this method reads or changes the system state.
  method Prepare(raw: {{CLASS_NAME}}CmdRaw, io: BenchIO.IO) returns (report: Report)
    modifies io.stdinRegion
    ensures PreparedSpec(raw, io, report)
  {
    // TODO: implement the specified behavior.
    assert false;
    report := Report([], 1);
  }

  method Print(report: Report, io: BenchIO.IO) returns (exit: int)
    modifies io.stdoutRegion, io.stderrRegion
    ensures Emitted(io, report, OnWriteError, exit)
  {
    // TODO: write the report and handle failed writes.
    assert false;
    exit := 1;
  }

  method RunCore(raw: {{CLASS_NAME}}CmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.stdinRegion, io.stdoutRegion, io.stderrRegion
    ensures PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  {
    var prepared := Prepare(raw, io);
    exit := Print(prepared, io);
    report := prepared;
  }
}
