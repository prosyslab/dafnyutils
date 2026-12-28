include "{{SPEC_PREFIX}}{{CLASS_NAME}}Schema.dfy"
include "{{CORE_PREFIX}}Emission.dfy"

module {{CLASS_NAME}}Spec {
  import BenchIO
  import opened BenchWorld
  import opened Emission
  import opened {{CLASS_NAME}}Schema

  // TODO: check when the utility notices a failed write and which status it returns then.
  const OnWriteError := OutputFailure("{{TASK_ID}}: write error", 1, AtExit)

  // TODO: relate the command and the system state to the text that the run prints and to its exit status.
  // These stream frames are a starting point; use the task's exact IO regions.
  twostate predicate PreparedSpec(raw: {{CLASS_NAME}}CmdRaw, io: BenchIO.IO, report: Report)
    reads io.stdinRegion
  {
    false
  }

  twostate predicate Spec(raw: {{CLASS_NAME}}CmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdinRegion, io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  }
}
