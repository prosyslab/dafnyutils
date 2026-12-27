include "{{SPEC_PREFIX}}{{CLASS_NAME}}Schema.dfy"
include "{{CORE_PREFIX}}IO.dfy"

module {{CLASS_NAME}}Spec {
  import BenchIO
  import Schema = {{CLASS_NAME}}Schema

  // TODO: define the declarative observable specification.
  // These stream frames are a starting point; use the task's exact IO regions.
  twostate predicate Spec(raw: Schema.{{CLASS_NAME}}CmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdinRegion, io.stdoutRegion, io.stderrRegion
  {
    false
  }
}
