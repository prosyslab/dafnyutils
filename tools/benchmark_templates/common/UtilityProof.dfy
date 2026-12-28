include "{{SPEC_PREFIX}}{{CLASS_NAME}}Spec.dfy"

module {{CLASS_NAME}}Proof {
  import BenchIO
  import opened Emission
  import opened {{CLASS_NAME}}Schema
  import opened {{CLASS_NAME}}Spec

  // TODO: add the lemmas that Core needs for PreparedSpec.
  twostate lemma ReportImpliesSpec(raw: {{CLASS_NAME}}CmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
    ensures Spec(raw, io, exit)
  {
  }
}
