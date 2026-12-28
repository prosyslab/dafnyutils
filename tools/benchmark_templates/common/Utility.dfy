include "{{CORE_PREFIX}}CliSupport.dfy"
include "{{SPEC_PREFIX}}{{CLASS_NAME}}Spec.dfy"
include "{{IMPL_PREFIX}}{{CLASS_NAME}}Core.dfy"
include "{{PROOF_PREFIX}}{{CLASS_NAME}}Proof.dfy"

module {{CLASS_NAME}} {
  import BenchIO
  import BenchItem
  import CliTypes
  import S = {{CLASS_NAME}}Schema
  import Core = {{CLASS_NAME}}Core
  import Spec = {{CLASS_NAME}}Spec
  import Proof = {{CLASS_NAME}}Proof

  class {{CLASS_NAME}}BenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.{{CLASS_NAME}}CmdRaw> {
    constructor() {}

    method Name() returns (name: string) {
      name := "{{TASK_ID}}";
    }

    method Schema() returns (schema: CliTypes.CliSchema) {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.{{CLASS_NAME}}CmdRaw) {
      raw := S.Decode(parsed);
    }

    method RunCore(raw: S.{{CLASS_NAME}}CmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.stdinRegion, io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
