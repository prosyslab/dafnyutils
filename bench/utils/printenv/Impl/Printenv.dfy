include "../../../core/CliSupport.dfy"
include "../Spec/PrintenvSpec.dfy"
include "PrintenvCore.dfy"
include "../Proof/PrintenvProof.dfy"

module Printenv {
  import BenchIO
  import PP = PrintenvProof
  import CliTypes
  import BenchItem
  import PrintenvSchema
  import Core = PrintenvCore
  import PS = PrintenvSpec

  class {:termination false} PrintenvBenchmarkItem extends BenchItem.BenchmarkItemTwostate<PrintenvSchema.PrintenvCmdRaw> {
    constructor()
    {
    }

    method Name() returns (name: string)
    {
      name := "printenv";
    }

    method Schema() returns (schema: CliTypes.CliSchema)
    {
      schema := PrintenvSchema.Schema();
    }

    method ParseConfig() returns (cfg: CliTypes.ParseConfig)
    {
      cfg := CliTypes.ParseConfig(CliTypes.POSIX_StopAtFirst);
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: PrintenvSchema.PrintenvCmdRaw)
    {
      raw := PrintenvSchema.Decode(parsed);
    }

    method FailureExit() returns (exit: int)
    {
      exit := PS.FailureExit;
    }

    method RunCore(raw: PrintenvSchema.PrintenvCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.stdoutRegion, io.stderrRegion
      ensures PS.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      PP.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
