include "../../../core/CliSupport.dfy"
include "../../../core/CliTypes.dfy"
include "../Proof/PrintenvProof.dfy"
include "../Spec/PrintenvSchema.dfy"
include "../Spec/PrintenvSpec.dfy"
include "PrintenvCore.dfy"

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
      exit := PS.FailureExit();
    }

    method RunCore(raw: PrintenvSchema.PrintenvCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.stdoutRegion, io.stderrRegion
      ensures PS.Spec(raw, io, exit)
    {
      exit := Core.RunCore(raw, io);
      PP.CoreSummaryImpliesSpec(raw, io, exit);
    }
  }
}
