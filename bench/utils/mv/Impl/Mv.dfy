include "../../../core/CliSupport.dfy"
include "../../../core/CliTypes.dfy"
include "../Spec/MvSchema.dfy"
include "MvCore.dfy"
include "../Proof/MvProof.dfy"
include "../Spec/MvSpec.dfy"

module Mv {
  import BenchIO
  import MP = MvProof
  import CliTypes
  import BenchItem
  import MvSchema
  import Core = MvCore
  import MS = MvSpec

  class {:termination false} MvBenchmarkItem extends BenchItem.BenchmarkItemTwostate<MvSchema.MvCmdRaw> {
    constructor()
    {
    }

    method Name() returns (name: string)
    {
      name := "mv";
    }

    method Schema() returns (schema: CliTypes.CliSchema)
    {
      schema := MvSchema.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: MvSchema.MvCmdRaw)
    {
      raw := MvSchema.Decode(parsed);
    }

    // GNU stops at a second -t and at a wrong value of --update while it reads the options.
    method EndsEarly(raw: MvSchema.MvCmdRaw) returns (ends: bool)
    {
      ends := raw.mode.ModeInvalidUpdate? || raw.mode.ModeSecondTarget?;
    }

    // mv tries the rename before it reads the variables of backups.
    method VariablesReadLate() returns (names: seq<string>)
    {
      names := ["VERSION_CONTROL", "SIMPLE_BACKUP_SUFFIX"];
    }

    method RunCore(raw: MvSchema.MvCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.fsRegion, io.dirHandlesRegion, io.statusObservationsRegion, io.stdoutRegion, io.stderrRegion
      ensures MS.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      MP.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
