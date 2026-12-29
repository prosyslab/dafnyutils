include "../../../core/CliSupport.dfy"
include "../Spec/DateSpec.dfy"
include "DateCore.dfy"
include "../Proof/DateProof.dfy"

module Date {
  export
    provides BenchIO, BenchItem, CliTypes, S, Core, Spec, Proof, DateBenchmarkItem._ctor, DateBenchmarkItem.Name
    provides DateBenchmarkItem.Schema, DateBenchmarkItem.Decode, DateBenchmarkItem.EndsEarly
    provides DateBenchmarkItem.RunCore
    reveals DateBenchmarkItem

  import BenchIO
  import BenchItem
  import CliTypes
  import S = DateSchema
  import Core = DateCore
  import Spec = DateSpec
  import Proof = DateProof

  class DateBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.DateCmdRaw> {
    constructor() {}

    method Name() returns (name: string)
    {
      name := "date";
    }

    method Schema() returns (schema: CliTypes.CliSchema)
    {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.DateCmdRaw)
    {
      raw := S.Decode(parsed);
    }

    // A refused argument of -I or --rfc-3339 ends the run while the options are read.
    method EndsEarly(raw: S.DateCmdRaw) returns (ends: bool)
    {
      var refused := Core.ScanShortcuts(raw.shortcuts);
      ends := refused < |raw.shortcuts|;
    }

    method RunCore(raw: S.DateCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.nowRegion, io.statusObservationsRegion, io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
