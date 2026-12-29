include "../../../core/CliSupport.dfy"
include "../Spec/RmSpec.dfy"
include "RmCore.dfy"
include "../Proof/RmProof.dfy"

module Rm {
  export
    provides BenchIO, BenchItem, CliTypes, S, Core, Spec, Proof, RmBenchmarkItem._ctor, RmBenchmarkItem.Name
    provides RmBenchmarkItem.Schema, RmBenchmarkItem.Decode, RmBenchmarkItem.EndsEarly
    provides RmBenchmarkItem.PlanParseFailure, RmBenchmarkItem.PlanArgv, RmBenchmarkItem.RunCore
    reveals RmBenchmarkItem

  import BenchIO
  import BenchItem
  import CliTypes
  import S = RmSchema
  import Core = RmCore
  import Spec = RmSpec
  import Proof = RmProof

  class RmBenchmarkItem extends BenchItem.BenchmarkItemTwostate<S.RmCmdRaw> {
    constructor() {}

    method Name() returns (name: string) {
      name := "rm";
    }

    method Schema() returns (schema: CliTypes.CliSchema) {
      schema := S.Schema();
    }

    method Decode(parsed: CliTypes.ParsedArgs) returns (raw: S.RmCmdRaw) {
      raw := S.Decode(parsed);
    }

    // GNU rejects these values while it reads the options.
    method EndsEarly(raw: S.RmCmdRaw) returns (ends: bool)
    {
      ends := raw.mode.ModeInvalidInteractive? || raw.mode.ModeInvalidPreserve? ||
              raw.mode.ModeAbbreviatedNoPreserve?;
    }

    // A command-line error is reported by RunCore, because GNU looks at the files before it prints.
    method PlanParseFailure(result: CliTypes.ParseResult) returns (plan: CliTypes.CliPlan<S.RmCmdRaw>)
      requires result.errors != []
      decreases *
    {
      var raw := Decode(result.parsed);
      var ends := EndsEarly(raw);
      plan := CliTypes.CliRun(if ends then raw else raw.(mode := S.ModeUsageError(result.errors[0].error, [])));
    }

    method PlanArgv(argv: seq<string>, posixlyCorrect: bool) returns (plan: CliTypes.CliPlan<S.RmCmdRaw>)
      decreases *
    {
      plan := PlanOptions(argv, posixlyCorrect);
      if plan.CliRun? && plan.raw.mode.ModeUsageError? && argv != [] {
        plan := CliTypes.CliRun(plan.raw.(mode := S.ModeUsageError(plan.raw.mode.error, argv[1..])));
      }
    }

    method RunCore(raw: S.RmCmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.fsRegion, io.dirHandlesRegion, io.statusObservationsRegion, io.stdoutRegion, io.stderrRegion
      ensures Spec.Spec(raw, io, exit)
    {
      ghost var report;
      exit, report := Core.RunCore(raw, io);
      Proof.ReportImpliesSpec(raw, io, report, exit);
    }
  }
}
