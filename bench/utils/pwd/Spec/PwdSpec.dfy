include "PwdSchema.dfy"
include "PwdRuntimeModel.dfy"
include "PwdLogicalSpec.dfy"
include "PwdPhysicalSpec.dfy"
include "../../../core/Emission.dfy"

module PwdSpec {
  import BenchIO
  import Utf8 = Utf8Semantics
  import Model = PwdRuntimeModel
  import Recovery = PwdRecoverySpec
  import Logical = PwdLogicalSpec
  import Physical = PwdPhysicalSpec
  import opened BenchWorld
  import opened Emission
  import opened PwdSchema

  function HelpText(): Bytes
  {
    "Usage: pwd [OPTION]...\n"
    + "Print the full filename of the current working directory.\n"
    + "\n"
    + "  -L, --logical\n"
    + "         use PWD from environment, even if it contains symlinks\n"
    + "  -P, --physical\n"
    + "         resolve all symlinks\n"
    + "      --help\n"
    + "         display this help and exit\n"
    + "      --version\n"
    + "         output version information and exit\n"
    + "\n"
    + "If no option is specified, -P is assumed.\n"
    + "\n"
    + "Your shell may have its own version of pwd, which usually supersedes\n"
    + "the version described here.  Please refer to your shell's documentation\n"
    + "for details about the options it supports.\n"
    + "\n"
    + "Report bugs to: bug-coreutils@gnu.org\n"
    + "GNU coreutils home page: <https://www.gnu.org/software/coreutils/>\n"
    + "General help using GNU software: <https://www.gnu.org/gethelp/>\n"
    + "Report any translation bugs to <https://translationproject.org/team/>\n"
    + "Full documentation <https://www.gnu.org/software/coreutils/pwd>\n"
    + "or available locally via: info '(coreutils) pwd invocation'\n"
  }

  function VersionText(): Bytes
  {
    "pwd (GNU coreutils) 9.10.13-2cf49\n"
    + "Copyright (C) 2026 Free Software Foundation, Inc.\n"
    + "License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.\n"
    + "This is free software: you are free to change and redistribute it.\n"
    + "There is NO WARRANTY, to the extent permitted by law.\n"
    + "\n"
    + "Written by Jim Meyering.\n"
  }

  const IgnoringText: Bytes := "pwd: ignoring non-option arguments\n"

  const OnWriteError := OutputFailure("pwd: write error", 1, AtExit)

  // The last of -L and -P decides. Without either, POSIXLY_CORRECT selects -L.
  predicate UsesLogical(paths: PathChoice, env: map<string, string>)
  {
    paths.ChoseLogical? || (paths.NoChoice? && "POSIXLY_CORRECT" in env)
  }

  datatype DirectoryEvidence = DirectoryEvidence(
    ghost logicalSelected: bool, ghost logicalAfter: Recovery.RuntimeState,
    ghost logical: Logical.SelectionEvidence, ghost physical: seq<Physical.PhysicalEvidence>)

  // With -L the value of PWD is printed if it is an absolute name of the working directory without "." and
  // "..". Otherwise, and with -P, the directory is the physical one.
  ghost predicate DirectorySelectionFields(
    paths: PathChoice, env: map<string, string>, inputs: Recovery.RuntimeInputs, before: Recovery.RuntimeState,
    after: Recovery.RuntimeState, outcome: Recovery.DirectoryOutcome, evidence: DirectoryEvidence)
  {
    Recovery.DirectoryOutcomeFields(outcome) &&
    (if UsesLogical(paths, env) && "PWD" in env then
       Logical.NativeSelectionFields(inputs, before, evidence.logicalAfter, env["PWD"],
                                     evidence.logicalSelected, evidence.logical)
     else !evidence.logicalSelected && evidence.logicalAfter == before &&
          evidence.logical.statuses == [] && evidence.logical.calls == []) &&
    if evidence.logicalSelected then
      "PWD" in env && outcome == Recovery.DirectoryRecovered(env["PWD"]) &&
      after == evidence.logicalAfter && evidence.physical == []
    else
      |evidence.physical| == 1 &&
      Physical.PhysicalSelectionFields(inputs, evidence.logicalAfter, after, outcome, evidence.physical[0])
  }

  ghost function RunReport(operands: seq<string>, outcome: Recovery.DirectoryOutcome): Report
    requires Recovery.DirectoryOutcomeFields(outcome)
  {
    var warning := if operands == [] then [] else [Diag(IgnoringText)];
    match outcome
    case DirectoryRecovered(directory) => Report(warning + [Out(Utf8.Encode(directory) + "\n")], 0)
    case DirectoryFailed(failure) => Report(warning + [Diag(Recovery.RecoveryDiagnosticSpec(failure))], 1)
  }

  twostate predicate PreparedSpec(raw: PwdCmdRaw, io: BenchIO.IO, report: Report)
    reads io.fsRegion, io.directoryStateRegion, io.dirHandlesRegion, io.statusObservationsRegion,
          io.envRegion, io.trustedNativeFailuresRegion
  {
    match raw.mode
    case ModeHelp => Model.State(io) == old(Model.State(io)) && report == Printed(HelpText(), 0)
    case ModeVersion => Model.State(io) == old(Model.State(io)) && report == Printed(VersionText(), 0)
    case ModeRun =>
      exists outcome: Recovery.DirectoryOutcome, evidence: DirectoryEvidence ::
        DirectorySelectionFields(raw.paths, old(io.env()), old(Model.Inputs(io)), old(Model.State(io)),
                                 Model.State(io), outcome, evidence) &&
        report == RunReport(raw.operands, outcome)
  }

  twostate predicate Spec(raw: PwdCmdRaw, io: BenchIO.IO, exit: int)
    reads io.fsRegion, io.directoryStateRegion, io.dirHandlesRegion, io.statusObservationsRegion,
          io.envRegion, io.trustedNativeFailuresRegion, io.stdoutRegion, io.stderrRegion
  {
    Model.Inputs(io) == old(Model.Inputs(io)) &&
    exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  }
}
