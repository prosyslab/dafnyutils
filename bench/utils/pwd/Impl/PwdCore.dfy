include "../Spec/PwdSpec.dfy"
include "PwdLogicalCore.dfy"
include "PwdRecoveryCore.dfy"
include "../Proof/PwdRecoveryTraceProof.dfy"

module PwdCore {
  import BenchIO
  import C = IOContract
  import Utf8 = Utf8Semantics
  import Model = PwdRuntimeModel
  import Recovery = PwdRecoverySpec
  import RecoveryCore = PwdRecoveryCore
  import Logical = PwdLogicalSpec
  import LogicalCore = PwdLogicalCore
  import Physical = PwdPhysicalSpec
  import opened BenchWorld
  import opened Emission
  import opened PwdSchema
  import opened PwdSpec

  method SelectDirectory(paths: PathChoice, io: BenchIO.IO)
    returns (outcome: Recovery.DirectoryOutcome, ghost evidence: DirectoryEvidence)
    modifies io.directoryStateRegion, io.fsRegion, io.statusObservationsRegion
    ensures Model.Inputs(io) == old(Model.Inputs(io))
    ensures Recovery.DirectoryOutcomeFields(outcome)
    ensures DirectorySelectionFields(paths, old(io.env()), old(Model.Inputs(io)),
                                     old(Model.State(io)), Model.State(io), outcome, evidence)
  {
    // The observation relations are passed on folded.
    hide Physical.PhysicalSelectionFields;
    hide Logical.NativeSelectionFields;
    ghost var inputs := Model.Inputs(io);
    ghost var before := Model.State(io);
    ghost var env := io.env();
    ghost var logicalEvidence := Logical.SelectionEvidence([], []);
    var selected := false;
    var logicalDirectory := "";
    var logical := paths.ChoseLogical?;
    if paths.NoChoice? {
      var posix := io.GetEnv("POSIXLY_CORRECT");
      logical := posix.Ok?;
    }
    assert logical == UsesLogical(paths, env);
    if logical {
      var pwd := io.GetEnv("PWD");
      if pwd.Ok? {
        selected, logicalEvidence := LogicalCore.SelectLogical(pwd.v, io);
        logicalDirectory := pwd.v;
      }
    }
    ghost var logicalAfter := Model.State(io);
    if selected {
      outcome := Recovery.DirectoryRecovered(logicalDirectory);
      evidence := DirectoryEvidence(true, logicalAfter, logicalEvidence, []);
      assert Recovery.DirectoryOutcomeFields(outcome) by {
        reveal Logical.NativeSelectionFields(), Recovery.LogicalSelectionFields(), Recovery.LogicalTextFields();
      }
    } else {
      outcome := RecoveryCore.PhysicalDirectory(io);
      ghost var physical :| Physical.PhysicalSelectionFields(inputs, logicalAfter, Model.State(io), outcome, physical);
      evidence := DirectoryEvidence(false, logicalAfter, logicalEvidence, [physical]);
    }
    assert DirectorySelectionFields(paths, env, inputs, before, Model.State(io), outcome, evidence);
  }

  method Prepare(raw: PwdCmdRaw, io: BenchIO.IO) returns (report: Report)
    modifies io.directoryStateRegion, io.fsRegion, io.statusObservationsRegion
    ensures Model.Inputs(io) == old(Model.Inputs(io))
    ensures PreparedSpec(raw, io, report)
  {
    match raw.mode
    case ModeHelp => return Printed(HelpText(), 0);
    case ModeVersion => return Printed(VersionText(), 0);
    case ModeRun =>
      var outcome, evidence := SelectDirectory(raw.paths, io);
      var warning := if raw.operands == [] then [] else [Diag(IgnoringText)];
      if outcome.DirectoryRecovered? {
        report := Report(warning + [Out(Utf8.Encode(outcome.directory) + "\n")], 0);
      } else {
        var diagnostic := RecoveryCore.FormatRecoveryFailure(outcome.failure, io);
        report := Report(warning + [Diag(diagnostic)], 1);
      }
      assert report == RunReport(raw.operands, outcome);
  }

  method Print(report: Report, io: BenchIO.IO) returns (exit: int)
    modifies io.stdoutRegion, io.stderrRegion
    ensures Emitted(io, report, OnWriteError, exit)
  {
    var output := Output(report.parts);
    var committed: nat, outErr := 0, 0;
    var reason := "";
    if output != [] {
      var result := io.WriteStdout(output);
      committed, outErr := C.WriteResultCommitted(result), C.ResultErrno(result);
      reason := io.GetCLocaleErrnoText(outErr);
    }
    var errors := ErrorOutput(report.parts, OnWriteError, committed, outErr, reason);
    var errCommitted: nat, errErr := 0, 0;
    if errors != [] {
      var result := io.WriteStderr(errors);
      errCommitted, errErr := C.WriteResultCommitted(result), C.ResultErrno(result);
    }
    exit := if outErr != 0 || errErr != 0 then OnWriteError.exit else report.exit;
    assert StdoutWritten(old(io.stdout()), io.trustedStreams(), io.stdout(), output, committed, outErr);
    assert StderrWritten(old(io.stderr()), io.trustedStreams(), io.stderr(),
                         ErrorOutput(report.parts, OnWriteError, committed, outErr, C.CLocaleErrnoTextResult(outErr)),
                         errCommitted, errErr);
  }

  method RunCore(raw: PwdCmdRaw, io: BenchIO.IO) returns (exit: int)
    modifies io.stdoutRegion, io.stderrRegion, io.directoryStateRegion, io.fsRegion, io.statusObservationsRegion
    ensures Spec(raw, io, exit)
  {
    var report := Prepare(raw, io);
    exit := Print(report, io);
    assert Model.Inputs(io) == old(Model.Inputs(io));
    assert PreparedSpec(raw, io, report);
  }
}
