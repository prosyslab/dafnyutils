include "../Spec/PwdSpec.dfy"
include "PwdLogicalCore.dfy"
include "PwdRecoveryCore.dfy"

module PwdCore {
  import BenchIO
  import C = IOContract
  import Utf8 = Utf8Semantics
  import RecoveryCore = PwdRecoveryCore
  import LogicalCore = PwdLogicalCore
  import opened PwdDirectorySpec
  import opened BenchWorld
  import opened Emission
  import opened PwdSchema
  import opened PwdSpec

  method SelectDirectory(paths: PathChoice, io: BenchIO.IO) returns (outcome: DirectoryOutcome)
    modifies io.directoryStateRegion, io.fsRegion, io.statusObservationsRegion
    ensures DirectorySelected(old(MachineOf(io)), UsesLogical(paths, old(io.env())), old(io.env()), outcome)
    ensures io.fs().namespace == old(io.fs()).namespace && io.fs().inodes == old(io.fs()).inodes
  {
    hide *;
    ghost var machine := MachineOf(io);
    ghost var env := io.env();
    var logical := paths.ChoseLogical?;
    if paths.NoChoice? {
      var posix := io.GetEnv("POSIXLY_CORRECT");
      assert posix.Ok? <==> "POSIXLY_CORRECT" in env by {
        reveal C.GetEnvSpec(), C.GetEnvContractFields();
      }
      logical := posix.Ok?;
    }
    assert logical == UsesLogical(paths, env) by {
      reveal UsesLogical();
    }
    if logical {
      var pwd := io.GetEnv("PWD");
      assert (pwd.Ok? <==> "PWD" in env) && (pwd.Ok? ==> pwd.v == env["PWD"]) by {
        reveal C.GetEnvSpec(), C.GetEnvContractFields();
      }
      if pwd.Ok? {
        assert MachineOf(io) == machine by {
          reveal MachineOf();
        }
        var accepted := LogicalCore.SelectLogical(pwd.v, io);
        if accepted {
          outcome := DirectoryRecovered(pwd.v);
          assert DirectorySelected(machine, logical, env, outcome) by {
            reveal DirectorySelected();
          }
          return;
        }
      }
    }
    assert MachineOf(io) == machine by {
      reveal MachineOf();
    }
    outcome := RecoveryCore.PhysicalDirectory(io);
    assert DirectorySelected(machine, logical, env, outcome) by {
      reveal DirectorySelected();
    }
  }

  method Prepare(raw: PwdCmdRaw, io: BenchIO.IO) returns (report: Report)
    modifies io.directoryStateRegion, io.fsRegion, io.statusObservationsRegion
    ensures PreparedSpec(raw, io, report)
  {
    hide HelpText, VersionText;
    match raw.mode
    case ModeHelp => return Printed(HelpText(), 0);
    case ModeVersion => return Printed(VersionText(), 0);
    case ModeRun =>
      var outcome := SelectDirectory(raw.paths, io);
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
    assert PreparedSpec(raw, io, report);
  }
}
