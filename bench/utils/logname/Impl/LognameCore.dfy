include "../Spec/LognameSpec.dfy"

module LognameCore {
  import BenchIO
  import C = IOContract
  import CliText
  import Utf8 = Utf8Semantics
  import opened Emission
  import opened LognameSchema
  import opened LognameSpec

  method Prepare(raw: LognameCmdRaw, io: BenchIO.IO) returns (report: Report)
    ensures PreparedSpec(raw, io.props(), report)
  {
    if raw.mode.ModeHelp? {
      return Printed(HelpText(), 0);
    }
    if raw.mode.ModeVersion? {
      return Printed(VersionText(), 0);
    }
    if raw.operands != [] {
      var quoted := io.QuoteArgument(Utf8.Encode(raw.operands[0]));
      return Rejected("logname: extra operand " + quoted + "\n" + CliText.TryHelpText("logname"), 1);
    }
    var login := io.GetLoginName();
    match login
    case Ok(name) =>
      return Printed(Utf8.Encode(name) + "\n", 0);
    case Err(_) =>
      return Rejected(NoLoginNameText(), 1);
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

  method RunCore(raw: LognameCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.stdoutRegion, io.stderrRegion
    ensures PreparedSpec(raw, old(io.props()), report) && Emitted(io, report, OnWriteError, exit)
  {
    var prepared := Prepare(raw, io);
    exit := Print(prepared, io);
    report := prepared;
  }
}
