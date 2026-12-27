include "../Spec/LinkSpec.dfy"

module LinkCore {
  import BenchIO
  import BenchWorld
  import C = IOContract
  import Utf8 = Utf8Semantics
  import opened Emission
  import opened LinkSchema
  import opened LinkSpec

  method Prepare(raw: LinkCmdRaw, io: BenchIO.IO) returns (report: Report)
    modifies io.fsRegion
    ensures PreparedSpec(raw, io, report)
  {
    match raw.mode
    case ModeHelp => return Printed(HelpText(), 0);
    case ModeVersion => return Printed(VersionText(), 0);
    case ModeRun =>
      if |raw.operands| == 0 {
        return Rejected(MissingOperandText(), 1);
      }
      if |raw.operands| != 2 {
        var quoted := io.QuoteArgument(Utf8.Encode(raw.operands[if |raw.operands| == 1 then 0 else 2]));
        return Rejected(if |raw.operands| == 1 then MissingOperandAfterText(quoted) else ExtraOperandText(quoted), 1);
      }
      var source, target := raw.operands[0], raw.operands[1];
      var result := io.CreateHardLink(source, target);
      var err := C.ResultErrno(result);
      assert LinkResult(io, source, target, err);
      if err == 0 {
        return Printed([], 0);
      }
      var reason := io.GetCLocaleErrnoText(err);
      var quotedTarget := io.QuoteafPath(target);
      var quotedSource := io.QuoteafPath(source);
      return Rejected(CannotCreateLinkText(quotedTarget, quotedSource, reason), 1);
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

  method RunCore(raw: LinkCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.fsRegion, io.stdoutRegion, io.stderrRegion
    ensures PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  {
    var prepared := Prepare(raw, io);
    exit := Print(prepared, io);
    report := prepared;
  }
}
