include "../Spec/DateSpec.dfy"
include "../Proof/DateCalendar.dfy"
include "../Proof/DateFormat.dfy"

module DateCore {
  import BenchIO
  import C = IOContract
  import CliText
  import Utf8 = Utf8Semantics
  import opened Emission
  import opened DateSchema
  import opened DateSpec
  import Calendar = DateCalendar
  import Format = DateFormat

  // The index of the first argument of -I or --rfc-3339 that GNU refuses, or the length.
  method ScanShortcuts(shortcuts: seq<Shortcut>) returns (refused: nat)
    ensures refused <= |shortcuts|
    ensures refused < |shortcuts| ==> FirstRefused(shortcuts, refused)
    ensures forall j: nat | j < refused :: Accepted(shortcuts[j])
  {
    refused := 0;
    while refused < |shortcuts| && Accepted(shortcuts[refused])
      invariant refused <= |shortcuts|
      invariant forall j: nat | j < refused :: Accepted(shortcuts[j])
    {
      refused := refused + 1;
    }
  }

  method FindDirective(format: string, characters: set<char>) returns (found: bool)
    ensures found == HasDirective(format, characters)
  {
    var at := 0;
    while at + 1 < |format|
      invariant 0 <= at <= |format|
      invariant HasDirective(format, characters) == HasDirective(format[at..], characters)
    {
      if format[at] != '%' {
        assert format[at..][1..] == format[at + 1..];
        at := at + 1;
      } else if format[at + 1] in characters {
        return true;
      } else {
        assert format[at..][2..] == format[at + 2..];
        at := at + 2;
      }
    }
    return false;
  }

  method FindSource(raw: DateCmdRaw, io: BenchIO.IO) returns (source: Source)
    requires raw.date.None? || raw.reference.None?
    modifies io.nowRegion, io.statusObservationsRegion
    ensures SourceOf(
              raw,
              Calls(io.statusObservations(), io.trustedNativeFailures(), io.trustedTimeParses(), old(io.now())),
              io.fs(), source)
  {
    if raw.reference.Some? {
      var result := io.GetFileTimes(raw.reference.value, true);
      if result.Err? {
        var reason := io.GetCLocaleErrnoText(C.ResultErrno(result));
        source := Failed(ReferenceText(raw.reference.value, reason));
      } else {
        source := Found(Instant(result.v.mtimeSec, result.v.mtimeNsec));
      }
      assert C.FileTimesResultFields(
          io.statusObservations(), io.trustedNativeFailures(), io.fs(), raw.reference.value, true, result);
    } else {
      var now := io.Now();
      reveal C.NowSpec();
      if raw.date.Some? {
        var result := io.ParseDate(raw.date.value, now, 0);
        if result.Ok? {
          source := Found(Instant(result.v.sec, result.v.nsec));
        } else {
          var quoted := io.QuoteArgument(Utf8.Encode(raw.date.value));
          source := Failed(InvalidDateText(quoted));
        }
      } else {
        source := Found(Instant(now, 0));
      }
    }
  }

  method Show(format: string, instant: Instant, io: BenchIO.IO) returns (report: Report)
    ensures Shown(format, instant, report)
  {
    var civil := Calendar.Convert(instant.sec);
    var iso := Calendar.Convert(IsoThursday(instant.sec));
    if -2147481748 <= civil.year <= 2147485547 {
      var text := Format.Render(format, instant.sec, instant.nsec, civil, iso);
      report := Printed(Utf8.Encode(text + "\n"), 0);
    } else {
      var digits := Calendar.Number(instant.sec, 1);
      var quoted := io.QuoteArgument(Utf8.Encode(digits));
      report := Report([Diag("date: time " + quoted + " is out of range\n"), Out("\n")], 1);
    }
  }

  method Render(raw: DateCmdRaw, format: string, instant: Instant, io: BenchIO.IO) returns (report: Report)
    ensures Rendered(raw, format, instant, report)
  {
    var modified := FindDirective(format, ModifierStarts);
    if modified {
      var quoted := io.QuoteArgument(Utf8.Encode(format));
      return Rejected(CliText.NotSupportedText("date", "a flag, width or modifier in format " + quoted), 1);
    }
    var nanoseconds := FindDirective(format, {'N'});
    if raw.date.None? && raw.reference.None? && nanoseconds {
      return Rejected(CliText.NotSupportedText("date", "'%N' of the current time"), 1);
    }
    report := Show(format, instant, io);
  }

  method Prepare(raw: DateCmdRaw, io: BenchIO.IO) returns (report: Report)
    modifies io.nowRegion, io.statusObservationsRegion
    ensures PreparedSpec(raw, io, report)
  {
    hide *;
    reveal PreparedSpec(), FirstRefused();
    var refused := ScanShortcuts(raw.shortcuts);
    if refused < |raw.shortcuts| {
      var shortcut := raw.shortcuts[refused];
      assert shortcut in raw.shortcuts;
      return Rejected(RefusalText(shortcut), 1);
    }
    assert forall shortcut | shortcut in raw.shortcuts :: Accepted(shortcut);
    if !raw.mode.ModeRun? {
      return Printed(Utf8.Encode(if raw.mode.ModeHelp? then HelpText else VersionText), 0);
    }
    if raw.date.Some? && raw.reference.Some? {
      return Rejected(UsageText("the options to specify dates for printing are mutually exclusive"), 1);
    }
    if |raw.operands| > 1 {
      var quoted := io.QuoteArgument(Utf8.Encode(raw.operands[1]));
      return Rejected(UsageText("extra operand " + quoted), 1);
    }
    if HasFormatOperand(raw.operands) && raw.shortcuts != [] {
      return Rejected("date: multiple output formats specified\n", 1);
    }
    if |raw.operands| == 1 && !HasFormatOperand(raw.operands) {
      var quoted := io.QuoteArgument(Utf8.Encode(raw.operands[0]));
      return Rejected(OperandText(raw, quoted), 1);
    }
    var source := FindSource(raw, io);
    match source {
      case Failed(diagnostic) => report := Rejected(diagnostic, 1);
      case Found(instant) => report := Render(raw, OutputFormat(raw), instant, io);
    }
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
    assert StderrWritten(
        old(io.stderr()), io.trustedStreams(), io.stderr(),
        ErrorOutput(report.parts, OnWriteError, committed, outErr, C.CLocaleErrnoTextResult(outErr)),
        errCommitted, errErr);
  }

  method RunCore(raw: DateCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.nowRegion, io.statusObservationsRegion, io.stdoutRegion, io.stderrRegion
    ensures PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  {
    var prepared := Prepare(raw, io);
    report := prepared;
    exit := Print(prepared, io);
  }
}
