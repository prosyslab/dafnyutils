include "../Spec/TouchSpec.dfy"
include "../Proof/TouchProof.dfy"

module TouchCore {
  import BenchIO
  import C = IOContract
  import CliText
  import Errnos
  import Proof = TouchProof
  import opened BenchWorld
  import opened CliTypes
  import opened Emission
  import opened TouchSchema
  import opened TouchSpec

  // Judges the -t texts and --time words in order. `refused` is the position of the first refused one, or their
  // number. `stamp` and `time` belong to the last -t.
  method ScanChecks(checks: seq<Check>, start: int, io: BenchIO.IO, ghost calls: Calls)
    returns (refused: nat, asksAccess: bool, asksModification: bool, stamp: OptionalString, time: Instant)
    requires calls.parses == io.trustedTimeParses() && calls.start == start
    ensures refused <= |checks|
    ensures refused < |checks| ==> FirstRefused(calls, checks, refused)
    ensures refused == |checks| ==> forall i: nat :: !FirstRefused(calls, checks, i)
    ensures refused == |checks| ==>
              asksAccess == Named(checks, AccessTime) && asksModification == Named(checks, ModificationTime) &&
              stamp == LastStamp(checks)
    ensures refused == |checks| && stamp.Some? ==>
              time == Instant(StampReading(calls, stamp.value).sec, StampReading(calls, stamp.value).nsec)
  {
    hide *;
    reveal Accepted(), FirstRefused(), Named(), LastStamp(), StampReading();
    reveal C.ParseTimestampSpec(), C.ParseTimestampContractFields(), C.TrustedTimeParseResultFields(), C.ParsedResultValue();
    asksAccess, asksModification, stamp, time := false, false, None, Instant(0, 0);
    for i := 0 to |checks|
      invariant forall j: nat | j < i :: Accepted(calls, checks[j])
      invariant asksAccess == Named(checks[..i], AccessTime)
      invariant asksModification == Named(checks[..i], ModificationTime)
      invariant stamp == LastStamp(checks[..i])
      invariant stamp.Some? ==>
          time == Instant(StampReading(calls, stamp.value).sec, StampReading(calls, stamp.value).nsec)
    {
      assert checks[..i + 1] == checks[..i] + [checks[i]];
      assert checks[..i + 1][..i] == checks[..i];
      match checks[i] {
        case Stamp(text) =>
          var parsed := io.ParseTimestamp(text, start, 0);
          if parsed.Err? {
            refused := i;
            return;
          }
          stamp, time := Some(text), Instant(parsed.v.sec, parsed.v.nsec);
        case TimeWord(word) =>
          match CliText.MatchWord(word, TimeWords) {
            case WordMatched(selection) =>
              if selection == AccessTime {
                asksAccess := true;
              } else {
                asksModification := true;
              }
            case _ =>
              refused := i;
              return;
          }
      }
    }
    assert checks[..|checks|] == checks;
    refused := |checks|;
  }

  method ReadDate(text: string, referenceSec: int, referenceNsec: int, io: BenchIO.IO, ghost calls: Calls)
    returns (ok: bool, instant: Instant)
    requires calls.parses == io.trustedTimeParses()
    ensures ok == DateReading(calls, text, referenceSec, referenceNsec).ok
    ensures ok ==> instant == Instant(DateReading(calls, text, referenceSec, referenceNsec).sec,
                                      DateReading(calls, text, referenceSec, referenceNsec).nsec)
  {
    var parsed := io.ParseDate(text, referenceSec, referenceNsec);
    ok := parsed.Ok?;
    instant := if parsed.Ok? then Instant(parsed.v.sec, parsed.v.nsec) else Instant(0, 0);
  }

  method ReadTimes(path: string, follow: bool, io: BenchIO.IO, ghost calls: Calls)
    returns (status: IOResult<FileTimeStatus>)
    requires calls.statusTimes == io.statusObservations() && calls.failures == io.trustedNativeFailures()
    modifies io.statusObservationsRegion
    ensures C.FileTimesResultFields(calls.statusTimes, calls.failures, io.fs(), path, follow, status)
  {
    ghost var cursor := io.statusCursor();
    status := io.GetFileTimes(path, follow);
    assert status == C.ObservedFileTimesResultFields(
                       calls.statusTimes, calls.failures, cursor, io.fs(), path, follow);
  }

  method ReferenceSource(
    raw: TouchCmdRaw, changesAccess: bool, changesModification: bool, io: BenchIO.IO, ghost calls: Calls)
    returns (source: Source)
    requires raw.reference.Some?
    requires changesAccess == ChangesAccess(raw) && changesModification == ChangesModification(raw)
    requires calls.statusTimes == io.statusObservations() && calls.failures == io.trustedNativeFailures()
    requires calls.parses == io.trustedTimeParses()
    modifies io.statusObservationsRegion
    ensures FromReference(raw, calls, io.fs(), source)
  {
    var path := raw.reference.value;
    var follow := !raw.noDereference;
    var status := ReadTimes(path, follow, io, calls);
    if status.Err? {
      var quoted := io.QuoteafPath(path);
      var reason := io.GetCLocaleErrnoText(C.ResultErrno(status));
      source := Failed(FailureText("failed to get attributes of", quoted, reason));
      return;
    }
    var file := status.v;
    var access := Instant(file.atimeSec, file.atimeNsec);
    var modification := Instant(file.mtimeSec, file.mtimeNsec);
    if raw.date.None? {
      source := Found(GivenTimes(access, modification));
      return;
    }
    var accessOk, newAccess := ReadDate(raw.date.value, access.sec, access.nsec, io, calls);
    var modificationOk, newModification := ReadDate(raw.date.value, modification.sec, modification.nsec, io, calls);
    if (changesAccess && !accessOk) || (changesModification && !modificationOk) {
      source := Failed(InvalidDateText(raw.date.value));
    } else {
      source := Found(GivenTimes(if changesAccess then newAccess else access,
                                 if changesModification then newModification else modification));
    }
  }

  method DateSource(
    raw: TouchCmdRaw, changesAccess: bool, changesModification: bool, start: int, io: BenchIO.IO,
    ghost calls: Calls)
    returns (source: Source)
    requires raw.date.Some?
    requires changesAccess == ChangesAccess(raw) && changesModification == ChangesModification(raw)
    requires calls.parses == io.trustedTimeParses() && calls.start == start
    ensures FromDate(raw, calls, source)
  {
    var text := raw.date.value;
    var ok, instant := ReadDate(text, start, 0, io, calls);
    if !ok {
      return Failed(InvalidDateText(text));
    }
    if !(changesAccess && changesModification && instant == Instant(start, 0)) {
      return Found(GivenTimes(instant, instant));
    }
    var other := if start % 2 == 0 then start + 1 else start - 1;
    var secondOk, second := ReadDate(text, other, 0, io, calls);
    if !secondOk {
      return Failed(InvalidDateText(text));
    }
    return Found(if second == Instant(other, 0) then CurrentTime else GivenTimes(instant, instant));
  }

  method FindSource(
    raw: TouchCmdRaw, changesAccess: bool, changesModification: bool, stamp: OptionalString, time: Instant,
    start: int, io: BenchIO.IO, ghost calls: Calls)
    returns (source: Source)
    requires changesAccess == ChangesAccess(raw) && changesModification == ChangesModification(raw)
    requires stamp == LastStamp(raw.checks)
    requires stamp.Some? ==>
               time == Instant(StampReading(calls, stamp.value).sec, StampReading(calls, stamp.value).nsec)
    requires calls.statusTimes == io.statusObservations() && calls.failures == io.trustedNativeFailures()
    requires calls.parses == io.trustedTimeParses() && calls.start == start
    modifies io.statusObservationsRegion
    ensures SourceOf(raw, calls, io.fs(), source)
  {
    if stamp.Some? && (raw.reference.Some? || raw.date.Some?) {
      source := Failed(UsageText("cannot specify times from more than one source"));
    } else if stamp.Some? {
      source := Found(GivenTimes(time, time));
    } else if raw.reference.Some? {
      source := ReferenceSource(raw, changesAccess, changesModification, io, calls);
    } else if raw.date.Some? {
      source := DateSource(raw, changesAccess, changesModification, start, io, calls);
    } else {
      source := Found(CurrentTime);
    }
  }

  // ObsoleteVersion, read with loops.
  method ScanVersion(value: string) returns (obsolete: bool)
    ensures obsolete == ObsoleteVersion(value)
  {
    var start := 0;
    while start < |value| && (value[start] == ' ' || '\t' <= value[start] <= '\r')
      invariant start <= |value| && SkipSpaces(value[start..]) == SkipSpaces(value)
    {
      assert value[start..][1..] == value[start + 1..];
      start := start + 1;
    }
    var number := value[start..];
    assert number == SkipSpaces(value);
    var negative := number != "" && number[0] == '-';
    var digits := if negative || (number != "" && number[0] == '+') then number[1..] else number;
    if digits == "" {
      return false;
    }
    var total: nat := 0;
    for i := 0 to |digits|
      invariant IsDigits(digits[..i]) && total == DecimalValue(digits[..i])
    {
      if !('0' <= digits[i] <= '9') {
        assert digits[i] in digits;
        return false;
      }
      assert digits[..i + 1][..i] == digits[..i];
      total := total * 10 + (digits[i] as int - '0' as int);
    }
    assert digits[..|digits|] == digits;
    obsolete := negative || total < 200112;
  }

  method ObsoleteForm(files: seq<string>, io: BenchIO.IO, ghost calls: Calls) returns (obsolete: bool)
    requires calls.env == io.env()
    ensures obsolete == ObsoleteOperand(calls.env, files)
  {
    if |files| < 2 {
      return false;
    }
    var setting := io.GetEnv("_POSIX2_VERSION");
    reveal C.GetEnvSpec(), C.GetEnvContractFields();
    if setting.Err? {
      return false;
    }
    obsolete := ScanVersion(setting.v);
    obsolete := obsolete && ObsoleteTimeShape(files[0]);
  }

  // The updates that the system calls of touch can express.
  predicate Settable(updates: Updates)
  {
    var access := updates.access;
    var modification := updates.modification;
    (access.Current? && !modification.Exact?) || (access.Exact? && !modification.Current?) ||
    (access.Keep? && !modification.Keep?)
  }

  method OpenFile(job: Job, path: string, io: BenchIO.IO, ghost calls: Calls) returns (openErr: int)
    requires calls.files == io.trustedFilesystem() && calls.clock == io.now()
    modifies io.fsRegion
    ensures Opened(job, path, calls, old(io.fs()), io.fs(), openErr)
  {
    if job.noCreate || job.noDereference {
      return 0;
    }
    ghost var fs := io.fs();
    var result := io.CreateFile(path);
    openErr := C.ResultErrno(result);
    assert C.CreateFileSpec(fs, calls.clock, calls.files, io.fs(), path, result.Ok?, openErr);
  }

  method SetPathTimes(job: Job, path: string, io: BenchIO.IO, ghost calls: Calls) returns (ok: bool, err: int)
    requires Settable(job.updates)
    requires calls.files == io.trustedFilesystem() && calls.clock == io.now()
    requires calls.statusTimes == io.statusObservations() && calls.failures == io.trustedNativeFailures()
    modifies io.fsRegion, io.statusObservationsRegion
    ensures PathTimesSet(job, path, calls, old(io.fs()), io.fs(), ok, err)
  {
    var access := job.updates.access;
    var modification := job.updates.modification;
    var follow := !job.noDereference;
    if (access.Exact? && modification.Keep?) || (access.Keep? && modification.Exact?) {
      var status := ReadTimes(path, follow, io, calls);
      if status.Err? {
        ok, err := false, C.ResultErrno(status);
        return;
      }
      var file := status.v;
      var atime := if access.Keep? then Exact(file.atimeSec, file.atimeNsec) else access;
      var mtime := if modification.Keep? then Exact(file.mtimeSec, file.mtimeNsec) else modification;
      var result := io.SetFileTimes(path, follow, atime.sec, atime.nsec, mtime.sec, mtime.nsec);
      ok, err := result.Ok?, C.ResultErrno(result);
      reveal C.SetFileTimesSpec();
    } else if access.Exact? {
      var result := io.SetFileTimes(path, follow, access.sec, access.nsec, modification.sec, modification.nsec);
      ok, err := result.Ok?, C.ResultErrno(result);
      reveal C.SetFileTimesSpec();
    } else if access.Keep? {
      var result := io.SetFileModificationTimeNow(path, follow);
      ok, err := result.Ok?, C.ResultErrno(result);
      reveal C.SetFileModificationTimeNowSpec();
    } else if modification.Keep? {
      var result := io.SetFileAccessTimeNow(path, follow);
      ok, err := result.Ok?, C.ResultErrno(result);
      reveal C.SetFileAccessTimeNowSpec();
    } else {
      var result := io.SetFileTimesNow(path, follow);
      ok, err := result.Ok?, C.ResultErrno(result);
      reveal C.SetFileTimesNowSpec();
    }
  }

  method TouchPath(job: Job, path: string, io: BenchIO.IO, ghost calls: Calls) returns (diagnostic: Bytes)
    requires Settable(job.updates)
    requires calls.files == io.trustedFilesystem() && calls.clock == io.now()
    requires calls.statusTimes == io.statusObservations() && calls.failures == io.trustedNativeFailures()
    modifies io.fsRegion, io.statusObservationsRegion
    ensures PathDone(job, path, calls, old(io.fs()), io.fs(), diagnostic)
  {
    hide *;
    reveal PathDone();
    ghost var fs := io.fs();
    var openErr := OpenFile(job, path, io, calls);
    ghost var afterOpen := io.fs();
    var ok, err := SetPathTimes(job, path, io, calls);
    diagnostic := [];
    if !ok {
      var explains := openErr != 0 && openErr != Errnos.EISDIR;
      if openErr == Errnos.EINVAL || openErr == Errnos.EEXIST {
        var directory := io.IsDirectory(path, true);
        explains := !(directory.Ok? && C.ResultValue(directory, false));
        reveal C.ResultValue();
      }
      assert OpenExplains(calls, io.fs(), path, openErr, explains) by {
        reveal OpenExplains();
      }
      var quoted := io.QuoteafPath(path);
      if explains {
        var reason := io.GetCLocaleErrnoText(openErr);
        diagnostic := FailureText("cannot touch", quoted, reason);
      } else if !(job.noCreate && err == Errnos.ENOENT) {
        var reason := io.GetCLocaleErrnoText(err);
        diagnostic := FailureText("setting times of", quoted, reason);
      }
    }
    assert Opened(job, path, calls, fs, afterOpen, openErr);
    assert PathTimesSet(job, path, calls, afterOpen, io.fs(), ok, err);
  }

  method TouchStdout(job: Job, io: BenchIO.IO, ghost calls: Calls) returns (diagnostic: Bytes)
    requires calls.failures == io.trustedNativeFailures() && calls.clock == io.now()
    modifies io.stdoutTimestampRegion
    ensures StdoutDone(job, calls, old(io.stdoutTimestamp()), io.stdoutTimestamp(), diagnostic)
  {
    hide *;
    reveal StdoutDone();
    ghost var times := io.stdoutTimestamp();
    var result := io.SetStdoutTimes(job.updates.access, job.updates.modification);
    var ok, err := result.Ok?, C.ResultErrno(result);
    diagnostic := [];
    if !(ok || (job.noCreate && (err == Errnos.EBADF || err == Errnos.ENOENT))) {
      var quoted := io.QuoteafPath("-");
      var reason := io.GetCLocaleErrnoText(err);
      diagnostic := FailureText("setting times of", quoted, reason);
    }
    assert C.SetStdoutTimesSpec(
        calls.clock, times, calls.failures, io.stdoutTimestamp(), job.updates.access, job.updates.modification,
        ok, err);
  }

  method TouchFiles(job: Job, files: seq<string>, io: BenchIO.IO, ghost calls: Calls)
    returns (report: Report, ghost diagnostics: seq<Bytes>)
    requires Settable(job.updates)
    requires calls.files == io.trustedFilesystem() && calls.clock == io.now()
    requires calls.statusTimes == io.statusObservations() && calls.failures == io.trustedNativeFailures()
    modifies io.fsRegion, io.statusObservationsRegion, io.stdoutTimestampRegion
    ensures FilesDone(job, files, calls, old(State(io.fs(), io.stdoutTimestamp())),
                      State(io.fs(), io.stdoutTimestamp()), diagnostics)
    ensures report == FilesReport(diagnostics)
  {
    hide *;
    var parts: seq<Part> := [];
    var failed := false;
    ghost var states := [State(io.fs(), io.stdoutTimestamp())];
    diagnostics := [];
    assert Proof.Chain(job, files[..0], calls, states, diagnostics) by {
      reveal Proof.Chain();
    }
    for i := 0 to |files|
      invariant |states| == i + 1 && states[0] == old(State(io.fs(), io.stdoutTimestamp()))
      invariant states[i] == State(io.fs(), io.stdoutTimestamp())
      invariant Proof.Chain(job, files[..i], calls, states, diagnostics)
      invariant |diagnostics| == i && |parts| == i
      invariant forall k: nat | k < i :: parts[k] == Diag(diagnostics[k])
      invariant failed <==> exists k: nat | k < i :: diagnostics[k] != []
    {
      var diagnostic;
      if files[i] == "-" {
        diagnostic := TouchStdout(job, io, calls);
      } else {
        diagnostic := TouchPath(job, files[i], io, calls);
      }
      ghost var next := State(io.fs(), io.stdoutTimestamp());
      assert FileDone(job, files[i], calls, states[i], next, diagnostic) by {
        reveal FileDone();
      }
      Proof.ExtendChain(job, files[..i], calls, states, diagnostics, files[i], next, diagnostic);
      assert files[..i] + [files[i]] == files[..i + 1];
      ghost var earlier := diagnostics;
      states := states + [next];
      diagnostics := diagnostics + [diagnostic];
      parts := parts + [Diag(diagnostic)];
      assert diagnostics[i] == diagnostic;
      assert forall k: nat | k < i :: diagnostics[k] == earlier[k];
      failed := failed || diagnostic != [];
    }
    assert files[..|files|] == files;
    Proof.ChainDone(job, files, calls, states, diagnostics);
    report := Report(parts, if failed then 1 else 0);
    assert report == FilesReport(diagnostics) by {
      reveal FilesReport();
    }
  }

  // The checks of the operands, then the FILEs.
  method RunSource(raw: TouchCmdRaw, source: Source, io: BenchIO.IO, ghost calls: Calls) returns (report: Report)
    requires calls.files == io.trustedFilesystem() && calls.clock == io.now() && calls.env == io.env()
    requires calls.statusTimes == io.statusObservations() && calls.failures == io.trustedNativeFailures()
    modifies io.fsRegion, io.statusObservationsRegion, io.stdoutTimestampRegion
    ensures RunWith(raw, calls, source, old(State(io.fs(), io.stdoutTimestamp())),
                    State(io.fs(), io.stdoutTimestamp()), report)
  {
    hide *;
    reveal RunWith();
    if source.Failed? {
      return Rejected(source.diagnostic, 1);
    }
    var times := source.times;
    if times.CurrentTime? {
      var obsolete := ObsoleteForm(raw.files, io, calls);
      if obsolete {
        assert raw.files[0] != "" by {
          reveal ObsoleteOperand(), ObsoleteTimeShape();
        }
        return Rejected(ObsoleteOperandText(raw.files[0]), 1);
      }
    }
    if raw.files == [] {
      return Rejected(UsageText("missing file operand"), 1);
    }
    var changesAccess := ChangesAccess(raw);
    var changesModification := ChangesModification(raw);
    var updates := Updates(
      if !changesAccess then Keep
      else if times.CurrentTime? then Current
      else Exact(times.access.sec, times.access.nsec),
      if !changesModification then Keep
      else if times.CurrentTime? then Current
      else Exact(times.modification.sec, times.modification.nsec));
    assert updates == UpdatesOf(raw, times) && Settable(updates) by {
      reveal UpdatesOf(), Settable(), ChangesAccess(), ChangesModification();
    }
    var job := Job(raw.noCreate, raw.noDereference, updates);
    ghost var diagnostics;
    report, diagnostics := TouchFiles(job, raw.files, io, calls);
  }

  method Prepare(raw: TouchCmdRaw, io: BenchIO.IO) returns (report: Report)
    modifies io.fsRegion, io.nowRegion, io.statusObservationsRegion, io.stdoutTimestampRegion
    ensures PreparedSpec(raw, io, report)
  {
    hide *;
    reveal PreparedSpec();
    ghost var started := io.now();
    var start := io.Now();
    reveal C.NowSpec();
    ghost var calls := Calls(io.trustedFilesystem(), io.statusObservations(), io.trustedNativeFailures(),
                             io.trustedTimeParses(), started, io.now(), io.env());
    var refused, asksAccess, asksModification, stamp, time := ScanChecks(raw.checks, start, io, calls);
    if refused < |raw.checks| {
      return Rejected(RefusalText(raw.checks[refused]), 1);
    }
    match raw.ending {
      case Help => return Printed(HelpText(), 0);
      case Version => return Printed(VersionText(), 0);
      case BadCommandLine(error) => return Rejected(CliText.ParseErrorText("touch", error), 1);
      case Complete =>
    }
    var changesAccess := raw.access || asksAccess || !(raw.modification || asksModification);
    var changesModification := raw.modification || asksModification || !(raw.access || asksAccess);
    assert changesAccess == ChangesAccess(raw) && changesModification == ChangesModification(raw) by {
      reveal ChangesAccess(), ChangesModification();
    }
    var source := FindSource(raw, changesAccess, changesModification, stamp, time, start, io, calls);
    report := RunSource(raw, source, io, calls);
    // The FILEs were handled at the time that the one clock read left.
    assert calls.clock == io.now();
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

  method RunCore(raw: TouchCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.fsRegion, io.nowRegion, io.statusObservationsRegion, io.stdoutTimestampRegion, io.stdoutRegion,
             io.stderrRegion
    ensures PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  {
    var prepared := Prepare(raw, io);
    report := prepared;
    exit := Print(prepared, io);
  }
}
