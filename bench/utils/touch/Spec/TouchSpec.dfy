include "../../../core/CliText.dfy"
include "../../../core/Emission.dfy"
include "../../../core/Errno.dfy"
include "TouchSchema.dfy"

module TouchSpec {
  import BenchIO
  import C = IOContract
  import CliText
  import Errnos
  import Quote = StringEscaping
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened CliTypes
  import opened Emission
  import opened TouchSchema

  function HelpText(): Bytes
  {
    @"Usage: touch [OPTION]... FILE...
Update the access and modification times of each FILE to the current time.

A FILE argument that does not exist is created empty, unless -c or -h
is supplied.

A FILE argument string of - is handled specially and causes touch to
change the times of the file associated with standard output.

Mandatory arguments to long options are mandatory for short options too.
  -a
         change only the access time
  -c, --no-create
         do not create any files
  -d, --date=STRING
         parse STRING and use it instead of current time
  -f
         (ignored)
  -h, --no-dereference
         affect each symbolic link instead of any referenced file;
         useful only on systems that can change the timestamps of a symlink
  -m
         change only the modification time
  -r, --reference=FILE
         use this file's times instead of current time
  -t [[CC]YY]MMDDhhmm[.ss]
         use specified time instead of current time,
         with a date-time format that differs from -d's
      --time=WORD
         specify which time to change:
         access time (-a): 'access', 'atime', 'use';
         modification time (-m): 'modify', 'mtime'
      --help
         display this help and exit
      --version
         output version information and exit

Report bugs to: bug-coreutils@gnu.org
GNU coreutils home page: <https://www.gnu.org/software/coreutils/>
General help using GNU software: <https://www.gnu.org/gethelp/>
Report any translation bugs to <https://translationproject.org/team/>
Full documentation <https://www.gnu.org/software/coreutils/touch>
or available locally via: info '(coreutils) touch invocation'
"
  }

  function VersionText(): Bytes
  {
    @"touch (GNU coreutils) 9.10.13-2cf49
Copyright (C) 2026 Free Software Foundation, Inc.
License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.
This is free software: you are free to change and redistribute it.
There is NO WARRANTY, to the extent permitted by law.

Written by Paul Rubin, Arnold Robbins, Jim Kingdon,
David MacKenzie, and Randy Smith.
"
  }

  const OnWriteError := OutputFailure("touch: write error", 1, AtExit)

  // What a --time word names.
  datatype Selection = AccessTime | ModificationTime

  // The words of --time, in the order in which GNU lists them.
  const TimeWords: seq<(string, Selection)> := [
    ("atime", AccessTime), ("access", AccessTime), ("use", AccessTime),
    ("mtime", ModificationTime), ("modify", ModificationTime)]

  // What the system answers during the run. -t and -d start from the clock time `start`, which GNU reads once;
  // `clock` is the time at which the system calls on the FILEs are made.
  datatype Calls = Calls(
    files: TrustedFilesystemRequest -> TrustedFilesystemResult,
    statusTimes: StatusTimeObservations,
    failures: NativeFailureRequest -> int,
    parses: map<TimeParseRequest, ParsedTimeResult>,
    start: int,
    clock: int,
    env: map<string, string>
  )

  // The meaning of a -d text: the answer of the native parser to it and to the time that relative texts start
  // from. Which texts the parser accepts, and what it makes of them, is an observation and not stated here.
  ghost function DateReading(calls: Calls, text: string, referenceSec: int, referenceNsec: int): ParsedTimeResult
  {
    C.TrustedTimeParseResultFields(calls.parses, DateParseRequest(text, referenceSec, referenceNsec))
  }

  // The answer of the native parser to a -t text. The clock matters only for a text without a year.
  ghost function StampReading(calls: Calls, text: string): ParsedTimeResult
  {
    C.TrustedTimeParseResultFields(calls.parses, TimestampParseRequest(text, calls.start, 0))
  }

  ghost predicate Accepted(calls: Calls, check: Check)
  {
    match check
    case Stamp(text) => StampReading(calls, text).ok
    case TimeWord(word) => CliText.MatchWord(word, TimeWords).WordMatched?
  }

  // GNU judges each -t and --time when it reads it, so the first refused one ends the run.
  ghost predicate FirstRefused(calls: Calls, checks: seq<Check>, i: nat)
  {
    i < |checks| && !Accepted(calls, checks[i]) && forall j: nat | j < i :: Accepted(calls, checks[j])
  }

  function InvalidDateText(text: string): Bytes
  {
    "touch: invalid date format " + Quote.SpecLocaleQuoteBytes(Utf8.Encode(text)) + "\n"
  }

  function RefusalText(check: Check): Bytes
  {
    match check
    case Stamp(text) => InvalidDateText(text)
    case TimeWord(word) => CliText.InvalidWordText("touch", "--time", word, TimeWords)
  }

  function UsageText(line: Bytes): Bytes
  {
    "touch: " + line + "\n" + CliText.TryHelpText("touch")
  }

  // Some --time word names `selection`.
  predicate Named(checks: seq<Check>, selection: Selection)
  {
    exists check | check in checks ::
      check.TimeWord? && CliText.MatchWord(check.text, TimeWords) == CliText.WordMatched(selection)
  }

  // -a, -m and --time select the times to change. Without a selection both are changed.
  predicate ChangesAccess(raw: TouchCmdRaw)
  {
    raw.access || Named(raw.checks, AccessTime) || !(raw.modification || Named(raw.checks, ModificationTime))
  }

  predicate ChangesModification(raw: TouchCmdRaw)
  {
    raw.modification || Named(raw.checks, ModificationTime) || !(raw.access || Named(raw.checks, AccessTime))
  }

  // The text of the last -t.
  function LastStamp(checks: seq<Check>): OptionalString
  {
    if checks == [] then None
    else if checks[|checks| - 1].Stamp? then Some(checks[|checks| - 1].text)
    else LastStamp(checks[..|checks| - 1])
  }

  function FailureText(action: Bytes, quoted: Bytes, reason: string): Bytes
  {
    "touch: " + action + " " + quoted + ": " + Utf8.Encode(reason) + "\n"
  }

  // A time in seconds since the epoch, with nanoseconds.
  datatype Instant = Instant(sec: int, nsec: int)

  // The times that the FILEs are given: the clock time of each call that sets them, or two fixed instants.
  datatype Times = CurrentTime | GivenTimes(access: Instant, modification: Instant)

  // The result of the search for the time source.
  datatype Source = Found(times: Times) | Failed(diagnostic: Bytes)

  // With -r the times are those of RFILE, or of the link itself with -h. A -d text is then read relative to
  // each of the two that is changed.
  ghost predicate FromReference(raw: TouchCmdRaw, calls: Calls, fs: FileSystem, source: Source)
    requires raw.reference.Some?
  {
    var path := raw.reference.value;
    var follow := !raw.noDereference;
    exists status: IOResult<FileTimeStatus> ::
      C.FileTimesResultFields(calls.statusTimes, calls.failures, fs, path, follow, status) &&
      match status
      case Err(error) =>
        source == Failed(FailureText("failed to get attributes of", C.QuoteafPathResult(path), ErrorReason(error)))
      case Ok(file) =>
        var access := Instant(file.atimeSec, file.atimeNsec);
        var modification := Instant(file.mtimeSec, file.mtimeNsec);
        if raw.date.None? then source == Found(GivenTimes(access, modification))
        else
          var accessReading := DateReading(calls, raw.date.value, access.sec, access.nsec);
          var modificationReading := DateReading(calls, raw.date.value, modification.sec, modification.nsec);
          if (ChangesAccess(raw) && !accessReading.ok) || (ChangesModification(raw) && !modificationReading.ok) then
            source == Failed(InvalidDateText(raw.date.value))
          else
            var newAccess := if ChangesAccess(raw) then Instant(accessReading.sec, accessReading.nsec) else access;
            var newModification :=
              if ChangesModification(raw) then Instant(modificationReading.sec, modificationReading.nsec)
              else modification;
            source == Found(GivenTimes(newAccess, newModification))
  }

  // -d without -r is read relative to the current time, which has no nanoseconds here. When both times change,
  // "-d now" stands for no -d. Such a text is one that gives back the time it is read from, both at the current
  // time and one second off it.
  ghost predicate FromDate(raw: TouchCmdRaw, calls: Calls, source: Source)
    requires raw.date.Some?
  {
    var text := raw.date.value;
    var reading := DateReading(calls, text, calls.start, 0);
    var instant := Instant(reading.sec, reading.nsec);
    var given := Found(GivenTimes(instant, instant));
    var refused := Failed(InvalidDateText(text));
    if !reading.ok then source == refused
    else if !(ChangesAccess(raw) && ChangesModification(raw) && instant == Instant(calls.start, 0)) then source == given
    else
      var other := if calls.start % 2 == 0 then calls.start + 1 else calls.start - 1;
      var second := DateReading(calls, text, other, 0);
      if !second.ok then source == refused
      else source == if Instant(second.sec, second.nsec) == Instant(other, 0) then Found(CurrentTime) else given
  }

  // The time source is -t, or -r with or without -d, or -d, or else the clock. -t excludes the other two.
  ghost predicate SourceOf(raw: TouchCmdRaw, calls: Calls, fs: FileSystem, source: Source)
  {
    var stamp := LastStamp(raw.checks);
    if stamp.Some? && (raw.reference.Some? || raw.date.Some?) then
      source == Failed(UsageText("cannot specify times from more than one source"))
    else if stamp.Some? then
      var reading := StampReading(calls, stamp.value);
      var instant := Instant(reading.sec, reading.nsec);
      source == Found(GivenTimes(instant, instant))
    else if raw.reference.Some? then FromReference(raw, calls, fs, source)
    else if raw.date.Some? then FromDate(raw, calls, source)
    else source == Found(CurrentTime)
  }

  predicate IsDigits(text: string)
  {
    forall i | 0 <= i < |text| :: '0' <= text[i] <= '9'
  }

  function DecimalValue(digits: string): nat
    requires IsDigits(digits)
  {
    if digits == "" then 0
    else DecimalValue(digits[..|digits| - 1]) * 10 + (digits[|digits| - 1] as int - '0' as int)
  }

  function SkipSpaces(text: string): string
  {
    if text != "" && (text[0] == ' ' || '\t' <= text[0] <= '\r') then SkipSpaces(text[1..]) else text
  }

  // _POSIX2_VERSION, read as strtol reads it: white space, an optional sign and digits. The obsolete time
  // operand exists below version 200112.
  predicate ObsoleteVersion(value: string)
  {
    var number := SkipSpaces(value);
    var negative := number != "" && number[0] == '-';
    var digits := if negative || (number != "" && number[0] == '+') then number[1..] else number;
    digits != "" && IsDigits(digits) && (negative || DecimalValue(digits) < 200112)
  }

  // The value of the two digits of `text` at `at`.
  function Pair(text: string, at: nat): nat
    requires IsDigits(text) && at + 2 <= |text|
  {
    DecimalValue(text[at..at + 2])
  }

  // MMDDhhmm or MMDDhhmmYY, with YY from 69 to 99: the shape of the obsolete time operand.
  predicate ObsoleteTimeShape(text: string)
  {
    (|text| == 8 || |text| == 10) && IsDigits(text) &&
    1 <= Pair(text, 0) <= 12 && 1 <= Pair(text, 2) <= 31 && Pair(text, 4) <= 23 && Pair(text, 6) <= 59 &&
    (|text| == 10 ==> 69 <= Pair(text, 8))
  }

  // Without a time source and with a second operand, GNU may take the first one as the time. The benchmark
  // leaves that form out.
  predicate ObsoleteOperand(env: map<string, string>, files: seq<string>)
  {
    |files| >= 2 && "_POSIX2_VERSION" in env && ObsoleteVersion(env["_POSIX2_VERSION"]) &&
    ObsoleteTimeShape(files[0])
  }

  function ObsoleteOperandText(operand: string): Bytes
    requires operand != ""
  {
    CliText.NotSupportedText("touch", "the obsolete time operand " + Quote.SpecLocaleQuoteBytes(Utf8.Encode(operand)))
  }

  // The two updates that every FILE receives. A time that does not change is kept.
  datatype Updates = Updates(access: TimestampUpdate, modification: TimestampUpdate)

  function UpdatesOf(raw: TouchCmdRaw, times: Times): Updates
  {
    Updates(
      if !ChangesAccess(raw) then Keep
      else if times.CurrentTime? then Current
      else Exact(times.access.sec, times.access.nsec),
      if !ChangesModification(raw) then Keep
      else if times.CurrentTime? then Current
      else Exact(times.modification.sec, times.modification.nsec))
  }

  datatype Job = Job(noCreate: bool, noDereference: bool, updates: Updates)

  // FILE is first opened for writing and created if it is not there, except with -c or -h. `openErr` is 0 if
  // nothing was tried or the open succeeded.
  ghost predicate Opened(job: Job, path: string, calls: Calls, before: FileSystem, after: FileSystem, openErr: int)
  {
    if job.noCreate || job.noDereference then after == before && openErr == 0
    else exists ok: bool :: C.CreateFileSpec(before, calls.clock, calls.files, after, path, ok, openErr)
  }

  ghost predicate TimesCall(
    calls: Calls, before: FileSystem, after: FileSystem, path: string, follow: bool,
    access: TimestampUpdate, modification: TimestampUpdate, ok: bool, err: int)
  {
    C.TrustedSetFileTimesContractFields(
      calls.files, before, calls.clock, path, follow, access, modification, ok, err, after)
  }

  // The times of `path`, or with -h of the link, are set. A given time that changes alone is set by writing the
  // other one back with its current value, and a failure to read that value is the failure of the step.
  ghost predicate PathTimesSet(
    job: Job, path: string, calls: Calls, before: FileSystem, after: FileSystem, ok: bool, err: int)
  {
    var access := job.updates.access;
    var modification := job.updates.modification;
    var follow := !job.noDereference;
    if (access.Exact? && modification.Keep?) || (access.Keep? && modification.Exact?) then
      exists status: IOResult<FileTimeStatus> ::
        C.FileTimesResultFields(calls.statusTimes, calls.failures, before, path, follow, status) &&
        match status
        case Err(error) => after == before && !ok && err == C.IOErrorErrno(error)
        case Ok(file) =>
          TimesCall(calls, before, after, path, follow,
                    if access.Keep? then Exact(file.atimeSec, file.atimeNsec) else access,
                    if modification.Keep? then Exact(file.mtimeSec, file.mtimeNsec) else modification, ok, err)
    else TimesCall(calls, before, after, path, follow, access, modification, ok, err)
  }

  // A failed open names the diagnostic of a failure to set the times, unless FILE is a directory.
  ghost predicate OpenExplains(calls: Calls, fs: FileSystem, path: string, openErr: int, explains: bool)
  {
    if openErr == Errnos.EINVAL || openErr == Errnos.EEXIST then
      exists ok: bool, isDir: bool, err: int ::
        C.IsDirectorySpec(fs, calls.failures, path, true, ok, isDir, err) && explains == !(ok && isDir)
    else explains == (openErr != 0 && openErr != Errnos.EISDIR)
  }


  // One FILE that is a path. With -c a missing file is not reported. `diagnostic` is empty if nothing is.
  ghost predicate PathDone(
    job: Job, path: string, calls: Calls, before: FileSystem, after: FileSystem, diagnostic: Bytes)
  {
    exists afterOpen: FileSystem, openErr: int, ok: bool, err: int ::
      Opened(job, path, calls, before, afterOpen, openErr) &&
      PathTimesSet(job, path, calls, afterOpen, after, ok, err) &&
      var quoted := C.QuoteafPathResult(path);
      if ok then diagnostic == []
      else
        exists explains: bool ::
          OpenExplains(calls, after, path, openErr, explains) &&
          diagnostic ==
          if explains then FailureText("cannot touch", quoted, C.CLocaleErrnoTextResult(openErr))
          else if job.noCreate && err == Errnos.ENOENT then []
          else FailureText("setting times of", quoted, C.CLocaleErrnoTextResult(err))
  }

  // The FILE "-" is the file of standard output. With -c a closed standard output is not reported.
  ghost predicate StdoutDone(
    job: Job, calls: Calls, before: StdoutTimestampState, after: StdoutTimestampState, diagnostic: Bytes)
  {
    exists ok: bool, err: int ::
      C.SetStdoutTimesSpec(
        calls.clock, before, calls.failures, after, job.updates.access, job.updates.modification, ok, err) &&
      diagnostic ==
      if ok || (job.noCreate && (err == Errnos.EBADF || err == Errnos.ENOENT)) then []
      else FailureText("setting times of", C.QuoteafPathResult("-"), C.CLocaleErrnoTextResult(err))
  }

  // What touch can change: the file system and the times of the standard output file.
  datatype State = State(fs: FileSystem, stdoutTimes: StdoutTimestampState)

  ghost predicate FileDone(job: Job, path: string, calls: Calls, before: State, after: State, diagnostic: Bytes)
  {
    if path == "-" then
      after.fs == before.fs && StdoutDone(job, calls, before.stdoutTimes, after.stdoutTimes, diagnostic)
    else
      after.stdoutTimes == before.stdoutTimes && PathDone(job, path, calls, before.fs, after.fs, diagnostic)
  }

  // The FILEs are handled in the order of the command line. A failure does not stop the run.
  ghost predicate FilesDone(
    job: Job, files: seq<string>, calls: Calls, before: State, after: State, diagnostics: seq<Bytes>)
  {
    |diagnostics| == |files| &&
    exists states: seq<State> ::
      |states| == |files| + 1 && states[0] == before && states[|files|] == after &&
      forall i: nat | i < |files| :: FileDone(job, files[i], calls, states[i], states[i + 1], diagnostics[i])
  }

  ghost function FilesReport(diagnostics: seq<Bytes>): Report
  {
    Report(seq(|diagnostics|, i requires 0 <= i < |diagnostics| => Diag(diagnostics[i])),
           if forall i | 0 <= i < |diagnostics| :: diagnostics[i] == [] then 0 else 1)
  }

  // What follows the search for the time source: the check of the operands, then the FILEs.
  ghost predicate RunWith(
    raw: TouchCmdRaw, calls: Calls, source: Source, before: State, after: State, report: Report)
  {
    match source
    case Failed(diagnostic) => after == before && report == Rejected(diagnostic, 1)
    case Found(times) =>
      if times.CurrentTime? && ObsoleteOperand(calls.env, raw.files) then
        after == before && report == Rejected(ObsoleteOperandText(raw.files[0]), 1)
      else if raw.files == [] then after == before && report == Rejected(UsageText("missing file operand"), 1)
      else
        var job := Job(raw.noCreate, raw.noDereference, UpdatesOf(raw, times));
        exists diagnostics: seq<Bytes> ::
          FilesDone(job, raw.files, calls, before, after, diagnostics) && report == FilesReport(diagnostics)
  }

  // A refused -t or --time decides first, then --help, --version or an error of the option reader. The time
  // source comes next. Nothing changes unless a FILE is reached.
  twostate predicate PreparedSpec(raw: TouchCmdRaw, io: BenchIO.IO, report: Report)
    reads io.fsRegion, io.nowRegion, io.statusObservationsRegion, io.stdoutTimestampRegion
  {
    var calls := Calls(old(io.trustedFilesystem()), io.statusObservations(), old(io.trustedNativeFailures()),
                       old(io.trustedTimeParses()), old(io.now()), io.now(), old(io.env()));
    var before := State(old(io.fs()), old(io.stdoutTimestamp()));
    var after := State(io.fs(), io.stdoutTimestamp());
    if exists i: nat :: FirstRefused(calls, raw.checks, i) then
      after == before &&
      exists i: nat :: FirstRefused(calls, raw.checks, i) && report == Rejected(RefusalText(raw.checks[i]), 1)
    else
      match raw.ending
      case Help => after == before && report == Printed(HelpText(), 0)
      case Version => after == before && report == Printed(VersionText(), 0)
      case BadCommandLine(error) => after == before && report == Rejected(CliText.ParseErrorText("touch", error), 1)
      case Complete =>
        exists source: Source ::
          SourceOf(raw, calls, before.fs, source) && RunWith(raw, calls, source, before, after, report)
  }

  twostate predicate Spec(raw: TouchCmdRaw, io: BenchIO.IO, exit: int)
    reads io.fsRegion, io.nowRegion, io.statusObservationsRegion, io.stdoutTimestampRegion, io.stdoutRegion,
          io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  }
}
