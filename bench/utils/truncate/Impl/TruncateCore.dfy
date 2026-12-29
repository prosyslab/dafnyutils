include "../Spec/TruncateSpec.dfy"
include "../Proof/TruncateProof.dfy"

module TruncateCore {
  import BenchIO
  import C = IOContract
  import Errnos
  import Utf8 = Utf8Semantics
  import Proof = TruncateProof
  import opened BenchWorld
  import opened Emission
  import opened TruncateSchema
  import opened TruncateSpec

  method SkipSpacesFrom(text: string, start: nat) returns (end: nat)
    requires start <= |text|
    ensures start <= end <= |text| && text[end..] == SkipSpaces(text[start..])
  {
    end := start;
    while end < |text| && IsSpace(text[end])
      invariant start <= end <= |text| && SkipSpaces(text[end..]) == SkipSpaces(text[start..])
    {
      assert text[end..][1..] == text[end + 1..];
      end := end + 1;
    }
  }

  // The digits at the start of `text`, read in one pass.
  method ReadDigits(text: string) returns (end: nat, value: nat)
    ensures end <= |text| && text[..end] == LeadingDigits(text) && value == DigitsValue(LeadingDigits(text))
  {
    end, value := 0, 0;
    while end < |text| && IsDigit(text[end])
      invariant end <= |text|
      invariant LeadingDigits(text) == text[..end] + LeadingDigits(text[end..])
      invariant forall i | 0 <= i < end :: IsDigit(text[i])
      invariant value == DigitsValue(text[..end])
    {
      assert text[end..][1..] == text[end + 1..];
      assert text[..end + 1][..end] == text[..end];
      value := value * 10 + (text[end] as int - '0' as int);
      end := end + 1;
    }
    assert LeadingDigits(text[end..]) == "";
  }

  method ParseSize(text: string) returns (size: Size)
    ensures size == ReadSize(text)
  {
    var at := SkipSpacesFrom(text, 0);
    assert text[0..] == text;
    var prefix := if at == |text| then Absolute else PrefixModifier(text[at]);
    if !prefix.Absolute? {
      assert text[at..][1..] == text[at + 1..];
      at := SkipSpacesFrom(text, at + 1);
    }
    var number := text[at..];
    var signed := number != "" && (number[0] == '+' || number[0] == '-');
    var unsigned := if signed then number[1..] else number;
    var end, value := ReadDigits(unsigned);
    var multiplier := Multiplier(unsigned[end..]);
    var magnitude := (if end == 0 then 1 else value) * multiplier;
    var count := if signed && number[0] == '-' then -magnitude else magnitude;
    size := Size(
      if !prefix.Absolute? then prefix else if signed then Relative else Absolute,
      signed,
      number,
      if multiplier == 0 || (end == 0 && (signed || unsigned == "")) then NotANumber
      else if MinSize <= count <= MaxSize then Number(count)
      else OutOfRange);
  }

  // Judges the sizes in order. `refused` is the position of the first refused one, or the number of sizes.
  method ScanSizes(texts: seq<string>) returns (sizes: seq<Size>, refused: nat, verdict: Verdict, modifier: Modifier)
    ensures sizes == Sizes(texts) && refused <= |sizes|
    ensures refused < |sizes| ==> FirstRefused(sizes, refused) && verdict == VerdictAt(sizes, refused)
    ensures refused == |sizes| ==> !Refuses(sizes) && modifier == ModifierAfter(sizes)
  {
    hide *;
    reveal Sizes(), ModifierAfter(), VerdictAt(), Refuses(), FirstRefused();
    sizes := [];
    for i := 0 to |texts|
      invariant |sizes| == i && forall k: nat | k < i :: sizes[k] == ReadSize(texts[k])
    {
      var size := ParseSize(texts[i]);
      sizes := sizes + [size];
    }
    assert sizes == Sizes(texts);
    refused, verdict, modifier := 0, Accepted, Absolute;
    while refused < |sizes|
      invariant refused <= |sizes|
      invariant modifier == ModifierAfter(sizes[..refused])
      invariant forall j: nat | j < refused :: VerdictAt(sizes, j) == Accepted
    {
      var size := sizes[refused];
      var next := if !size.modifier.Absolute? then size.modifier else modifier;
      assert sizes[..refused + 1][..refused] == sizes[..refused];
      assert next == ModifierAfter(sizes[..refused + 1]);
      if size.signed && (!size.modifier.Relative? || !modifier.Absolute?) {
        verdict := ModifierTwice;
      } else {
        match size.value {
          case NotANumber => verdict := Invalid;
          case OutOfRange => verdict := TooLarge;
          case Number(count) =>
            verdict := if (next.RoundDown? || next.RoundUp?) && count == 0 then ZeroDivisor else Accepted;
        }
      }
      assert verdict == VerdictAt(sizes, refused);
      if verdict != Accepted {
        return;
      }
      modifier, refused := next, refused + 1;
    }
    assert sizes[..refused] == sizes;
  }

  method Truncate(path: string, length: nat, io: BenchIO.IO, ghost calls: Calls) returns (diagnostic: Bytes)
    requires calls == Calls(io.trustedFilesystem(), io.statusObservations(), io.trustedNativeFailures(), io.now())
    modifies io.fsRegion
    ensures Truncated(calls, old(io.fs()), io.fs(), path, length, diagnostic)
  {
    hide *;
    ghost var fs := io.fs();
    var result := io.TruncateFile(path, length);
    var err := C.ResultErrno(result);
    assert result.Ok? <==> err == 0 by {
      reveal C.TruncateFileSpec(), C.TrustedFilesystemEffectContractFields();
    }
    diagnostic := [];
    if err != 0 {
      var quoted := io.QuoteafPath(path);
      var reason := io.GetCLocaleErrnoText(err);
      diagnostic := CannotTruncateText(quoted, length, reason);
    }
    assert Truncated(calls, fs, io.fs(), path, length, diagnostic) by {
      reveal Truncated();
      assert C.TruncateFileSpec(fs, calls.now, calls.files, io.fs(), path, length, result.Ok?, err);
    }
  }

  method SetSize(job: Job, path: string, io: BenchIO.IO, ghost calls: Calls) returns (diagnostic: Bytes)
    requires calls == Calls(io.trustedFilesystem(), io.statusObservations(), io.trustedNativeFailures(), io.now())
    modifies io.fsRegion, io.statusObservationsRegion
    ensures SizeSet(job, path, calls, old(io.fs()), old(io.statusCursor()), io.fs(), io.statusCursor(), diagnostic)
  {
    hide *;
    ghost var fs, cursor := io.fs(), io.statusCursor();
    var found, status, statusErr := true, DEFAULT_FILE_STATUS, 0;
    if job.blocks || (!job.modifier.Absolute? && job.base.OwnSize?) {
      var result := io.GetFileStatus(path, true);
      found, status, statusErr := result.Ok?, C.ResultValue(result, DEFAULT_FILE_STATUS), C.ResultErrno(result);
    }
    ghost var next := io.statusCursor();
    if !found {
      var quoted := io.QuoteafPath(path);
      var reason := io.GetCLocaleErrnoText(statusErr);
      diagnostic := CannotText("fstat", quoted, reason);
    } else {
      var block := if job.blocks then BlockSize(status) else 1;
      var count := job.count * block;
      var current := if job.base.OwnSize? then status.storage.size else job.base.size;
      var wanted := WantedSize(job.modifier, current, count);
      if count < MinSize || MaxSize < count {
        var quoted := io.QuoteafPath(path);
        diagnostic := BlockOverflowText(job.count, block, quoted);
      } else if MaxSize < wanted {
        var quoted := io.QuoteafPath(path);
        diagnostic := ExtendOverflowText(quoted);
      } else {
        diagnostic := Truncate(path, if wanted < 0 then 0 else wanted, io, calls);
      }
    }
    assert Resized(job, path, calls, fs, io.fs(), found, status, statusErr, diagnostic) by {
      reveal Resized();
    }
    assert SizeSet(job, path, calls, fs, cursor, io.fs(), next, diagnostic) by {
      reveal SizeSet();
    }
  }

  // Opens one file, creating it unless --no-create was given.
  method Open(noCreate: bool, path: string, io: BenchIO.IO, ghost calls: Calls) returns (ok: bool, err: int)
    requires calls == Calls(io.trustedFilesystem(), io.statusObservations(), io.trustedNativeFailures(), io.now())
    modifies io.fsRegion
    ensures Opened(calls, old(io.fs()), io.fs(), path, noCreate, ok, err)
  {
    hide *;
    reveal Opened();
    if noCreate {
      var query := io.PathExists(path, true);
      if query.Err? {
        var lookup := C.ResultErrno(query);
        ok, err := false, if lookup == Errnos.ENOENT then 0 else lookup;
        return;
      }
    }
    var created := io.CreateFile(path);
    ok, err := created.Ok?, C.ResultErrno(created);
  }

  method ResizeFile(job: Job, path: string, io: BenchIO.IO, ghost calls: Calls) returns (diagnostic: Bytes)
    requires calls == Calls(io.trustedFilesystem(), io.statusObservations(), io.trustedNativeFailures(), io.now())
    modifies io.fsRegion, io.statusObservationsRegion
    ensures FileDone(job, path, calls, old(io.fs()), old(io.statusCursor()), io.fs(), io.statusCursor(), diagnostic)
  {
    hide *;
    ghost var fs, cursor := io.fs(), io.statusCursor();
    var ok, err := Open(job.noCreate, path, io, calls);
    ghost var afterOpen := io.fs();
    if !ok {
      diagnostic := [];
      if err != 0 {
        var quoted := io.QuoteafPath(path);
        var reason := io.GetCLocaleErrnoText(err);
        diagnostic := CannotOpenText(quoted, reason);
      }
    } else {
      diagnostic := SetSize(job, path, io, calls);
    }
    assert FileDone(job, path, calls, fs, cursor, io.fs(), io.statusCursor(), diagnostic) by {
      reveal FileDone();
    }
  }

  method ResizeAll(job: Job, files: seq<string>, io: BenchIO.IO, ghost calls: Calls)
    returns (report: Report, ghost diagnostics: seq<Bytes>)
    requires calls == Calls(io.trustedFilesystem(), io.statusObservations(), io.trustedNativeFailures(), io.now())
    modifies io.fsRegion, io.statusObservationsRegion
    ensures FilesDone(job, files, calls, old(io.fs()), old(io.statusCursor()), io.fs(), io.statusCursor(), diagnostics)
    ensures report == FilesReport(diagnostics)
  {
    hide *;
    var parts: seq<Part> := [];
    var failed := false;
    ghost var states, cursors := [io.fs()], [io.statusCursor()];
    diagnostics := [];
    assert Proof.Chain(job, files[..0], calls, states, cursors, diagnostics) by {
      reveal Proof.Chain();
    }
    for i := 0 to |files|
      invariant |states| == i + 1 && |cursors| == i + 1
      invariant states[0] == old(io.fs()) && cursors[0] == old(io.statusCursor())
      invariant states[i] == io.fs() && cursors[i] == io.statusCursor()
      invariant Proof.Chain(job, files[..i], calls, states, cursors, diagnostics)
      invariant |diagnostics| == i && |parts| == i
      invariant forall k: nat | k < i :: parts[k] == Diag(diagnostics[k])
      invariant failed <==> exists k: nat | k < i :: diagnostics[k] != []
    {
      var diagnostic := ResizeFile(job, files[i], io, calls);
      Proof.ExtendChain(job, files[..i], calls, states, cursors, diagnostics, files[i], io.fs(), io.statusCursor(),
                        diagnostic);
      assert files[..i] + [files[i]] == files[..i + 1];
      ghost var earlier := diagnostics;
      states, cursors := states + [io.fs()], cursors + [io.statusCursor()];
      diagnostics := diagnostics + [diagnostic];
      parts := parts + [Diag(diagnostic)];
      assert diagnostics[i] == diagnostic;
      assert forall k: nat | k < i :: diagnostics[k] == earlier[k];
      failed := failed || diagnostic != [];
    }
    assert files[..|files|] == files;
    Proof.ChainDone(job, files, calls, states, cursors, diagnostics);
    report := Report(parts, if failed then 1 else 0);
    assert report == FilesReport(diagnostics) by {
      reveal FilesReport();
    }
  }

  method ResizeToSize(
    raw: TruncateCmdRaw, modifier: Modifier, count: int, size: nat, io: BenchIO.IO, ghost calls: Calls)
    returns (report: Report)
    requires calls == Calls(io.trustedFilesystem(), io.statusObservations(), io.trustedNativeFailures(), io.now())
    modifies io.fsRegion, io.statusObservationsRegion
    ensures SizedByReference(raw, modifier, count, size, calls, old(io.fs()), old(io.statusCursor()), io.fs(),
                             io.statusCursor(), report)
  {
    hide *;
    var job :=
      if raw.sizes == [] then Job(raw.noCreate, raw.blocks, Absolute, size, OwnSize)
      else Job(raw.noCreate, raw.blocks, modifier, count, ReferenceSize(size));
    ghost var diagnostics;
    report, diagnostics := ResizeAll(job, raw.files, io, calls);
    reveal SizedByReference();
  }

  method ResizeByReference(
    raw: TruncateCmdRaw, modifier: Modifier, count: int, io: BenchIO.IO, ghost calls: Calls)
    returns (report: Report)
    requires raw.reference.Some?
    requires calls == Calls(io.trustedFilesystem(), io.statusObservations(), io.trustedNativeFailures(), io.now())
    modifies io.fsRegion, io.statusObservationsRegion, io.stdinRegion
    ensures ReferenceDone(raw, modifier, count, calls, old(io.stdin()), old(io.trustedStreams()), old(io.fs()),
                          old(io.statusCursor()), io.fs(), io.statusCursor(), report)
    ensures io.stdin().bytes == old(io.stdin()).bytes
  {
    hide *;
    reveal C.ReadResultStage, C.ResultErrno, C.InputAfterFileRead;
    ghost var fs, cursor := io.fs(), io.statusCursor();
    ghost var input, streams := io.stdin(), io.trustedStreams();
    var path := raw.reference.value;
    var result := io.GetFileStatus(path, true);
    ghost var read := io.statusCursor();
    var found := result.Ok?;
    var status := C.ResultValue(result, DEFAULT_FILE_STATUS);
    var err := C.ResultErrno(result);
    if !found {
      var quoted := io.QuoteafPath(path);
      var reason := io.GetCLocaleErrnoText(err);
      report := Rejected(CannotText("stat", quoted, reason), 1);
    } else if status.kind.RegularKind? {
      report := ResizeToSize(raw, modifier, count, status.storage.size, io, calls);
    } else if IsMemoryDevice(status) {
      var probe := io.ProbeReadFile(path);
      if C.ReadResultStage(probe).OpenFailed? {
        var quoted := io.QuoteafPath(path);
        var reason := io.GetCLocaleErrnoText(C.ResultErrno(probe));
        report := Rejected(CannotText("get the size of", quoted, reason), 1);
      } else {
        report := ResizeToSize(raw, modifier, count, 0, io, calls);
      }
    } else {
      var quoted := io.QuoteafPath(path);
      report := Rejected(UnsupportedReferenceText(quoted), 1);
    }
    assert ReferenceDone(raw, modifier, count, calls, input, streams, fs, cursor, io.fs(), io.statusCursor(), report)
    by {
      reveal ReferenceDone();
    }
  }

  method Prepare(raw: TruncateCmdRaw, io: BenchIO.IO) returns (report: Report)
    modifies io.fsRegion, io.statusObservationsRegion, io.stdinRegion
    ensures PreparedSpec(raw, io, report)
  {
    hide *;
    reveal PreparedSpec();
    var sizes, refused, verdict, modifier := ScanSizes(raw.sizes);
    if refused < |sizes| {
      var quoted := io.QuoteArgument(Utf8.Encode(sizes[refused].number));
      assert Refuses(sizes) by {
        reveal Refuses(), FirstRefused();
      }
      assert verdict != Accepted by {
        reveal FirstRefused();
      }
      return Rejected(RefusalText(verdict, quoted), 1);
    }
    if !raw.mode.ModeRun? {
      return Printed(if raw.mode.ModeHelp? then HelpText() else VersionText(), 0);
    }
    var count := if sizes != [] && sizes[|sizes| - 1].value.Number? then sizes[|sizes| - 1].value.count else 0;
    var incomplete := Incomplete(raw, modifier);
    if incomplete != [] {
      return Rejected(incomplete, 1);
    }
    ghost var calls := Calls(io.trustedFilesystem(), io.statusObservations(), io.trustedNativeFailures(), io.now());
    if raw.reference.Some? {
      report := ResizeByReference(raw, modifier, count, io, calls);
    } else {
      var job := Job(raw.noCreate, raw.blocks, modifier, count, OwnSize);
      ghost var diagnostics;
      report, diagnostics := ResizeAll(job, raw.files, io, calls);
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
    assert StderrWritten(old(io.stderr()), io.trustedStreams(), io.stderr(),
                         ErrorOutput(report.parts, OnWriteError, committed, outErr, C.CLocaleErrnoTextResult(outErr)),
                         errCommitted, errErr);
  }

  method RunCore(raw: TruncateCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.fsRegion, io.statusObservationsRegion, io.stdinRegion, io.stdoutRegion, io.stderrRegion
    ensures PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  {
    var prepared := Prepare(raw, io);
    exit := Print(prepared, io);
    report := prepared;
  }
}
