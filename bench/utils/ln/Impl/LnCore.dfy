include "../Spec/LnSpec.dfy"

module LnCore {
  import BenchIO
  import C = IOContract
  import Errno = Errnos
  import Utf8 = Utf8Semantics
  import PathNames
  import Quote = StringEscaping
  import opened BenchWorld
  import opened Emission
  import opened LnSchema
  import opened LnSpec

  // The length of `text` without the slashes at its end.
  method TrimmedLength(text: string) returns (end: nat)
    ensures end <= |text|
    ensures PathNames.SlashesOnly(text[end..])
    ensures end == 0 || text[end - 1] != '/'
  {
    end := |text|;
    while end > 0 && text[end - 1] == '/'
      invariant end <= |text|
      invariant PathNames.SlashesOnly(text[end..])
    {
      end := end - 1;
    }
  }

  method BaseOf(source: string) returns (base: string)
    ensures LinkBase(source, base)
  {
    var end := TrimmedLength(source);
    if end == 0 {
      assert source[end..] == source;
      return "";
    }
    var start: nat := end - 1;
    while start > 0 && source[start - 1] != '/'
      invariant start < end
      invariant '/' !in source[start..end]
    {
      start := start - 1;
    }
    base := source[start..end];
    assert !PathNames.SlashesOnly(source);
    assert source == source[..start] + base + source[end..];
    assert PathNames.LastComponentSplit(source, source[..start], base, source[end..]);
  }

  method PrefixOf(directory: string) returns (prefix: string)
    ensures DirectoryPrefix(directory, prefix)
  {
    var end := TrimmedLength(directory);
    if end == 0 {
      assert directory[end..] == directory;
      return directory;
    }
    assert !PathNames.SlashesOnly(directory);
    assert PathNames.WithoutTrailingSlashes(directory, directory[..end]);
    prefix := directory[..end] + "/";
  }

  method SystemCall(symbolic: bool, source: Path, name: Path, io: BenchIO.IO) returns (err: int, ghost call: Creation)
    modifies io.fsRegion
    ensures call == Creation(old(io.fs()), io.fs(), err, [])
    ensures SystemLink(symbolic, old(io.now()), old(io.credentials()), old(io.trustedFilesystem()),
                       old(io.trustedNativeFailures()), source, name, call)
  {
    ghost var before := io.fs();
    var result: IOResult<Unit>;
    if symbolic {
      result := io.CreateSymlink(name, source);
    } else {
      result := io.CreateHardLink(source, name, false);
    }
    err := C.ResultErrno(result);
    assert result.Ok? <==> err == 0;
    call := Creation(before, io.fs(), err, []);
  }

  method Diagnose(symbolic: bool, source: Path, name: Path, err: int, ghost call: Creation, io: BenchIO.IO)
    returns (note: Bytes)
    requires call.after == io.fs() && call.err == err
    ensures Diagnosed(symbolic, io.trustedNativeFailures(), source, name, call.(note := note))
  {
    if err == 0 {
      return [];
    }
    var reason := io.GetCLocaleErrnoText(err);
    if symbolic {
      return SymlinkText(name, source, err, reason);
    }
    var status := io.IsDirectory(source, false);
    if status.Err? {
      var statReason := io.GetCLocaleErrnoText(C.ResultErrno(status));
      note := AccessText(Quote.SpecQuoteAfBytes(Utf8.Encode(source)), statReason);
    } else if status.v {
      note := DirectoryLinkText(Quote.SpecQuoteFBytes(Utf8.Encode(source)));
    } else {
      note := HardLinkText(name, source, err, reason);
    }
    assert C.IsDirectorySpec(call.after, io.trustedNativeFailures(), source, false, status.Ok?,
                             C.ResultValue(status, false), C.ResultErrno(status));
  }

  method LinkInsideCore(symbolic: bool, directory: Path, source: Path, io: BenchIO.IO)
    returns (note: Bytes, ghost call: Creation)
    modifies io.fsRegion
    ensures call.before == old(io.fs()) && call.after == io.fs() && call.note == note
    ensures LinkInside(symbolic, old(io.now()), old(io.credentials()), old(io.trustedFilesystem()),
                       old(io.trustedNativeFailures()), directory, source, call)
  {
    var base := BaseOf(source);
    var prefix := PrefixOf(directory);
    var name := prefix + base;
    var err := Errno.ENOENT;
    if base == "" {
      call := Creation(io.fs(), io.fs(), err, []);
    } else {
      err, call := SystemCall(symbolic, source, name, io);
    }
    note := Diagnose(symbolic, source, name, err, call, io);
    call := call.(note := note);
  }

  method LinkAsCore(symbolic: bool, source: Path, name: Path, io: BenchIO.IO)
    returns (note: Bytes, ghost call: Creation)
    modifies io.fsRegion
    ensures call.after == io.fs() && call.note == note
    ensures LinkAs(symbolic, old(io.now()), old(io.credentials()), old(io.trustedFilesystem()),
                   old(io.trustedNativeFailures()), old(io.fs()), source, name, call)
  {
    var err, first := SystemCall(symbolic, source, name, io);
    var inside := false;
    if err == Errno.EEXIST || err == Errno.ENOTDIR || err == Errno.EINVAL {
      var status := io.IsDirectory(name, true);
      inside := status.Ok? && status.v;
      assert C.IsDirectorySpec(first.after, io.trustedNativeFailures(), name, true, status.Ok?,
                               C.ResultValue(status, false), C.ResultErrno(status));
    }
    assert LinksInto(first.after, io.trustedNativeFailures(), name, err, inside);
    if inside {
      note, call := LinkInsideCore(symbolic, name, source, io);
    } else {
      note := Diagnose(symbolic, source, name, err, first, io);
      call := first.(note := note);
    }
  }

  method LinkAll(symbolic: bool, directory: Path, sources: seq<Path>, io: BenchIO.IO)
    returns (report: Report, ghost calls: seq<Creation>)
    requires sources != []
    modifies io.fsRegion
    ensures |calls| == |sources| && calls[0].before == old(io.fs()) && calls[|calls| - 1].after == io.fs()
    ensures forall k | 0 < k < |calls| :: calls[k].before == calls[k - 1].after
    ensures forall k | 0 <= k < |calls| ::
              LinkInside(symbolic, old(io.now()), old(io.credentials()), old(io.trustedFilesystem()),
                         old(io.trustedNativeFailures()), directory, sources[k], calls[k])
    ensures report == RunReport(calls)
  {
    hide *;
    var parts: seq<Part> := [];
    var status := 0;
    calls := [];
    for i := 0 to |sources|
      invariant |calls| == i && |parts| == i
      invariant i == 0 ==> io.fs() == old(io.fs())
      invariant i > 0 ==> calls[0].before == old(io.fs()) && calls[i - 1].after == io.fs()
      invariant forall k | 0 < k < i :: calls[k].before == calls[k - 1].after
      invariant forall k | 0 <= k < i ::
          LinkInside(symbolic, old(io.now()), old(io.credentials()), old(io.trustedFilesystem()),
                     old(io.trustedNativeFailures()), directory, sources[k], calls[k])
      invariant forall k | 0 <= k < i :: parts[k] == Diag(calls[k].note)
      invariant status == if forall k | 0 <= k < i :: calls[k].note == [] then 0 else 1
    {
      var note, call := LinkInsideCore(symbolic, directory, sources[i], io);
      ghost var previous := calls;
      calls := calls + [call];
      assert forall k | 0 <= k < i :: calls[k] == previous[k];
      parts := parts + [Diag(note)];
      if note != [] {
        status := 1;
      }
    }
    report := Report(parts, status);
    reveal RunReport();
  }

  method Prepare(raw: LnCmdRaw, io: BenchIO.IO) returns (report: Report)
    modifies io.fsRegion
    ensures PreparedSpec(raw, io, report)
  {
    hide HelpText, VersionText;
    match raw.mode
    case ModeHelp => return Printed(HelpText(), 0);
    case ModeVersion => return Printed(VersionText(), 0);
    case ModeRun =>
      var operands := raw.operands;
      if operands == [] {
        return Rejected(MissingOperandText(), 1);
      }
      if |operands| == 2 {
        var note, call := LinkAsCore(raw.symbolic, operands[0], operands[1], io);
        report := Report([Diag(note)], if note == [] then 0 else 1);
        assert [call][0] == call;
        assert RunReport([call]).parts == [Diag(note)];
        assert Links(raw, old(io.now()), old(io.credentials()), old(io.trustedFilesystem()),
                     old(io.trustedNativeFailures()), old(io.fs()), io.fs(), [call]);
        return;
      }
      var directory := ".";
      var sources := operands;
      if |operands| >= 3 {
        directory := operands[|operands| - 1];
        var status := io.IsDirectory(directory, true);
        assert C.IsDirectorySpec(old(io.fs()), old(io.trustedNativeFailures()), directory, true, status.Ok?,
                                 C.ResultValue(status, false), C.ResultErrno(status));
        if status.Err? || !status.v {
          var reason := io.GetCLocaleErrnoText(if status.Ok? then Errno.ENOTDIR else C.ResultErrno(status));
          return Rejected(TargetText(Quote.SpecQuoteAfBytes(Utf8.Encode(directory)), reason), 1);
        }
        sources := operands[..|operands| - 1];
      }
      ghost var calls;
      report, calls := LinkAll(raw.symbolic, directory, sources, io);
      assert Links(raw, old(io.now()), old(io.credentials()), old(io.trustedFilesystem()),
                   old(io.trustedNativeFailures()), old(io.fs()), io.fs(), calls);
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

  method RunCore(raw: LnCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.fsRegion, io.stdoutRegion, io.stderrRegion
    ensures PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  {
    var prepared := Prepare(raw, io);
    exit := Print(prepared, io);
    report := prepared;
  }
}
