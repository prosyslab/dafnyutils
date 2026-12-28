include "../Spec/RmdirSpec.dfy"
include "../Proof/RmdirProof.dfy"

module RmdirCore {
  import BenchIO
  import C = IOContract
  import Errno = Errnos
  import PathNames
  import Sequences
  import Utf8 = Utf8Semantics
  import Proof = RmdirProof
  import opened BenchWorld
  import opened Emission
  import opened RmdirSchema
  import opened RmdirSpec

  method TrimSlashes(path: string) returns (trimmed: string)
    ensures trimmed <= path && PathNames.SlashesOnly(path[|trimmed|..])
    ensures trimmed != "" ==> trimmed[|trimmed| - 1] != '/'
  {
    var end := |path|;
    while end > 0 && path[end - 1] == '/'
      invariant 0 <= end <= |path|
      invariant PathNames.SlashesOnly(path[end..])
      decreases end
    {
      end := end - 1;
    }
    trimmed := path[..end];
  }

  // The directory that -p removes after `path`.
  method Parent(path: string) returns (available: bool, parent: string)
    ensures available == HasParent(path)
    ensures available ==> ParentName(path, parent) && |parent| < |path|
  {
    var trimmed := TrimSlashes(path);
    var start := |trimmed|;
    while start > 0 && trimmed[start - 1] != '/'
      invariant 0 <= start <= |trimmed|
      invariant '/' !in trimmed[start..]
      decreases start
    {
      start := start - 1;
    }
    if start == 0 {
      assert !HasParent(path) by {
        forall i, j | 0 <= i < j < |path| && path[i] == '/'
          ensures path[j] == '/'
        {
          assert '/' !in trimmed;
          assert i >= |trimmed|;
          assert path[j] == path[|trimmed|..][j - |trimmed|];
        }
      }
      return false, "";
    }
    var head, name := trimmed[..start], trimmed[start..];
    var trailing := path[|trimmed|..];
    assert path == head + name + trailing;
    assert PathNames.LastComponentSplit(path, head, name, trailing);
    assert path[start - 1] == '/' && path[|trimmed| - 1] != '/';
    var shorter := TrimSlashes(head);
    parent := if shorter == "" then "/" else shorter;
    if shorter == "" {
      assert head[0..] == head;
      assert PathNames.SlashesOnly(head);
    } else {
      assert head[|shorter| - 1] == shorter[|shorter| - 1];
      assert !PathNames.SlashesOnly(head);
      assert PathNames.WithoutTrailingSlashes(head, parent);
    }
    available := true;
  }

  method Strip(path: string) returns (stripped: string)
    requires path != ""
    ensures StrippedSlashes(path, stripped)
  {
    var trimmed := TrimSlashes(path);
    stripped := if trimmed == "" then "/" else trimmed;
    if trimmed == "" {
      assert path[0..] == path;
    } else {
      assert path[|trimmed| - 1] == trimmed[|trimmed| - 1];
    }
  }

  // GNU looks for one entry and does not report a failure of the look itself.
  method ProbeNonempty(io: BenchIO.IO, path: string) returns (nonempty: bool)
    modifies io.dirHandlesRegion
    ensures io.dirHandles() == old(io.dirHandles())
    ensures SeenNonempty(io.fs(), old(io.dirHandles()), io.trustedNativeFailures(), path, nonempty)
  {
    var link := io.IsSymlink(path);
    ghost var linkOk, isLink, linkErr := link.Ok?, C.ResultValue(link, false), C.ResultErrno(link);
    assert C.IsSymlinkSpec(io.fs(), io.trustedNativeFailures(), path, linkOk, isLink, linkErr);
    if link.Ok? && link.v {
      nonempty := false;
      assert linkOk && isLink;
      return;
    }
    assert !(linkOk && isLink);
    nonempty := ListFirstEntry(io, path);
  }

  method ListFirstEntry(io: BenchIO.IO, path: string) returns (found: bool)
    modifies io.dirHandlesRegion
    ensures io.dirHandles() == old(io.dirHandles())
    ensures FirstEntry(io.fs(), old(io.dirHandles()), io.trustedNativeFailures(), path, found)
  {
    var dir := io.OpenDir(path, false);
    ghost var listing := io.dirHandles();
    ghost var handle, openErr := C.ResultValue(dir, 0), C.ResultErrno(dir);
    assert C.OpenDirSpec(io.fs(), old(io.dirHandles()), io.trustedNativeFailures(), listing, path, false,
                         dir.Ok?, handle, openErr);
    if dir.Err? {
      found := false;
      return;
    }
    var item := io.ReadDir(dir.v);
    ghost var afterRead := io.dirHandles();
    found := item.Ok? && item.v.DirectoryItem?;
    assert ReadsEntry(io.fs(), listing, io.trustedNativeFailures(), handle, found) by {
      assert C.ReadDirSpec(io.fs(), listing, io.trustedNativeFailures(), afterRead, handle, found,
                           if found then item.v.name else "",
                           if found then item.v.kind else UnknownDirentKind, C.ResultErrno(item));
    }
    var closed := io.CloseDir(dir.v);
  }

  method IgnoreFailure(raw: RmdirCmdRaw, io: BenchIO.IO, path: string, err: int) returns (ignored: bool)
    modifies io.dirHandlesRegion
    ensures io.dirHandles() == old(io.dirHandles())
    ensures Ignorable(raw, io.fs(), old(io.dirHandles()), io.trustedNativeFailures(), path, err, ignored)
  {
    ignored := false;
    if raw.ignoreNonempty {
      if err in {Errno.ENOTEMPTY, Errno.EEXIST} {
        ignored := true;
      } else if err in {Errno.EACCES, Errno.EPERM, Errno.EROFS, Errno.EBUSY} {
        ignored := ProbeNonempty(io, path);
      }
    }
  }

  method FailureDiagnostic(io: BenchIO.IO, path: string, parent: bool, err: int) returns (line: Bytes)
    ensures FailureLine(io.fs(), io.trustedNativeFailures(), path, parent, err, line)
    ensures line != []
  {
    var reason := io.GetCLocaleErrnoText(err);
    var quoted := io.QuoteafPath(path);
    if parent || err != Errno.ENOTDIR || !C.HasTrailingSlash(path) {
      return CannotRemoveText(if parent && err != Errno.ENOTDIR then "directory " else "", quoted, reason);
    }
    var found := io.IsDirectory(path, true);
    if (found.Ok? && !found.v) || (found.Err? && C.ResultErrno(found) == Errno.ENOTDIR) {
      return CannotRemoveText("", quoted, reason);
    }
    var stripped := Strip(path);
    var link := io.IsSymlink(stripped);
    if link.Ok? && link.v {
      return NotFollowedText(quoted);
    }
    var shorter := io.QuoteafPath(stripped);
    return CannotRemoveText("", shorter, reason);
  }

  method Remove(raw: RmdirCmdRaw, io: BenchIO.IO, path: string, parent: bool)
    returns (removed: bool, note: Bytes, parts: seq<Part>, ghost call: Removal)
    modifies io.fsRegion, io.dirHandlesRegion
    ensures io.dirHandles() == old(io.dirHandles())
    ensures call.path == path && call.parent == parent && call.before == old(io.fs()) && call.after == io.fs()
    ensures removed == (call.err == 0) && note == call.note && parts == CallParts(raw, call)
    ensures removed ==> note == []
    ensures Called(raw, old(io.now()), old(io.trustedFilesystem()), old(io.dirHandles()),
                   old(io.trustedNativeFailures()), call)
  {
    ghost var before := io.fs();
    var verbose: Bytes := [];
    if raw.verbose {
      var quoted := io.QuoteafPath(path);
      verbose := VerboseText(quoted);
    }
    var result := io.RemoveDirectory(path);
    removed := result.Ok?;
    var err := C.ResultErrno(result);
    assert removed == (err == 0);
    note := [];
    if !removed {
      var ignored := IgnoreFailure(raw, io, path, err);
      if !ignored {
        note := FailureDiagnostic(io, path, parent, err);
      }
    }
    parts := [Out(verbose), Diag(note)];
    call := Removal(path, parent, before, io.fs(), err, note);
  }

  // One operand: the operand itself, then with -p its parents.
  method RemoveOperand(raw: RmdirCmdRaw, io: BenchIO.IO, operand: string)
    returns (parts: seq<Part>, failed: bool, ghost chain: seq<Removal>)
    modifies io.fsRegion, io.dirHandlesRegion
    ensures io.dirHandles() == old(io.dirHandles())
    ensures OperandRemovals(raw, operand, chain)
    ensures Linked(old(io.fs()), io.fs(), chain)
    ensures forall k | 0 <= k < |chain| ::
              Called(raw, old(io.now()), old(io.trustedFilesystem()), old(io.dirHandles()),
                     old(io.trustedNativeFailures()), chain[k])
    ensures parts == Proof.Parts(raw, chain)
    ensures failed == !Proof.Silent(chain)
  {
    hide *;
    reveal OperandRemovals(), Linked(), Proof.Silent();
    Proof.PartsEmpty(raw);
    chain, parts, failed := [], [], false;
    var current, parent := operand, false;
    while true
      invariant io.dirHandles() == old(io.dirHandles())
      invariant chain == [] ==> current == operand && !parent && io.fs() == old(io.fs())
      invariant chain != [] ==>
                  parent && raw.parents && chain[0].path == operand && !chain[0].parent &&
                  Linked(old(io.fs()), io.fs(), chain) && chain[|chain| - 1].err == 0 &&
                  ParentName(chain[|chain| - 1].path, current)
      invariant forall i {:trigger chain[i]} | 0 < i < |chain| :: ParentStep(raw, chain[i - 1], chain[i])
      invariant forall k | 0 <= k < |chain| ::
                  Called(raw, old(io.now()), old(io.trustedFilesystem()), old(io.dirHandles()),
                         old(io.trustedNativeFailures()), chain[k])
      invariant parts == Proof.Parts(raw, chain)
      invariant Proof.Silent(chain) && !failed
      decreases |current|
    {
      var removed, note, added, call := Remove(raw, io, current, parent);
      Proof.PartsSnoc(raw, chain, call);
      Proof.SilentAppend(chain, [call]);
      assert Proof.Silent([call]) == (note == []) by {
        assert [call][0] == call;
      }
      ghost var earlier := chain;
      assert chain != [] ==> ParentStep(raw, chain[|chain| - 1], call) by {
        reveal ParentStep();
      }
      chain, parts := chain + [call], parts + added;
      failed := note != [];
      forall i {:trigger chain[i]} | 0 < i < |chain|
        ensures ParentStep(raw, chain[i - 1], chain[i])
      {
        assert chain[i - 1] == earlier[i - 1];
        if i < |earlier| {
          assert chain[i] == earlier[i];
        }
      }
      var more, next := Parent(current);
      if !removed || !raw.parents || !more {
        assert failed == !Proof.Silent(chain);
        return;
      }
      assert note == [];
      current, parent := next, true;
    }
  }

  method Prepare(raw: RmdirCmdRaw, io: BenchIO.IO) returns (report: Report)
    modifies io.fsRegion, io.dirHandlesRegion
    ensures PreparedSpec(raw, io, report)
  {
    match raw.mode
    case ModeHelp => return Printed(HelpText(), 0);
    case ModeVersion => return Printed(VersionText(), 0);
    case ModeRun =>
      if raw.operands == [] {
        return Rejected(MissingOperandText(), 1);
      }
      report := RemoveAll(raw, io);
  }

  method RemoveAll(raw: RmdirCmdRaw, io: BenchIO.IO) returns (report: Report)
    requires raw.mode.ModeRun? && raw.operands != []
    modifies io.fsRegion, io.dirHandlesRegion
    ensures PreparedSpec(raw, io, report)
  {
    hide *;
    var parts: seq<Part> := [];
    var failed := false;
    ghost var calls: seq<Removal> := [];
    ghost var chains: seq<seq<Removal>> := [];
    Proof.DoneStart(raw, io.now(), io.trustedFilesystem(), io.dirHandles(), io.trustedNativeFailures(), io.fs());
    Proof.PartsEmpty(raw);
    assert Proof.Silent(calls) by {
      reveal Proof.Silent();
    }
    for i := 0 to |raw.operands|
      invariant io.dirHandles() == old(io.dirHandles())
      invariant |chains| == i
      invariant Proof.Done(raw, old(io.now()), old(io.trustedFilesystem()), old(io.dirHandles()),
                           old(io.trustedNativeFailures()), old(io.fs()), io.fs(), chains, calls)
      invariant parts == Proof.Parts(raw, calls)
      invariant failed == !Proof.Silent(calls)
    {
      ghost var middle := io.fs();
      var added, bad, chain := RemoveOperand(raw, io, raw.operands[i]);
      Proof.DoneExtend(raw, old(io.now()), old(io.trustedFilesystem()), old(io.dirHandles()),
                       old(io.trustedNativeFailures()), old(io.fs()), middle, io.fs(), chains, calls, chain);
      Proof.PartsAppend(raw, calls, chain);
      Proof.SilentAppend(calls, chain);
      chains, calls := chains + [chain], calls + chain;
      parts, failed := parts + added, failed || bad;
    }
    Proof.DoneImpliesPrepared(raw, io, chains, calls);
    report := Report(parts, if failed then 1 else 0);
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

  method RunCore(raw: RmdirCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.fsRegion, io.dirHandlesRegion, io.stdoutRegion, io.stderrRegion
    ensures PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  {
    var prepared := Prepare(raw, io);
    exit := Print(prepared, io);
    report := prepared;
  }
}
