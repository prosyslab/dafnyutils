include "../Spec/RmSpec.dfy"
include "../Proof/RmProof.dfy"

module RmCore {
  import BenchIO
  import C = IOContract
  import Errno = Errnos
  import CliText
  import Utf8 = Utf8Semantics
  import Quote = StringEscaping
  import opened BenchWorld
  import opened Emission
  import opened RmSchema
  import opened RmSpec
  import Proof = RmProof

  // `context` holds the observations of this run.
  ghost predicate Current(context: Context, io: BenchIO.IO)
    reads io.nowRegion, io.trustedFilesystemRegion, io.trustedNativeFailuresRegion, io.dirHandlesRegion
  {
    context == Context(io.now(), io.trustedFilesystem(), io.statusObservations(), io.trustedNativeFailures(),
                       io.dirHandles())
  }

  method TrimOperand(operand: string) returns (path: Path)
    ensures OperandPath(operand, path)
  {
    if |operand| <= 2 || operand[|operand| - 1] != '/' {
      return operand;
    }
    var length := |operand|;
    while length > 1 && operand[length - 2] == '/'
      invariant 1 <= length <= |operand|
      invariant operand[length - 1] == '/'
      invariant forall i | length <= i < |operand| :: operand[i] == '/'
    {
      length := length - 1;
    }
    path := operand[..length];
  }

  method Look(path: Path, io: BenchIO.IO, ghost context: Context) returns (status: IOResult<FileTimeStatus>)
    requires Current(context, io)
    modifies io.statusObservationsRegion
    ensures Current(context, io)
    ensures Looked(context, io.fs(), path, status)
  {
    ghost var ordinal := io.statusCursor();
    status := io.GetFileTimes(path, false);
    assert status == C.ObservedFileTimesResultFields(context.statuses, context.failures, ordinal, io.fs(), path, false);
  }

  method ReadDirectory(path: Path, io: BenchIO.IO, ghost context: Context)
    returns (names: seq<string>, openError: int, readError: int)
    requires Current(context, io)
    modifies io.dirHandlesRegion
    ensures Current(context, io)
    ensures Listing(context, io.fs(), path, names, openError, readError)
  {
    hide C.ValidFilesystemObservation, BenchWorld.ValidInodeFileSystemData;
    ghost var handles := io.dirHandles();
    var result := io.OpenDir(path, false);
    names, openError, readError := [], 0, 0;
    if result.Err? {
      openError := C.ResultErrno(result);
      assert openError != 0 by {
        reveal C.OpenDirSpec, C.OpenDirContractFields, C.OpenDirOutcomeFields, Errno.EINVAL;
      }
      assert C.OpenDirSpec(io.fs(), context.handles, context.failures, io.dirHandles(), path, false, false, 0,
                           openError);
      return;
    }
    var handle := result.v;
    ghost var first := io.dirHandles();
    assert C.OpenDirSpec(io.fs(), context.handles, context.failures, first, path, false, true, handle, 0);
    assert handle !in handles && handle in first && first == handles[handle := first[handle]] by {
      reveal C.OpenDirSpec, C.OpenDirContractFields;
    }
    ghost var states: seq<map<int, DirHandleState>> := [first];
    ghost var last := first;
    ghost var lastKind := UnknownDirentKind;
    while true
      invariant Current(context.(handles := io.dirHandles()), io)
      invariant handle in io.dirHandles() && io.dirHandles() == handles[handle := io.dirHandles()[handle]]
      invariant C.OpenDirectoryUnchangedFields(io.fs(), io.dirHandles(), io.directoryOrigins(), handle)
      invariant |states| == |names| + 1 && states[0] == first && states[|names|] == io.dirHandles()
      invariant forall k | 0 <= k < |names| :: Gave(context, io.fs(), handle, states[k], names[k], states[k + 1])
      invariant readError == 0
      decreases io.dirHandles()[handle].remaining
    {
      ghost var before := io.dirHandles();
      var entry := io.ReadDir(handle);
      if entry.Err? || entry.v.DirectoryEnd? {
        readError := C.ResultErrno(entry);
        last := io.dirHandles();
        assert C.ReadDirSpec(io.fs(), before, context.failures, last, handle, false, "", lastKind, readError);
        assert last == before by {
          reveal C.ReadDirSpec, C.ReadDirContractFields;
        }
        break;
      }
      assert C.ReadDirSpec(io.fs(), before, context.failures, io.dirHandles(), handle, true, entry.v.name,
                           entry.v.kind, 0);
      assert handle in io.dirHandles() && io.dirHandles()[handle].remaining < before[handle].remaining &&
             io.dirHandles() == handles[handle := io.dirHandles()[handle]] by {
        reveal C.ReadDirSpec, C.ReadDirContractFields;
      }
      assert Gave(context, io.fs(), handle, before, entry.v.name, io.dirHandles());
      names := names + [entry.v.name];
      states := states + [io.dirHandles()];
    }
    ghost var end := states[|names|];
    var closed := io.CloseDir(handle);
    assert C.CloseDirSpec(last, context.failures, context.handles, handle, closed.Ok?, C.ResultErrno(closed)) &&
           io.dirHandles() == handles by {
      reveal C.CloseDirSpec, C.CloseDirContractFields;
    }
    assert C.ReadDirSpec(io.fs(), end, context.failures, last, handle, false, "", lastKind, readError);
  }

  method Excise(
    raw: RmCmdRaw, path: Path, top: bool, directory: bool, listingError: int, missing: bool, io: BenchIO.IO,
    ghost context: Context)
    returns (parts: seq<Part>, failed: bool)
    requires Current(context, io)
    modifies io.fsRegion
    ensures Current(context, io)
    ensures Excision(context, raw, top, directory, listingError, missing,
                     Removal(path, old(io.fs()), io.fs(), parts, failed, failed, []))
    ensures Proof.HostKeys(io.fs()) <= Proof.HostKeys(old(io.fs()))
  {
    ghost var before := io.fs();
    var result: IOResult<Unit>;
    if directory {
      result := io.RemoveDirectory(path);
    } else {
      result := io.UnlinkPath(path);
    }
    var ok, err := result.Ok?, C.ResultErrno(result);
    assert ok == (err == 0) by {
      reveal C.RemoveDirectorySpec, C.UnlinkPathSpec, C.TrustedFilesystemEffectContractFields;
    }
    Proof.RemovalKeys(before, io.fs(), path, directory, io.now(), io.trustedFilesystem(), ok, err);
    var error := if err == Errno.EROFS && missing then Errno.ENOENT else err;
    failed := !ok && !Ignored(raw, top, error);
    parts := [];
    if ok {
      if raw.verbose {
        parts := [Out(RemovedText(path, directory))];
      }
    } else if failed {
      var reason := io.GetCLocaleErrnoText(Reported(error, listingError));
      parts := [Diag("rm: cannot remove " + Quoted(path) + ": " + Utf8.Encode(reason) + "\n")];
    }
    assert Excision(context, raw, top, directory, listingError, missing,
                    Removal(path, before, io.fs(), parts, failed, failed, []));
  }

  method Remove(
    raw: RmCmdRaw, path: Path, top: bool, scope: Scope, io: BenchIO.IO, ghost context: Context,
    ghost universe: set<HostInodeKey>)
    returns (parts: seq<Part>, failed: bool, blocks: bool, ghost removal: Removal)
    requires Current(context, io)
    requires Proof.HostKeys(io.fs()) <= universe
    modifies io.fsRegion, io.dirHandlesRegion, io.statusObservationsRegion
    ensures Current(context, io)
    ensures removal.path == path && removal.before == old(io.fs()) && removal.after == io.fs()
    ensures removal.parts == parts && removal.failed == failed && removal.blocks == blocks
    ensures Visited(context, raw, top, scope, removal)
    ensures Proof.HostKeys(io.fs()) <= universe
    decreases universe - scope.seen, 0
  {
    hide *;
    reveal Current, Visited, Entered, Refused, EarlyRefusal, ParentCheck;
    ghost var start := io.fs();
    var status := Look(path, io, context);
    if status.Err? || !status.v.isDir {
      var missing := status.Err? && C.ResultErrno(status) == Errno.ENOENT;
      parts, failed := Excise(raw, path, top, false, 0, missing, io, context);
      blocks := failed;
      removal := Removal(path, start, io.fs(), parts, failed, blocks, []);
      return;
    }
    Proof.StatusKey(context, start, path, status);
    var why := EarlyRefusal(raw, path, top, scope, status.v);
    if why == NoRefusal {
      if raw.recursive && raw.preserveAll && top {
        var parent := Look(ChildPath(path, ".."), io, context);
        why := if parent.Err? then ParentRefusal
        else if parent.v.device != status.v.device then PreserveDeviceRefusal
        else NoRefusal;
      }
      assert ParentCheck(context, raw, top, start, path, status.v, why);
    }
    if why != NoRefusal {
      parts, failed, blocks := [Diag(RefusalText(path, why))], true, why == DeviceRefusal;
      removal := Removal(path, start, io.fs(), parts, failed, blocks, []);
      assert Refused(why, removal);
      return;
    }
    if !raw.recursive {
      parts, failed := Excise(raw, path, top, true, 0, false, io, context);
      blocks := failed;
      removal := Removal(path, start, io.fs(), parts, failed, blocks, []);
      assert Entered(context, raw, top, scope, status.v, removal);
      return;
    }
    var names, openError, readError := ReadDirectory(path, io, context);
    if openError != 0 || (readError != 0 && names == []) {
      parts, failed :=
        Excise(raw, path, top, true, if openError != 0 then openError else readError, false, io, context);
      blocks := failed;
      removal := Removal(path, start, io.fs(), parts, failed, blocks, []);
      assert Entered(context, raw, top, scope, status.v, removal);
      return;
    }
    var key := HostInodeKey(status.v.device, status.v.inode);
    assert key in universe && key !in scope.seen;
    var below := Scope(scope.rootKey, if top then status.v.device else scope.rootDevice, scope.seen + {key});
    assert universe - below.seen < universe - scope.seen;
    parts, failed, blocks, removal := Empty(raw, path, top, below, names, readError, io, context, universe);
    assert Entered(context, raw, top, scope, status.v, removal);
  }

  method Empty(
    raw: RmCmdRaw, path: Path, top: bool, scope: Scope, names: seq<string>, readError: int, io: BenchIO.IO,
    ghost context: Context, ghost universe: set<HostInodeKey>)
    returns (parts: seq<Part>, failed: bool, blocks: bool, ghost removal: Removal)
    requires Current(context, io)
    requires Proof.HostKeys(io.fs()) <= universe
    modifies io.fsRegion, io.dirHandlesRegion, io.statusObservationsRegion
    ensures Current(context, io)
    ensures removal.path == path && removal.before == old(io.fs()) && removal.after == io.fs()
    ensures removal.parts == parts && removal.failed == failed && removal.blocks == blocks
    ensures Emptied(context, raw, top, scope, names, readError, removal)
    ensures Proof.HostKeys(io.fs()) <= universe
    decreases universe - scope.seen, 1
  {
    hide *;
    reveal Current, Emptied, Linked, TraversalText;
    ghost var start := io.fs();
    ghost var children: seq<Removal> := [];
    parts := [];
    var anyFailed, anyBlocks := false, false;
    assert Printouts(children) == [] && AnyFailed(children) == false && AnyBlocks(children) == false by {
      reveal Printouts, Sequences.Concat, AnyFailed, AnyBlocks;
    }
    for i := 0 to |names|
      invariant Current(context, io)
      invariant Proof.HostKeys(io.fs()) <= universe
      invariant |children| == i && Linked(start, io.fs(), children)
      invariant forall j | 0 <= j < i ::
          children[j].path == ChildPath(path, names[j]) && Visited(context, raw, false, scope, children[j])
      invariant parts == Printouts(children)
      invariant anyFailed == AnyFailed(children) && anyBlocks == AnyBlocks(children)
    {
      var childParts, childFailed, childBlocks, child :=
        Remove(raw, ChildPath(path, names[i]), false, scope, io, context, universe);
      Proof.Extend(start, child.before, children, child);
      children := children + [child];
      parts := parts + childParts;
      anyFailed := anyFailed || childFailed;
      anyBlocks := anyBlocks || childBlocks;
    }
    ghost var walked := io.fs();
    if readError != 0 {
      var reason := io.GetCLocaleErrnoText(readError);
      parts := parts + [Diag("rm: traversal failed: " + Quote.SpecQuoteFBytes(Utf8.Encode(path)) + ": " +
                             Utf8.Encode(reason) + "\n")];
      failed, blocks := true, anyBlocks;
    } else if anyBlocks {
      failed, blocks := true, true;
    } else {
      var own, ownFailed := Excise(raw, path, top, true, 0, false, io, context);
      parts := parts + own;
      failed, blocks := anyFailed || ownFailed, ownFailed;
      assert Excision(context, raw, top, true, 0, false,
                      Removal(path, walked, io.fs(), own, ownFailed, ownFailed, []));
    }
    removal := Removal(path, start, io.fs(), parts, failed, blocks, children);
    assert Linked(removal.before, walked, removal.children);
  }

  method RemoveOperands(raw: RmCmdRaw, rootKey: HostInodeKey, io: BenchIO.IO, ghost context: Context)
    returns (report: Report)
    requires Current(context, io)
    modifies io.fsRegion, io.dirHandlesRegion, io.statusObservationsRegion
    ensures Current(context, io)
    ensures OperandsRemoved(context, raw, rootKey, old(io.fs()), io.fs(), report)
  {
    hide *;
    reveal Current, OperandsRemoved, Linked;
    ghost var start := io.fs();
    ghost var universe := Proof.HostKeys(io.fs());
    ghost var removals: seq<Removal> := [];
    var parts: seq<Part> := [];
    var anyFailed := false;
    assert Printouts(removals) == [] && AnyFailed(removals) == false by {
      reveal Printouts, Sequences.Concat, AnyFailed;
    }
    for i := 0 to |raw.operands|
      invariant Current(context, io)
      invariant Proof.HostKeys(io.fs()) <= universe
      invariant |removals| == i && Linked(start, io.fs(), removals)
      invariant forall j | 0 <= j < i ::
          OperandPath(raw.operands[j], removals[j].path) &&
          Visited(context, raw, true, Scope(rootKey, 0, {}), removals[j])
      invariant parts == Printouts(removals) && anyFailed == AnyFailed(removals)
    {
      var path := TrimOperand(raw.operands[i]);
      var operandParts, operandFailed, operandBlocks, removal :=
        Remove(raw, path, true, Scope(rootKey, 0, {}), io, context, universe);
      Proof.Extend(start, removal.before, removals, removal);
      removals := removals + [removal];
      parts := parts + operandParts;
      anyFailed := anyFailed || operandFailed;
    }
    report := Report(parts, if anyFailed then 1 else 0);
  }

  method FindHint(arguments: seq<string>, io: BenchIO.IO) returns (hint: Bytes)
    ensures Hint(io.trustedFilesystem(), io.fs(), arguments, hint)
  {
    for k := 0 to |arguments|
      invariant forall i | 0 <= i < k :: Suggested(io.trustedFilesystem(), io.fs(), arguments[i], false)
    {
      var argument := arguments[k];
      if |argument| > 1 && argument[0] == '-' {
        var found := io.PathExists(argument, false);
        assert Suggested(io.trustedFilesystem(), io.fs(), argument, found.Ok?);
        if found.Ok? {
          return HintText(argument);
        }
      }
    }
    hint := [];
  }

  method Prepare(raw: RmCmdRaw, io: BenchIO.IO) returns (report: Report)
    modifies io.fsRegion, io.dirHandlesRegion, io.statusObservationsRegion
    ensures PreparedSpec(raw, io, report)
  {
    hide HelpText, VersionText, RefusedModeText, Removed, Hint;
    match raw.mode
    case ModeHelp => return Printed(HelpText(), 0);
    case ModeVersion => return Printed(VersionText(), 0);
    case ModeUsageError(error, arguments) =>
      var hint := FindHint(arguments, io);
      return Rejected(CliText.OptionErrorText("rm", error) + hint + CliText.TryHelpText("rm"), 1);
    case ModeRun =>
      if raw.operands == [] {
        return if raw.force then Report([], 0) else Rejected(MissingOperandText(), 1);
      }
      ghost var context := Context(io.now(), io.trustedFilesystem(), io.statusObservations(),
                                   io.trustedNativeFailures(), io.dirHandles());
      ghost var start := io.fs();
      var rootKey := HostInodeKey(0, 0);
      if raw.recursive && raw.preserveRoot {
        var root := Look("/", io, context);
        if root.Err? {
          var reason := io.GetCLocaleErrnoText(C.ResultErrno(root));
          report := Rejected("rm: failed to get attributes of '/': " + Utf8.Encode(reason) + "\n", 1);
          assert Removed(context, raw, start, io.fs(), report) by {
            reveal Removed, RootAttributesText;
          }
          return;
        }
        rootKey := HostInodeKey(root.v.device, root.v.inode);
        report := RemoveOperands(raw, rootKey, io, context);
        assert Removed(context, raw, start, io.fs(), report) by {
          reveal Removed;
        }
        return;
      }
      report := RemoveOperands(raw, rootKey, io, context);
      assert Removed(context, raw, start, io.fs(), report) by {
        reveal Removed;
      }
    case _ => return Rejected(RefusedModeText(raw.mode), 1);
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

  method RunCore(raw: RmCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.fsRegion, io.dirHandlesRegion, io.statusObservationsRegion, io.stdoutRegion, io.stderrRegion
    ensures PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  {
    var prepared := Prepare(raw, io);
    exit := Print(prepared, io);
    report := prepared;
  }
}
