include "../Spec/MvSpec.dfy"
include "../Proof/MvProof.dfy"

module MvCore {
  import BenchIO
  import C = IOContract
  import Errno = Errnos
  import CliText
  import CliTypes
  import Utf8 = Utf8Semantics
  import Decimal
  import PathNames
  import opened BenchWorld
  import opened Emission
  import opened MvSchema
  import opened MvSpec
  import Proof = MvProof

  // `context` holds the observations of this run.
  ghost predicate Current(context: Context, io: BenchIO.IO)
    reads io.nowRegion, io.trustedFilesystemRegion, io.trustedNativeFailuresRegion, io.dirHandlesRegion,
          io.envRegion
  {
    context == Context(io.now(), io.trustedFilesystem(), io.statusObservations(), io.trustedNativeFailures(),
                       io.dirHandles(), io.env())
  }

  // ----- paths -----

  // The length of `text` without the slashes at its end.
  method TrimmedLength(text: string) returns (end: nat)
    ensures end <= |text|
    ensures PathNames.SlashesOnly(text[end..])
    ensures end == 0 || text[end - 1] != '/'
    ensures end == 0 <==> PathNames.SlashesOnly(text)
  {
    end := |text|;
    while end > 0 && text[end - 1] == '/'
      invariant end <= |text|
      invariant PathNames.SlashesOnly(text[end..])
    {
      end := end - 1;
    }
    if end == 0 {
      assert text[end..] == text;
    } else {
      assert text[end - 1] != '/';
    }
  }

  // `path` as what stands before its last component, that component and the slashes after it.
  method Split(path: string) returns (before: string, name: string, rest: string)
    ensures path == before + name + rest
    ensures SplitName(path, before, name)
    ensures PathNames.SlashesOnly(path) ==> name == "" && rest == ""
    ensures !PathNames.SlashesOnly(path) ==> PathNames.LastComponentSplit(path, before, name, rest)
  {
    var end := TrimmedLength(path);
    if end == 0 {
      return path, "", "";
    }
    var start := end - 1;
    while start > 0 && path[start - 1] != '/'
      invariant 0 <= start < end
      invariant '/' !in path[start..end]
    {
      start := start - 1;
    }
    before, name, rest := path[..start], path[start..end], path[end..];
    assert PathNames.LastComponentSplit(path, before, name, rest);
  }

  method BaseOf(path: string) returns (base: string)
    ensures BaseName(path, base)
  {
    var before, name, rest := Split(path);
    base := name;
  }

  method LastPartOf(path: string) returns (last: string)
    ensures LastPart(path, last)
  {
    var before, name, rest := Split(path);
    last := name + rest;
    assert before + last == path;
  }

  method Trim(path: string) returns (trimmed: string)
    ensures Trimmed(path, trimmed)
  {
    var end := TrimmedLength(path);
    if end == 0 {
      return path;
    }
    trimmed := path[..end];
    assert PathNames.WithoutTrailingSlashes(path, trimmed);
  }

  method PrefixOf(directory: string) returns (prefix: string)
    ensures DirectoryPrefix(directory, prefix)
  {
    var end := TrimmedLength(directory);
    if end == 0 {
      return directory;
    }
    assert PathNames.WithoutTrailingSlashes(directory, directory[..end]);
    prefix := directory[..end] + "/";
  }

  method StripOperand(raw: MvCmdRaw, operand: string) returns (used: string)
    ensures Operand(raw, operand, used)
  {
    if !raw.stripTrailingSlashes || operand == "" {
      return operand;
    }
    var end := TrimmedLength(operand);
    if end == 0 {
      return "/";
    }
    used := operand[..end];
    assert PathNames.WithoutTrailingSlashes(operand, used);
  }

  method BasenameOf(path: string) returns (base: string)
    ensures PathNames.BasenameRelation(path, base)
  {
    var before, name, rest := Split(path);
    if path == "" {
      return "";
    }
    if name == "" {
      assert PathNames.SlashesOnly(path);
      return "/";
    }
    base := name;
    assert PathNames.LastComponentSplit(path, before, base, rest);
  }

  method DirnameOf(path: string) returns (directory: string)
    ensures PathNames.DirnameRelation(path, directory)
  {
    var before, name, rest := Split(path);
    if path == "" {
      return ".";
    }
    if name == "" {
      assert PathNames.SlashesOnly(path);
      return "/";
    }
    assert PathNames.LastComponentSplit(path, before, name, rest);
    assert !PathNames.SlashesOnly(path);
    if before == "" {
      return ".";
    }
    var end := TrimmedLength(before);
    if end == 0 {
      return "/";
    }
    directory := before[..end];
    assert PathNames.WithoutTrailingSlashes(before, directory);
  }

  // ----- calls -----

  method Look(path: string, follow: bool, io: BenchIO.IO, ghost context: Context)
    returns (status: IOResult<FileTimeStatus>)
    requires Current(context, io)
    modifies io.statusObservationsRegion
    ensures Current(context, io)
    ensures Looked(context, io.fs(), path, follow, status)
  {
    ghost var ordinal := io.statusCursor();
    status := io.GetFileTimes(path, follow);
    assert status == C.ObservedFileTimesResultFields(context.statuses, context.failures, ordinal, io.fs(), path, follow);
  }

  method Rename(source: string, target: string, io: BenchIO.IO, ghost context: Context) returns (err: int)
    requires Current(context, io)
    modifies io.fsRegion
    ensures Current(context, io)
    ensures Renamed(context, old(io.fs()), source, target, io.fs(), err)
    ensures err != 0 ==> io.fs() == old(io.fs())
    ensures err == 0 ==> C.IsNonRootRawEntryPathFields(target)
  {
    var result := io.RenamePath(source, target);
    err := C.ResultErrno(result);
    ghost var ok := result.Ok?;
    assert C.RenamePathSpec(old(io.fs()), context.now, context.failures, io.fs(), source, target, ok, err);
    assert (ok <==> err == 0) && (!ok ==> io.fs() == old(io.fs())) &&
           (ok ==> C.IsNonRootRawEntryPathFields(target)) by {
      reveal C.RenamePathSpec;
      reveal C.RenamePathContractFields;
    }
  }

  method Link(source: string, target: string, io: BenchIO.IO, ghost context: Context) returns (err: int)
    requires Current(context, io)
    modifies io.fsRegion
    ensures Current(context, io)
    ensures LinkedTo(context, old(io.fs()), source, target, io.fs(), err)
  {
    var result := io.CreateHardLink(source, target, false);
    err := C.ResultErrno(result);
    assert C.CreateHardLinkSpec(old(io.fs()), context.now, context.trusted, io.fs(), source, target, result.Ok?, err);
  }

  method Unlink(path: string, io: BenchIO.IO, ghost context: Context) returns (err: int)
    requires Current(context, io)
    modifies io.fsRegion
    ensures Current(context, io)
    ensures Unlinked(context, old(io.fs()), path, io.fs(), err)
  {
    var result := io.UnlinkPath(path);
    err := C.ResultErrno(result);
    assert C.UnlinkPathSpec(old(io.fs()), context.now, context.trusted, io.fs(), path, result.Ok?, err);
  }

  method RenameNew(source: string, target: string, io: BenchIO.IO, ghost context: Context)
    returns (err: int, file: HostInodeKey)
    requires Current(context, io)
    modifies io.fsRegion, io.statusObservationsRegion
    ensures Current(context, io)
    ensures RenamedNew(context, old(io.fs()), source, target, io.fs(), err, file)
    ensures err != 0 ==> io.fs() == old(io.fs())
  {
    hide *;
    reveal Current, RenamedNew;
    file := HostInodeKey(0, 0);
    var entry := Trim(source);
    var found := Look(entry, false, io, context);
    if found.Err? {
      err := C.ResultErrno(found);
      return;
    }
    file := Key(found.v);
    var name := Trim(target);
    var there := Look(name, false, io, context);
    if there.Ok? {
      err := Errno.EEXIST;
    } else if C.ResultErrno(there) != Errno.ENOENT {
      err := C.ResultErrno(there);
    } else {
      err := Rename(source, target, io, context);
    }
  }

  method HardLink(earlier: string, destination: string, io: BenchIO.IO, ghost context: Context)
    returns (err: int, replaced: bool)
    requires Current(context, io)
    modifies io.fsRegion
    ensures Current(context, io)
    ensures HardLinked(context, old(io.fs()), earlier, destination, io.fs(), err, replaced)
  {
    hide *;
    reveal Current, HardLinked, Attempts;
    ghost var before := io.fs();
    var first := Link(earlier, destination, io, context);
    ghost var direct := io.fs();
    if first != Errno.EEXIST {
      err, replaced := first, false;
      return;
    }
    var parent, name, rest := Split(destination);
    var k: nat := 0;
    var temporary := parent + "CuTmp" + Decimal.NatText(0);
    Proof.TemporaryBeside(destination, parent, name, 0);
    Proof.UnchangedSame(direct);
    ghost var start := direct;
    ghost var taken: set<string> := {};
    var second := Link(earlier, temporary, io, context);
    while second == Errno.EEXIST && k < Attempts - 1
      invariant Current(context, io)
      invariant k < Attempts && |taken| == k
      invariant forall path | path in taken :: Proof.TemporaryBelow(parent, k, path)
      invariant forall path | path in taken :: Beside(destination, path) && Taken(context, direct, earlier, path)
      invariant temporary == parent + "CuTmp" + Decimal.NatText(k) && Beside(destination, temporary)
      invariant C.FailedFilesystemEffectFields(direct, start)
      invariant LinkedTo(context, start, earlier, temporary, io.fs(), second)
      decreases Attempts - k
    {
      Proof.FailedLink(context, start, earlier, temporary, io.fs(), second);
      Proof.UnchangedTwice(direct, start, io.fs());
      Proof.TakenName(context, direct, start, earlier, temporary, io.fs());
      Proof.TemporaryNew(parent, k, taken);
      taken := taken + {temporary};
      start := io.fs();
      k := k + 1;
      temporary := parent + "CuTmp" + Decimal.NatText(k);
      Proof.TemporaryBeside(destination, parent, name, k);
      second := Link(earlier, temporary, io, context);
    }
    ghost var linked := io.fs();
    if second == Errno.EEXIST {
      Proof.TakenName(context, direct, start, earlier, temporary, linked);
      Proof.TemporaryNew(parent, k, taken);
      taken := taken + {temporary};
      assert |taken| == Attempts;
    }
    replaced := false;
    if second != 0 {
      err := second;
      return;
    }
    err := Rename(temporary, destination, io, context);
    ghost var renamed := io.fs();
    var gone := Unlink(temporary, io, context);
    replaced := err == 0;
    assert Renamed(context, linked, temporary, destination, renamed, err);
    assert Unlinked(context, renamed, temporary, io.fs(), gone);
  }

  // ----- texts -----

  method CannotLine(what: Bytes, err: int, io: BenchIO.IO) returns (line: Bytes)
    ensures line == Cannot(what, err)
  {
    var reason := io.GetCLocaleErrnoText(err);
    line := "mv: " + what + ": " + Utf8.Encode(reason) + "\n";
  }

  method Conclude(
    settings: Settings, source: string, destination: string, name: string, backup: string, file: HostInodeKey,
    remember: bool, err: int, io: BenchIO.IO)
    returns (outcome: Outcome)
    ensures outcome == Concluded(settings, source, destination, name, backup, file, remember, err)
  {
    hide *;
    reveal Concluded;
    var record := [Record(file, name)];
    var kept := if remember then record else [];
    if err == 0 {
      var parts := [];
      if settings.verbose {
        parts := [Out("renamed " + Quoted(source) + " -> " + Named(settings, destination) +
                      (if backup == "" then [] else " (backup: " + Named(settings, backup) + ")") + "\n")];
      }
      return Outcome(parts, false, false, record, kept);
    }
    if err == Errno.EXDEV && !settings.noCopy {
      return Outcome([Diag(Unsupported(source, Shown(settings, destination)))], true, true, [], []);
    }
    var shown := Shown(settings, destination);
    var text: Bytes;
    if err == Errno.EINVAL {
      text := "mv: cannot move " + Quoted(source) + " to a subdirectory of itself, " + Quoted(shown) + "\n";
    } else if err in {Errno.EDQUOT, Errno.EEXIST, Errno.EISDIR, Errno.EMLINK, Errno.ENOSPC, ETXTBSY,
                      Errno.ENOTEMPTY} {
      text := CannotLine("cannot overwrite " + Quoted(shown), err, io);
    } else {
      text := CannotLine("cannot move " + Quoted(source) + " to " + Quoted(shown), err, io);
    }
    assert text == MoveFailureText(source, shown, err) by {
      reveal MoveFailureText;
    }
    outcome := Outcome([Diag(text)], true, false, [], if err == Errno.EINVAL then kept else []);
  }

  // ----- one source -----

  method Restore(
    settings: Settings, backup: string, destination: string, io: BenchIO.IO, ghost context: Context)
    returns (parts: seq<Part>)
    requires Current(context, io)
    modifies io.fsRegion
    ensures Current(context, io)
    ensures Restored(context, settings, old(io.fs()), backup, destination, io.fs(), parts)
  {
    hide *;
    reveal Current, Restored;
    if backup == "" {
      return [];
    }
    var err := Rename(backup, Reached(destination), io, context);
    if err != 0 {
      var line := CannotLine("cannot un-backup " + Named(settings, destination), err, io);
      parts := [Diag(line)];
    } else if settings.verbose {
      parts := [Out(Named(settings, backup) + " -> " + Named(settings, destination) + " (unbackup)\n")];
    } else {
      parts := [];
    }
  }

  method Preserve(
    settings: Settings, source: string, destination: string, earlier: string, backup: string, io: BenchIO.IO,
    ghost context: Context)
    returns (outcome: Outcome)
    requires Current(context, io)
    modifies io.fsRegion
    ensures Current(context, io)
    ensures Preserved(context, settings, source, destination, earlier, backup, old(io.fs()), io.fs(), outcome)
  {
    hide *;
    reveal Current, Preserved, Failed;
    ghost var before := io.fs();
    var err, replaced := HardLink(earlier, destination, io, context);
    ghost var linked := io.fs();
    assert HardLinked(context, before, earlier, destination, linked, err, replaced);
    if err != 0 {
      var line := CannotLine(
        "cannot create hard link " + Named(settings, destination) + " to " + Named(settings, earlier), err, io);
      assert line == CannotLinkText(Shown(settings, destination), Shown(settings, earlier), err) by {
        reveal CannotLinkText, Named;
      }
      var undone := Restore(settings, backup, destination, io, context);
      outcome := Failed([Diag(line)] + undone);
      return;
    }
    var gone := Unlink(source, io, context);
    var parts := [];
    if settings.verbose && replaced {
      parts := [Out(RemovedText(Shown(settings, destination)))];
    }
    if gone != 0 {
      var line := CannotLine("cannot remove " + Quoted(source), gone, io);
      parts := parts + [Diag(line)];
    } else if settings.verbose {
      parts := parts + [Out(RemovedText(source))];
    }
    outcome := Outcome(parts, gone != 0, false, [], []);
    assert Unlinked(context, linked, source, io.fs(), gone);
  }

  // The name under which an earlier source remembered the file.
  method Recall(history: seq<Outcome>, file: HostInodeKey) returns (found: bool, name: string)
    ensures found ==> Remembered(history, file, name)
    ensures !found ==> forall other :: !Remembered(history, file, other)
  {
    for i := 0 to |history|
      invariant forall k, other | 0 <= k < i :: Record(file, other) !in history[k].kept
    {
      var kept := history[i].kept;
      for j := 0 to |kept|
        invariant forall l, other | 0 <= l < j :: kept[l] != Record(file, other)
      {
        if kept[j].file == file {
          assert kept[j] == Record(file, kept[j].name);
          return true, kept[j].name;
        }
      }
    }
    return false, "";
  }

  method Place(
    settings: Settings, history: seq<Outcome>, source: string, destination: string, name: string,
    status: FileTimeStatus, tried: int, backup: string, io: BenchIO.IO, ghost context: Context)
    returns (outcome: Outcome)
    requires Current(context, io)
    modifies io.fsRegion
    ensures Current(context, io)
    ensures Placed(context, settings, history, source, destination, name, status, tried, backup, old(io.fs()),
                   io.fs(), outcome)
  {
    hide *;
    reveal Current, Placed, Failed;
    var file := Key(status);
    var found, earlier := Recall(history, file);
    if found {
      var sibling := Sibling(destination, name, earlier);
      if !status.isDir {
        outcome := Preserve(settings, source, destination, sibling, backup, io, context);
      } else if earlier == name {
        outcome := Outcome(
          [Diag("mv: warning: source directory " + Quoted(source) + " specified more than once\n")],
          false, false, [], []);
      } else {
        var undone := Restore(settings, backup, destination, io, context);
        outcome := Failed(
          [Diag("mv: will not create hard link " + Named(settings, destination) + " to directory " +
                Named(settings, sibling) + "\n")] + undone);
      }
      assert Remembered(history, file, earlier);
      return;
    }
    var remember := status.isDir || status.linkCount > 1;
    if tried == Errno.EEXIST {
      ghost var before := io.fs();
      var err := Rename(source, Reached(destination), io, context);
      ghost var renamed := io.fs();
      assert Renamed(context, before, source, Reached(destination), renamed, err);
      if err == Errno.EXDEV && !settings.noCopy {
        var undone := Restore(settings, backup, destination, io, context);
        outcome := Outcome(
          [Diag(Unsupported(source, Shown(settings, destination)))] + undone, true, true, [], []);
      } else {
        outcome := Conclude(settings, source, destination, name, backup, file, remember, err, io);
      }
    } else {
      outcome := Conclude(settings, source, destination, name, backup, file, remember, tried, io);
    }
  }

  method KeepOlder(
    settings: Settings, history: seq<Outcome>, destination: string, name: string, file: HostInodeKey,
    io: BenchIO.IO, ghost context: Context)
    returns (outcome: Outcome)
    requires Current(context, io)
    modifies io.fsRegion
    ensures Current(context, io)
    ensures Older(context, settings, history, destination, name, file, old(io.fs()), io.fs(), outcome)
  {
    hide *;
    reveal Current, Older, Failed, SkippedParts;
    var skipped := if settings.debug then [Out("skipped " + Named(settings, destination) + "\n")] else [];
    var found, earlier := Recall(history, file);
    if !found {
      return Outcome(skipped, false, false, [], [Record(file, name)]);
    }
    ghost var before := io.fs();
    var sibling := Sibling(destination, name, earlier);
    var err, replaced := HardLink(sibling, destination, io, context);
    if err != 0 {
      var line := CannotLine(
        "cannot create hard link " + Named(settings, destination) + " to " + Named(settings, sibling), err, io);
      assert line == CannotLinkText(Shown(settings, destination), Shown(settings, sibling), err) by {
        reveal CannotLinkText, Named;
      }
      outcome := Failed([Diag(line)]);
    } else {
      var parts := [];
      if settings.verbose && replaced {
        parts := [Out(RemovedText(Shown(settings, destination)))];
      }
      outcome := Outcome(parts + skipped, false, false, [], []);
    }
    assert Remembered(history, file, earlier);
    assert HardLinked(context, before, sibling, destination, io.fs(), err, replaced);
  }

  method Compare(a: string, b: string, io: BenchIO.IO, ghost context: Context) returns (verdict: Verdict)
    requires Current(context, io)
    modifies io.statusObservationsRegion
    ensures Current(context, io)
    ensures ByName(context, io.fs(), a, b, verdict)
  {
    hide *;
    reveal Current, ByName;
    var left := BasenameOf(a);
    var right := BasenameOf(b);
    if left != right {
      return Distinct;
    }
    var from := DirnameOf(a);
    var to := DirnameOf(b);
    var first := Look(from, false, io, context);
    if first.Err? {
      return Stuck(from, C.ResultErrno(first));
    }
    var second := Look(to, false, io, context);
    verdict := if second.Err? then Stuck(to, C.ResultErrno(second))
    else if Key(first.v) == Key(second.v) then OneFile
    else Distinct;
  }

  method Follow(source: string, file: HostInodeKey, io: BenchIO.IO, ghost context: Context)
    returns (verdict: Verdict)
    requires Current(context, io)
    modifies io.statusObservationsRegion
    ensures Current(context, io)
    ensures Referent(context, io.fs(), source, file, verdict)
  {
    hide *;
    reveal Current, Referent;
    var followed := Look(source, true, io, context);
    verdict := if followed.Ok? && Key(followed.v) == file then OneFile else Distinct;
  }

  method Judge(
    settings: Settings, source: string, destination: string, status: FileTimeStatus, there: FileTimeStatus,
    io: BenchIO.IO, ghost context: Context)
    returns (verdict: Verdict)
    requires Current(context, io)
    modifies io.statusObservationsRegion
    ensures Current(context, io)
    ensures Judged(context, settings, io.fs(), source, destination, status, there, verdict)
  {
    hide *;
    reveal Current, Judged;
    var same := Key(status) == Key(there);
    var links := status.isSymlink && there.isSymlink;
    if settings.backup != BackupOff {
      if !same && !links {
        return Distinct;
      }
      verdict := Compare(source, destination, io, context);
      return;
    }
    if links {
      if same {
        return OneFile;
      }
      verdict := Compare(source, destination, io, context);
      return;
    }
    if there.isSymlink {
      return Distinct;
    }
    if !status.isSymlink {
      return if same then OneFile else Distinct;
    }
    if there.linkCount <= 1 {
      verdict := Follow(source, Key(there), io, context);
      return;
    }
    var resolved := io.ResolvePathIdentity(source);
    ghost var ok, path, err := resolved.Ok?, C.ResultValue(resolved, ""), C.ResultErrno(resolved);
    assert C.ResolvePathIdentitySpec(io.fs(), context.failures, source, ok, path, err);
    if resolved.Ok? {
      verdict := Compare(resolved.v, destination, io, context);
      assert path == resolved.v by {
        reveal C.ResultValue;
      }
    } else {
      verdict := Follow(source, Key(there), io, context);
    }
  }

  method Doubt(
    settings: Settings, source: string, destination: string, name: string, file: HostInodeKey, io: BenchIO.IO,
    ghost context: Context)
    returns (doubtful: bool)
    requires Current(context, io)
    modifies io.statusObservationsRegion
    ensures Current(context, io)
    ensures SourceIsBackup(context, settings, io.fs(), source, destination, name, file, doubtful)
  {
    hide *;
    reveal Current, SourceIsBackup;
    if settings.backup == BackupNumbered {
      return false;
    }
    var last := LastPartOf(source);
    var target := LastPartOf(name);
    if last != target + settings.suffix {
      return false;
    }
    var there := Look(destination + settings.suffix, true, io, context);
    doubtful := there.Ok? && Key(there.v) == file;
  }

  method Crosses(settings: Settings, source: string, destination: string, io: BenchIO.IO, ghost context: Context)
    returns (crosses: bool)
    requires Current(context, io)
    modifies io.fsRegion
    ensures Current(context, io)
    ensures CrossesDevices(context, settings, old(io.fs()), source, destination, crosses)
    ensures io.fs() == old(io.fs())
  {
    hide *;
    reveal Current, CrossesDevices;
    if settings.noCopy {
      return false;
    }
    var directory := DirnameOf(destination);
    var err := Rename(source, directory + "/.", io, context);
    Proof.DotEntry(directory);
    assert err != 0;
    crosses := err == Errno.EXDEV;
  }

  method ReadDirectory(path: string, io: BenchIO.IO, ghost context: Context)
    returns (names: seq<string>, openError: int, readError: int)
    requires Current(context, io)
    modifies io.dirHandlesRegion
    ensures Current(context, io)
    ensures Listing(context, io.fs(), path, names, openError, readError)
  {
    hide *;
    reveal Current, Listing, Gave, C.ResultErrno, C.ResultValue, C.IOErrorErrno;
    ghost var handles := io.dirHandles();
    var result := io.OpenDir(path, false);
    names, openError, readError := [], 0, 0;
    if result.Err? {
      openError := C.ResultErrno(result);
      assert openError != 0 by {
        reveal C.OpenDirSpec, C.OpenDirContractFields, C.OpenDirOutcomeFields, C.NativeErrnoFields, Errno.EINVAL;
      }
      assert C.OpenDirSpec(io.fs(), context.handles, context.failures, io.dirHandles(), path, false, false, 0,
                           openError);
      assert io.dirHandles() == handles by {
        reveal C.OpenDirSpec, C.OpenDirContractFields;
      }
      return;
    }
    var handle := result.v;
    ghost var first := io.dirHandles();
    assert C.OpenDirSpec(io.fs(), context.handles, context.failures, first, path, false, true, handle, 0);
    assert handle !in handles && handle in first && first == handles[handle := first[handle]] by {
      reveal C.OpenDirSpec, C.OpenDirContractFields;
    }
    assert C.OpenDirectoryUnchangedFields(io.fs(), io.dirHandles(), io.directoryOrigins(), handle) by {
      reveal C.OpenDirectoryUnchangedFields, C.OpenDirSpec, C.OpenDirContractFields;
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
      assert C.OpenDirectoryUnchangedFields(io.fs(), io.dirHandles(), io.directoryOrigins(), handle) by {
        reveal C.OpenDirectoryUnchangedFields, C.ReadDirSpec, C.ReadDirContractFields;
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

  // Whether `name` is base.~N~, and N.
  method BackupNumber(name: string, base: string) returns (numbered: bool, number: nat)
    ensures numbered ==> number >= 1 && name == PathNames.NumberedBackupPath(base, number)
    ensures !numbered ==> forall n: nat | n >= 1 :: name != PathNames.NumberedBackupPath(base, n)
  {
    Proof.BackupName(name, base);
    var start := |base| + 2;
    number := 0;
    if !(|name| > start + 1 && name[..start] == base + ".~" && name[|name| - 1] == '~' && name[start] != '0') {
      return false, 0;
    }
    var digits := name[start..|name| - 1];
    for i := 0 to |digits|
      invariant forall j | 0 <= j < i :: '0' <= digits[j] <= '9'
      invariant number == Proof.DigitsValue(digits[..i])
    {
      if !('0' <= digits[i] <= '9') {
        return false, 0;
      }
      assert digits[..i + 1][..i] == digits[..i];
      number := number * 10 + (digits[i] as int - '0' as int);
    }
    assert digits[..|digits|] == digits;
    numbered := true;
  }

  method NextNumberIn(names: seq<string>, base: string) returns (next: nat)
    ensures NextNumber(names, base, next)
  {
    hide PathNames.NumberedBackupPath;
    next := 1;
    for i := 0 to |names|
      invariant next >= 1
      invariant next > 1 ==> PathNames.NumberedBackupPath(base, next - 1) in names[..i]
      invariant forall n: nat | n >= next :: PathNames.NumberedBackupPath(base, n) !in names[..i]
    {
      var numbered, number := BackupNumber(names[i], base);
      assert names[..i + 1] == names[..i] + [names[i]];
      if numbered {
        forall n: nat | PathNames.NumberedBackupPath(base, n) == names[i]
          ensures n == number
        {
          Proof.SameNumber(base, n, number);
        }
        if number >= next {
          next := number + 1;
        }
      }
    }
    assert names[..|names|] == names;
  }

  method MoveAside(settings: Settings, destination: string, io: BenchIO.IO, ghost context: Context)
    returns (backup: string, err: int, long: bool)
    requires Current(context, io)
    modifies io.fsRegion, io.statusObservationsRegion, io.dirHandlesRegion
    ensures Current(context, io)
    ensures MovedAside(context, settings, old(io.fs()), destination, backup, io.fs(), err, long)
  {
    hide *;
    reveal Current, MovedAside;
    ghost var before := io.fs();
    long := false;
    var trimmed := Trim(destination);
    if settings.backup == BackupSimple {
      backup := trimmed + settings.suffix;
      err := Rename(destination, backup, io, context);
      return;
    }
    var parent, base, rest := Split(destination);
    var names, openError, readError := ReadDirectory(parent + ".", io, context);
    assert io.fs() == before;
    if openError == 0 && readError != 0 {
      return "", readError, false;
    }
    var next := NextNumberIn(names, base);
    var simple := settings.backup == BackupExisting && next == 1;
    backup := if simple then trimmed + settings.suffix else PathNames.NumberedBackupPath(trimmed, next);
    var last := BaseOf(backup);
    long := !AsLongAsBefore(next) && |Utf8.Encode(last)| > 254;
    if long {
      err := 0;
    } else if simple {
      err := Rename(destination, backup, io, context);
    } else {
      var file;
      err, file := RenameNew(destination, backup, io, context);
    }
  }

  method BackUp(
    settings: Settings, history: seq<Outcome>, source: string, destination: string, name: string,
    status: FileTimeStatus, io: BenchIO.IO, ghost context: Context)
    returns (outcome: Outcome)
    requires Current(context, io)
    modifies io.fsRegion, io.statusObservationsRegion, io.dirHandlesRegion
    ensures Current(context, io)
    ensures BackedUp(context, settings, history, source, destination, name, status, old(io.fs()), io.fs(), outcome)
  {
    hide *;
    reveal Current, BackedUp, Failed;
    ghost var before := io.fs();
    var doubtful := Doubt(settings, source, destination, name, Key(status), io, context);
    assert SourceIsBackup(context, settings, before, source, destination, name, Key(status), doubtful);
    if doubtful {
      outcome := Failed(
        [Diag("mv: backing up " + Named(settings, destination) + " might destroy source;  " + Quoted(source) +
              " not moved\n")]);
      return;
    }
    if name == "" {
      outcome := Place(settings, history, source, destination, name, status, Errno.EEXIST, "", io, context);
      return;
    }
    var crosses := Crosses(settings, source, destination, io, context);
    assert CrossesDevices(context, settings, before, source, destination, crosses);
    if crosses {
      outcome := Outcome([Diag(Unsupported(source, Shown(settings, destination)))], true, true, [], []);
      return;
    }
    var backup, err, long := MoveAside(settings, destination, io, context);
    ghost var aside := io.fs();
    assert MovedAside(context, settings, before, destination, backup, aside, err, long);
    if long {
      outcome := Failed(
        [Diag(CliText.NotSupportedText("mv", "shortening the backup name of " + Named(settings, destination)))]);
      return;
    }
    if err != 0 && (err != Errno.ENOENT || backup == "") {
      var line := CannotLine("cannot backup " + Named(settings, destination), err, io);
      outcome := Failed([Diag(line)]);
      return;
    }
    outcome := Place(settings, history, source, destination, name, status, Errno.EEXIST,
                     if err == 0 then backup else "", io, context);
  }

  method Decline(settings: Settings, destination: string) returns (outcome: Outcome)
    ensures outcome == Declined(settings, destination)
  {
    if settings.update == UpdateNoneFail {
      return Failed([Diag("mv: not replacing " + Named(settings, destination) + "\n")]);
    }
    outcome := Outcome(SkippedParts(settings, destination), false, false, [], []);
  }

  method Replace(
    settings: Settings, history: seq<Outcome>, source: string, destination: string, name: string,
    status: FileTimeStatus, there: FileTimeStatus, io: BenchIO.IO, ghost context: Context)
    returns (outcome: Outcome)
    requires Current(context, io)
    modifies io.fsRegion, io.statusObservationsRegion, io.dirHandlesRegion
    ensures Current(context, io)
    ensures Replaced(context, settings, history, source, destination, name, status, there, old(io.fs()), io.fs(),
                     outcome)
  {
    hide *;
    reveal Current, Replaced, Failed;
    ghost var before := io.fs();
    if settings.update == UpdateNone || settings.update == UpdateNoneFail {
      outcome := Decline(settings, destination);
      return;
    }
    var verdict := Judge(settings, source, Reached(destination), status, there, io, context);
    assert Judged(context, settings, before, source, Reached(destination), status, there, verdict);
    if verdict.Stuck? {
      var line := CannotLine(Utf8.Encode(verdict.directory), verdict.err, io);
      outcome := Outcome([Diag(line)], true, true, [], []);
      return;
    }
    if verdict.OneFile? {
      outcome := Failed(
        [Diag("mv: " + Quoted(source) + " and " + Named(settings, destination) + " are the same file\n")]);
      return;
    }
    if settings.update == UpdateOlder && !status.isDir && NotOlder(there, status) {
      outcome := KeepOlder(settings, history, destination, name, Key(status), io, context);
      return;
    }
    if status.isDir != there.isDir && settings.backup == BackupOff {
      var text := if status.isDir then
        "mv: cannot overwrite non-directory " + Named(settings, destination) + " with directory " +
        Quoted(source) + "\n"
      else
        "mv: cannot overwrite directory " + Named(settings, destination) + " with non-directory " +
        Quoted(source) + "\n";
      outcome := Failed([Diag(text)]);
      return;
    }
    if !there.isDir && settings.backup != BackupNumbered && JustCreated(history, name, Key(there)) {
      outcome := Failed(
        [Diag("mv: will not overwrite just-created " + Named(settings, destination) + " with " + Quoted(source) +
              "\n")]);
      return;
    }
    var base := BaseOf(source);
    var backs := settings.backup != BackupOff && base != "." && base != "..";
    Proof.OneBase(source, base);
    if backs {
      outcome := BackUp(settings, history, source, destination, name, status, io, context);
    } else {
      outcome := Place(settings, history, source, destination, name, status, Errno.EEXIST, "", io, context);
    }
  }

  method Handle(
    settings: Settings, history: seq<Outcome>, source: string, destination: string, name: string, tried: int,
    file: HostInodeKey, io: BenchIO.IO, ghost context: Context)
    returns (outcome: Outcome)
    requires Current(context, io)
    modifies io.fsRegion, io.statusObservationsRegion, io.dirHandlesRegion
    ensures Current(context, io)
    ensures Handled(context, settings, history, source, destination, name, tried, file, old(io.fs()), io.fs(),
                    outcome)
  {
    hide *;
    reveal Current, Handled, Failed;
    ghost var before := io.fs();
    if tried == 0 {
      outcome := Conclude(settings, source, destination, name, "", file, false, 0, io);
      return;
    }
    if tried == Errno.EEXIST && (settings.update == UpdateNone || settings.update == UpdateNoneFail) {
      outcome := Decline(settings, destination);
      return;
    }
    var found := Look(source, false, io, context);
    assert Looked(context, before, source, false, found);
    if found.Err? {
      var line := CannotLine("cannot stat " + Quoted(source), C.ResultErrno(found), io);
      outcome := Failed([Diag(line)]);
      return;
    }
    var there := Look(Reached(destination), false, io, context);
    assert Looked(context, before, Reached(destination), false, there);
    if there.Ok? {
      outcome := Replace(settings, history, source, destination, name, found.v, there.v, io, context);
    } else if C.ResultErrno(there) != Errno.ENOENT {
      var line := CannotLine("cannot stat " + Named(settings, destination), C.ResultErrno(there), io);
      outcome := Failed([Diag(line)]);
    } else {
      outcome := Place(settings, history, source, destination, name, found.v, tried, "", io, context);
    }
  }

  method MoveSource(
    settings: Settings, history: seq<Outcome>, source: string, destination: string, name: string, io: BenchIO.IO,
    ghost context: Context)
    returns (outcome: Outcome)
    requires Current(context, io)
    modifies io.fsRegion, io.statusObservationsRegion, io.dirHandlesRegion
    ensures Current(context, io)
    ensures Step(context, settings, history, source, destination, name, old(io.fs()), io.fs(), outcome)
  {
    hide *;
    reveal Current, Step;
    ghost var before := io.fs();
    var tried, file := RenameNew(source, Reached(destination), io, context);
    ghost var renamed := io.fs();
    assert RenamedNew(context, before, source, Reached(destination), renamed, tried, file);
    outcome := Handle(settings, history, source, destination, name, tried, file, io, context);
  }

  // ----- the run -----

  // The variables of the environment that mv reads.
  method Environment(io: BenchIO.IO) returns (env: map<string, string>)
    ensures forall key | key in {"VERSION_CONTROL", "SIMPLE_BACKUP_SUFFIX"} ::
              (key in env <==> key in io.env()) && (key in env ==> env[key] == io.env()[key])
  {
    env := map[];
    var control := io.GetEnv("VERSION_CONTROL");
    if control.Ok? {
      env := env["VERSION_CONTROL" := control.v];
    }
    var suffix := io.GetEnv("SIMPLE_BACKUP_SUFFIX");
    if suffix.Ok? {
      env := env["SIMPLE_BACKUP_SUFFIX" := suffix.v];
    }
  }

  method Configure(raw: MvCmdRaw, env: map<string, string>) returns (settings: Settings)
    requires BackupRefusal(env, raw) == []
    ensures Configured(env, raw, settings) && settings.prefix == "" && settings.there == ""
  {
    var given := if raw.backupSuffix.Some? then raw.backupSuffix.value
    else if "SIMPLE_BACKUP_SUFFIX" in env then env["SIMPLE_BACKUP_SUFFIX"]
    else "";
    var end := TrimmedLength(given);
    Proof.PlainName(given, end);
    var suffix := if end > 0 && '/' !in given[..end] then given else "~";
    var control := Control(env, raw);
    var backup := if raw.makeBackups && control.WordMatched? then control.meaning else BackupOff;
    settings := Settings(raw.verbose || raw.debug, raw.debug, Update(raw), raw.noCopy, backup, suffix, "", "");
  }

  // Whether every component of `path` keeps its meaning while mv renames.
  method GoesDown(path: string, io: BenchIO.IO, ghost context: Context) returns (downward: bool)
    requires Current(context, io)
    modifies io.statusObservationsRegion
    ensures Current(context, io)
    ensures Downward(context, io.fs(), path, downward)
  {
    hide *;
    reveal Current, Downward, ComponentEnd;
    var end := 0;
    while end < |path|
      invariant end <= |path|
      invariant Current(context, io)
      invariant forall k: nat {:trigger ComponentEnd(path, k)} | k <= end && ComponentEnd(path, k) ::
                  Fixed(context, io.fs(), path[..k], true)
      decreases |path| - end
    {
      end := end + 1;
      if path[end - 1] != '/' && (end == |path| || path[end] == '/') {
        var part := path[..end];
        var last := BaseOf(part);
        var status := Look(part, false, io, context);
        var fixed := status.Ok? && !status.v.isSymlink && last != "..";
        Proof.OneBase(part, last);
        assert Fixed(context, io.fs(), part, fixed) by {
          reveal Fixed;
        }
        if !fixed {
          assert ComponentEnd(path, end);
          return false;
        }
      }
    }
    return true;
  }

  // The start of the paths through which mv reaches the files of the target directory.
  method Reach(directory: string, prefix: string, io: BenchIO.IO, ghost context: Context)
    returns (there: CliTypes.OptionalString)
    requires Current(context, io)
    requires DirectoryPrefix(directory, prefix)
    modifies io.statusObservationsRegion
    ensures Current(context, io)
    ensures Reaches(context, io.fs(), directory, prefix, there)
  {
    hide *;
    reveal Current, Reaches;
    var downward := GoesDown(directory, io, context);
    if downward {
      return CliTypes.Some(prefix);
    }
    var resolved := io.ResolvePathIdentity(directory);
    ghost var ok, physical, err := resolved.Ok?, C.ResultValue(resolved, ""), C.ResultErrno(resolved);
    assert C.ResolvePathIdentitySpec(io.fs(), context.failures, directory, ok, physical, err);
    if resolved.Err? {
      return CliTypes.None;
    }
    assert physical == resolved.v by {
      reveal C.ResultValue;
    }
    var start := PrefixOf(resolved.v);
    there := CliTypes.Some(start);
  }

  method MoveInto(raw: MvCmdRaw, directory: string, operands: seq<string>, io: BenchIO.IO, ghost context: Context)
    returns (report: Report)
    requires Current(context, io)
    modifies io.fsRegion, io.statusObservationsRegion, io.dirHandlesRegion
    ensures Current(context, io)
    ensures Into(context, raw, directory, operands, old(io.fs()), io.fs(), report)
  {
    hide *;
    reveal Current, Into;
    var env := Environment(io);
    Proof.SameEnvironment(env, context.env, raw);
    var refusal := BackupRefusal(env, raw);
    if refusal != [] {
      return Rejected(refusal, 1);
    }
    var prefix := PrefixOf(directory);
    var there := Reach(directory, prefix, io, context);
    ghost var reached := io.fs();
    assert Reaches(context, old(io.fs()), directory, prefix, there);
    if there.None? {
      return Rejected(UnreachedText(directory), 1);
    }
    var settings := Configure(raw, env);
    assert Configured(env, raw, settings.(prefix := prefix, there := there.value)) by {
      reveal Configured;
    }
    settings := settings.(prefix := prefix, there := there.value);
    var outcomes: seq<Outcome> := [];
    ghost var states: seq<FileSystem> := [io.fs()];
    var parts: seq<Part> := [];
    var failed, stopped := false, false;
    Proof.NoOutcomes();
    while |outcomes| < |operands| && !stopped
      invariant Current(context, io)
      invariant |outcomes| <= |operands| && |states| == |outcomes| + 1
      invariant states[0] == old(io.fs()) && states[|outcomes|] == io.fs()
      invariant forall k {:trigger outcomes[..k]} | 0 <= k < |outcomes| ::
                  Entered(context, settings, raw, outcomes[..k], operands[k], states[k], states[k + 1], outcomes[k])
      invariant forall k | 0 <= k < |outcomes| - 1 :: !outcomes[k].stops
      invariant stopped <==> outcomes != [] && outcomes[|outcomes| - 1].stops
      invariant parts == Printouts(outcomes) && failed == AnyFailed(outcomes)
      decreases |operands| - |outcomes|
    {
      var i := |outcomes|;
      ghost var before := io.fs();
      var source := StripOperand(raw, operands[i]);
      var name := BaseOf(source);
      var outcome := MoveSource(settings, outcomes, source, settings.there + name, name, io, context);
      assert Entered(context, settings, raw, outcomes, operands[i], before, io.fs(), outcome) by {
        reveal Entered;
      }
      Proof.Appended(outcomes, outcome);
      Proof.Extended(outcomes, outcome);
      outcomes := outcomes + [outcome];
      states := states + [io.fs()];
      parts := parts + outcome.parts;
      failed := failed || outcome.failed;
      stopped := outcome.stops;
    }
    report := Report(parts, if failed then 1 else 0);
    assert Configured(context.env, raw, settings);
  }

  method MoveOnto(raw: MvCmdRaw, tried: int, file: HostInodeKey, io: BenchIO.IO, ghost context: Context)
    returns (report: Report)
    requires Current(context, io)
    requires |raw.operands| == 2
    modifies io.fsRegion, io.statusObservationsRegion, io.dirHandlesRegion
    ensures Current(context, io)
    ensures Onto(context, raw, tried, file, old(io.fs()), io.fs(), report)
  {
    hide *;
    reveal Current, Onto;
    var env := Environment(io);
    Proof.SameEnvironment(env, context.env, raw);
    var refusal := BackupRefusal(env, raw);
    if refusal != [] {
      return Rejected(refusal, 1);
    }
    var settings := Configure(raw, env);
    var source := StripOperand(raw, raw.operands[0]);
    var destination := StripOperand(raw, raw.operands[1]);
    var outcome := Handle(settings, [], source, destination, destination, tried, file, io, context);
    report := Report(outcome.parts, if outcome.failed then 1 else 0);
    assert Configured(context.env, raw, settings);
  }

  method MoveDestination(raw: MvCmdRaw, io: BenchIO.IO, ghost context: Context) returns (report: Report)
    requires Current(context, io)
    requires |raw.operands| == 2
    modifies io.fsRegion, io.statusObservationsRegion, io.dirHandlesRegion
    ensures Current(context, io)
    ensures OntoDestination(context, raw, old(io.fs()), io.fs(), report)
  {
    hide *;
    reveal Current, OntoDestination;
    var env := Environment(io);
    Proof.SameEnvironment(env, context.env, raw);
    var refusal := BackupRefusal(env, raw);
    if refusal != [] {
      return Rejected(refusal, 1);
    }
    var settings := Configure(raw, env);
    var source := StripOperand(raw, raw.operands[0]);
    var destination := StripOperand(raw, raw.operands[1]);
    var outcome := MoveSource(settings, [], source, destination, destination, io, context);
    report := Report(outcome.parts, if outcome.failed then 1 else 0);
    assert Configured(context.env, raw, settings);
  }

  method OpenDirectoryOperand(path: string, io: BenchIO.IO, ghost context: Context) returns (err: int)
    requires Current(context, io)
    modifies io.statusObservationsRegion
    ensures Current(context, io)
    ensures Opened(context, io.fs(), path, err)
  {
    hide *;
    reveal Current, Opened;
    var status := Look(path, true, io, context);
    err := if status.Err? then C.ResultErrno(status) else if status.v.isDir then 0 else Errno.ENOTDIR;
  }

  method MoveTwo(raw: MvCmdRaw, io: BenchIO.IO, ghost context: Context) returns (report: Report)
    requires Current(context, io)
    requires |raw.operands| == 2
    modifies io.fsRegion, io.statusObservationsRegion, io.dirHandlesRegion
    ensures Current(context, io)
    ensures TwoOperands(context, raw, old(io.fs()), io.fs(), report)
  {
    hide *;
    reveal Current, TwoOperands;
    ghost var before := io.fs();
    var tried, file := RenameNew(raw.operands[0], raw.operands[1], io, context);
    ghost var renamed := io.fs();
    assert RenamedNew(context, before, raw.operands[0], raw.operands[1], renamed, tried, file);
    if tried == 0 {
      report := MoveOnto(raw, tried, file, io, context);
      return;
    }
    var err := OpenDirectoryOperand(raw.operands[1], io, context);
    assert Opened(context, renamed, raw.operands[1], err);
    if err == 0 {
      report := MoveInto(raw, raw.operands[1], raw.operands[..1], io, context);
    } else {
      report := MoveOnto(raw, tried, file, io, context);
    }
  }

  method Run(raw: MvCmdRaw, io: BenchIO.IO, ghost context: Context) returns (report: Report)
    requires Current(context, io)
    modifies io.fsRegion, io.statusObservationsRegion, io.dirHandlesRegion
    ensures Current(context, io)
    ensures Ran(context, raw, old(io.fs()), io.fs(), report)
  {
    hide *;
    reveal Current, Ran;
    var count := |raw.operands|;
    if count == 0 || (count == 1 && raw.targetDirectory.None?) {
      return Rejected(MissingOperandText(raw.operands), 1);
    }
    if raw.noTargetDirectory {
      if raw.targetDirectory.Some? {
        return Rejected("mv: cannot combine --target-directory (-t) and --no-target-directory (-T)\n", 1);
      }
      if count > 2 {
        return Rejected(UsageText("extra operand " + Quoted(raw.operands[2])), 1);
      }
      report := MoveDestination(raw, io, context);
      return;
    }
    ghost var before := io.fs();
    if raw.targetDirectory.Some? {
      var directory := raw.targetDirectory.value;
      var err := OpenDirectoryOperand(directory, io, context);
      assert Opened(context, before, directory, err);
      if err != 0 {
        var line := CannotLine("target directory " + Quoted(directory), err, io);
        return Rejected(line, 1);
      }
      report := MoveInto(raw, directory, raw.operands, io, context);
      return;
    }
    if count == 2 {
      report := MoveTwo(raw, io, context);
      return;
    }
    var directory := raw.operands[count - 1];
    var err := OpenDirectoryOperand(directory, io, context);
    assert Opened(context, before, directory, err);
    if err != 0 {
      var line := CannotLine("target " + Quoted(directory), err, io);
      return Rejected(line, 1);
    }
    report := MoveInto(raw, directory, raw.operands[..count - 1], io, context);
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

  method RunCore(raw: MvCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.fsRegion, io.dirHandlesRegion, io.statusObservationsRegion, io.stdoutRegion, io.stderrRegion
    ensures PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  {
    ghost var context := Context(io.now(), io.trustedFilesystem(), io.statusObservations(),
                                 io.trustedNativeFailures(), io.dirHandles(), io.env());
    var result: Report;
    match raw.mode {
      case ModeRun =>
        result := Run(raw, io, context);
      case ModeInvalidUpdate(value) =>
        result := Rejected(CliText.InvalidWordText("mv", "--update", value, UpdateWords()), 1);
      case ModeSecondTarget =>
        result := Rejected("mv: multiple target directories specified\n", 1);
      case ModeHelp =>
        result := Printed(Utf8.Encode(HelpText), 0);
      case ModeVersion =>
        result := Printed(Utf8.Encode(VersionText), 0);
    }
    report := result;
    exit := Print(result, io);
  }
}
