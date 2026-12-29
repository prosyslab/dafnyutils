include "../Spec/CpSpec.dfy"
include "../Proof/CpProof.dfy"

module CpCore {
  import BenchIO
  import C = IOContract
  import Errno = Errnos
  import CliText
  import Utf8 = Utf8Semantics
  import Quote = StringEscaping
  import PathNames
  import S = CpSpec
  import Proof = CpProof
  import opened CliTypes
  import opened BenchWorld
  import opened Emission
  import opened CpSchema

  // `context` holds the observations of this run.
  ghost predicate Current(context: S.Observed, io: BenchIO.IO)
    reads io.nowRegion, io.umaskRegion, io.credentialsRegion, io.trustedFilesystemRegion, io.trustedStreamsRegion,
          io.stdinRegion, io.trustedNativeFailuresRegion, io.statusObservationsRegion, io.dirHandlesRegion
  {
    hide *;
    context.now == io.now() && context.umask == io.umask() && context.credentials == io.credentials() &&
    context.trusted == io.trustedFilesystem() && context.streams == io.trustedStreams() &&
    context.input.bytes == io.stdin().bytes && context.failures == io.trustedNativeFailures() &&
    context.statuses == io.statusObservations() && context.handles == io.dirHandles()
  }

  // ----- Diagnostics -----

  method Reason(err: int, io: BenchIO.IO) returns (text: Bytes)
    ensures text == S.Reason(err)
  {
    var message := io.GetCLocaleErrnoText(err);
    text := Utf8.Encode(message);
  }

  method Failure(what: Bytes, path: Path, err: int, io: BenchIO.IO) returns (part: Part)
    ensures part == Diag(S.Failure(what, path, err))
  {
    var reason := Reason(err, io);
    part := Diag(what + " " + S.Quoted(path) + ": " + reason + "\n");
  }

  method AclFailure(what: Bytes, path: Path, err: int, io: BenchIO.IO) returns (part: Part)
    ensures part == Diag(S.AclFailure(what, path, err))
  {
    var reason := Reason(err, io);
    part := Diag(what + " " + Quote.SpecLocaleQuoteBytes(Utf8.Encode(path)) + ": " + reason + "\n");
  }

  method LinkFailure(what: Bytes, path: Path, source: Path, err: int, io: BenchIO.IO) returns (part: Part)
    ensures part == Diag(S.LinkFailure(what, path, source, err))
  {
    var reason := Reason(err, io);
    part := Diag(what + " " + S.Quoted(path) + " to " + S.Quoted(source) + ": " + reason + "\n");
  }

  // ----- Observations -----

  method Stat(path: Path, follow: bool, io: BenchIO.IO, ghost context: S.Observed) returns (found: S.Lookup)
    requires Current(context, io)
    modifies io.statusObservationsRegion
    ensures Current(context, io)
    ensures S.Looked(context, io.fs(), path, follow, found)
  {
    ghost var ordinal := io.statusCursor();
    var result := io.GetFileStatus(path, follow);
    if result.Ok? {
      found := S.Found(result.v);
    } else {
      found := S.Unfound(C.ResultErrno(result));
    }
    assert S.Looked(context, io.fs(), path, follow, found) by {
      reveal S.Looked(), C.GetFileStatusSpec();
    }
  }

  method ReadListing(path: Path, io: BenchIO.IO, ghost context: S.Observed)
    returns (entries: seq<S.Entry>, openable: bool, err: int, closeErr: int)
    requires Current(context, io)
    modifies io.dirHandlesRegion
    ensures Current(context, io)
    ensures S.Listed(context, io.fs(), path, entries, openable, err, closeErr)
  {
    hide C.ValidFilesystemObservation, BenchWorld.ValidInodeFileSystemData;
    ghost var handles := io.dirHandles();
    var result := io.OpenDir(path, false);
    entries, openable, err, closeErr := [], result.Ok?, 0, 0;
    if result.Err? {
      err := C.ResultErrno(result);
      assert err != 0 by {
        reveal C.OpenDirSpec, C.OpenDirContractFields, C.OpenDirOutcomeFields, Errno.EINVAL;
      }
      assert C.OpenDirSpec(io.fs(), context.handles, context.failures, io.dirHandles(), path, false, false, 0, err);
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
      invariant |states| == |entries| + 1 && states[0] == first && states[|entries|] == io.dirHandles()
      invariant forall k | 0 <= k < |entries| :: S.Gave(context, io.fs(), handle, states[k], entries[k], states[k + 1])
      invariant err == 0
      decreases io.dirHandles()[handle].remaining
    {
      ghost var before := io.dirHandles();
      var entry := io.ReadDir(handle);
      if entry.Err? || entry.v.DirectoryEnd? {
        err := C.ResultErrno(entry);
        last := io.dirHandles();
        assert C.ReadDirSpec(io.fs(), before, context.failures, last, handle, false, "", lastKind, err);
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
      var item := S.Entry(entry.v.name, entry.v.inode);
      assert S.Gave(context, io.fs(), handle, before, item, io.dirHandles()) by {
        reveal S.Gave();
      }
      entries := entries + [item];
      states := states + [io.dirHandles()];
    }
    ghost var end := states[|entries|];
    var closed := io.CloseDir(handle);
    closeErr := C.ResultErrno(closed);
    assert C.CloseDirSpec(last, context.failures, context.handles, handle, closed.Ok?, closeErr) &&
           io.dirHandles() == handles by {
      reveal C.CloseDirSpec, C.CloseDirContractFields;
    }
    assert C.ReadDirSpec(io.fs(), end, context.failures, last, handle, false, "", lastKind, err);
    assert S.Listed(context, io.fs(), path, entries, openable, err, closeErr) by {
      reveal S.Listed();
    }
  }

  // Entries in the order of their inode numbers.
  method SortByInode(entries: seq<S.Entry>) returns (ordered: seq<S.Entry>)
    ensures S.InodeOrder(entries, ordered)
  {
    ordered := [];
    for i := 0 to |entries|
      invariant multiset(ordered) == multiset(entries[..i])
      invariant forall j, l | 0 <= j < l < |ordered| :: ordered[j].inode <= ordered[l].inode
    {
      var k := 0;
      while k < |ordered| && ordered[k].inode <= entries[i].inode
        invariant 0 <= k <= |ordered|
        invariant forall j | 0 <= j < k :: ordered[j].inode <= entries[i].inode
      {
        k := k + 1;
      }
      assert ordered == ordered[..k] + ordered[k..];
      assert entries[..i + 1] == entries[..i] + [entries[i]];
      ordered := ordered[..k] + [entries[i]] + ordered[k..];
    }
    assert entries[..|entries|] == entries;
  }

  method SameName(a: Path, aHeld: bool, b: Path, bHeld: bool, io: BenchIO.IO, ghost context: S.Observed)
    returns (same: bool)
    requires Current(context, io)
    modifies io.statusObservationsRegion
    ensures Current(context, io)
    ensures S.SameName(context, io.fs(), a, aHeld, b, bHeld, same)
  {
    hide *;
    reveal S.SameName;
    if S.BaseName(a) != S.BaseName(b) {
      return false;
    }
    var first := Stat(S.DirName(a), aHeld, io, context);
    var second := Stat(S.DirName(b), bHeld, io, context);
    same := first.Found? && second.Found? && first.status.hostKey == second.status.hostKey;
  }

  method Seen(entries: seq<S.Remembered>, path: Path, key: HostInodeKey, io: BenchIO.IO, ghost context: S.Observed)
    returns (seen: bool)
    requires Current(context, io)
    modifies io.statusObservationsRegion
    ensures Current(context, io)
    ensures S.Seen(context, io.fs(), entries, path, key, seen)
  {
    hide *;
    for i := 0 to |entries|
      invariant Current(context, io)
      invariant forall j | 0 <= j < i && entries[j].key == key ::
          S.SameName(context, io.fs(), entries[j].path, false, path, false, false)
    {
      if entries[i].key == key {
        var same := SameName(entries[i].path, false, path, false, io, context);
        if same {
          assert S.Seen(context, io.fs(), entries, path, key, true) by {
            reveal S.Seen();
          }
          return true;
        }
      }
    }
    assert S.Seen(context, io.fs(), entries, path, key, false) by {
      reveal S.Seen();
    }
    return false;
  }

  // ----- The destination -----

  method Destined(
    settings: S.Settings, raw: CpCmdRaw, job: S.Job, source: FileStatus, io: BenchIO.IO, ghost context: S.Observed)
    returns (destination: S.Destination)
    requires Current(context, io)
    modifies io.statusObservationsRegion
    ensures Current(context, io)
    ensures S.Destined(context, settings, raw, job, io.fs(), source, destination)
  {
    hide *;
    reveal S.Destined;
    if job.vacant || (job.unopened && !S.LooksAtLink(settings, raw, source)) {
      return S.Absent;
    }
    var follow := S.FollowsDestination(settings, raw, source);
    var result := Stat(job.dst, follow, io, context);
    if result.Found? {
      destination := S.Present(result.status);
    } else if result.err == Errno.ENOENT {
      destination := S.Absent;
    } else if result.err == Errno.ELOOP && follow && raw.force {
      destination := S.Looping;
    } else {
      destination := S.Unreadable(result.err);
    }
  }

  method Referent(path: Path, status: FileStatus, io: BenchIO.IO, ghost context: S.Observed)
    returns (referent: S.Lookup)
    requires Current(context, io)
    modifies io.statusObservationsRegion
    ensures Current(context, io)
    ensures S.Referent(context, io.fs(), path, status, referent)
  {
    hide *;
    reveal S.Referent;
    referent := S.Found(status);
    if S.IsSymlink(status) {
      referent := Stat(path, true, io, context);
    }
  }

  method Judged(
    settings: S.Settings, raw: CpCmdRaw, job: S.Job, source: FileStatus, target: FileStatus, sameLink: bool,
    io: BenchIO.IO, ghost context: S.Observed)
    returns (verdict: S.Verdict)
    requires Current(context, io)
    modifies io.statusObservationsRegion
    ensures Current(context, io)
    ensures S.Judged(context, settings, raw, job, io.fs(), source, target, sameLink, verdict)
  {
    hide *;
    reveal S.Judged;
    var follows := S.Follows(settings, job);
    if settings.backup != S.NoBackups {
      if !sameLink {
        return if follows && S.IsSymlink(source) && !S.IsSymlink(target) then S.SameFile else S.Proceed;
      }
      var same := SameName(job.src, false, job.dst, S.HeldEntry(settings, job.dst), io, context);
      return if same then S.SameFile else S.Proceed;
    }
    if raw.removeDestination && S.IsSymlink(target) {
      return S.Proceed;
    }
    var same := SameName(job.src, false, job.dst, S.HeldEntry(settings, job.dst), io, context);
    if raw.removeDestination && sameLink && target.linkCount > 1 && !same {
      return S.Proceed;
    }
    if !S.IsSymlink(source) && !S.IsSymlink(target) && source.hostKey != target.hostKey {
      return S.Proceed;
    }
    if raw.symbolicLink && S.IsSymlink(target) {
      return S.Proceed;
    }
    if follows {
      return S.SameFile;
    }
    var first := Referent(job.src, source, io, context);
    var second := Referent(job.dst, target, io, context);
    if first.Unfound? || second.Unfound? || first.status.hostKey != second.status.hostKey {
      verdict := S.Proceed;
    } else if raw.link {
      verdict := if S.IsSymlink(target) then S.Proceed else S.Nothing;
    } else {
      verdict := S.SameFile;
    }
  }

  method Check(
    settings: S.Settings, raw: CpCmdRaw, job: S.Job, source: FileStatus, target: FileStatus, io: BenchIO.IO,
    ghost context: S.Observed)
    returns (verdict: S.Verdict)
    requires Current(context, io)
    modifies io.statusObservationsRegion
    ensures Current(context, io)
    ensures S.Checked(context, settings, raw, job, io.fs(), source, target, verdict)
  {
    hide *;
    reveal S.Checked, S.SameFileCheck;
    if !S.Overwrites(settings) {
      return S.Proceed;
    }
    var same := source.hostKey == target.hostKey;
    if same && raw.link {
      return S.Nothing;
    }
    if !S.Follows(settings, job) {
      if S.IsSymlink(source) && S.IsSymlink(target) {
        var names := SameName(job.src, false, job.dst, S.HeldEntry(settings, job.dst), io, context);
        return if names then S.SameFile else if settings.backup != S.NoBackups || !same then S.Proceed
          else S.Nothing;
      }
      verdict := Judged(settings, raw, job, source, target, same, io, context);
      return;
    }
    if !same {
      return S.Proceed;
    }
    var first := Stat(job.dst, false, io, context);
    var second := Stat(job.src, false, io, context);
    if first.Unfound? || second.Unfound? {
      return S.Proceed;
    }
    if S.IsSymlink(second.status) && S.IsSymlink(first.status) && raw.removeDestination {
      return S.Proceed;
    }
    verdict := Judged(settings, raw, job, second.status, first.status,
                      second.status.hostKey == first.status.hostKey, io, context);
  }

  // ----- Backups -----

  // The number of `name` if it is a numbered backup of `base`, 0 if it is not.
  method ParseVersion(base: string, name: string) returns (version: nat)
    ensures version > 0 ==> S.NumberedName(base, name, version)
    ensures forall other: nat | S.NumberedName(base, name, other) :: other == version
  {
    forall other: nat | S.NumberedName(base, name, other)
      ensures |name| >= |base| + 4 && name[..|base| + 2] == base + ".~" && name[|name| - 1] == '~'
      ensures Proof.Digits(name[|base| + 2..|name| - 1]) && name[|base| + 2] != '0'
      ensures Proof.Value(name[|base| + 2..|name| - 1]) == other
    {
      Proof.NumberedParts(base, name, other);
    }
    if |name| < |base| + 4 || name[..|base| + 2] != base + ".~" || name[|name| - 1] != '~' {
      return 0;
    }
    var digits := name[|base| + 2..|name| - 1];
    if digits[0] == '0' {
      return 0;
    }
    var value: nat := 0;
    for i := 0 to |digits|
      invariant Proof.Digits(digits[..i])
      invariant value == Proof.Value(digits[..i])
    {
      if !Proof.Digit(digits[i]) {
        return 0;
      }
      assert digits[..i + 1][..i] == digits[..i];
      value := value * 10 + (digits[i] as int - '0' as int);
    }
    assert digits[..|digits|] == digits;
    Proof.ValueText(digits);
    version := value;
    assert name == name[..|base| + 2] + digits + [name[|name| - 1]];
  }

  method Highest(base: string, entries: seq<S.Entry>) returns (highest: nat)
    ensures S.HighestBackup(base, entries, highest)
  {
    hide *;
    reveal S.HighestBackup;
    highest := 0;
    for i := 0 to |entries|
      invariant highest == 0 || exists j | 0 <= j < i :: S.NumberedName(base, entries[j].name, highest)
      invariant forall j, version: nat | 0 <= j < i && S.NumberedName(base, entries[j].name, version) ::
          version <= highest
    {
      var version := ParseVersion(base, entries[i].name);
      if version > highest {
        highest := version;
      }
    }
  }

  method BackupName(
    kind: S.BackupKind, suffix: string, path: Path, io: BenchIO.IO, ghost context: S.Observed)
    returns (choice: S.BackupChoice)
    requires Current(context, io) && kind != S.NoBackups
    modifies io.dirHandlesRegion
    ensures Current(context, io)
    ensures S.BackupName(context, kind, suffix, io.fs(), path, choice)
  {
    hide *;
    reveal S.BackupName;
    if kind == S.SimpleBackups {
      return S.Chosen(path + suffix, false);
    }
    var entries, openable, err, closeErr := ReadListing(S.DirName(path), io, context);
    var highest := Highest(S.BaseName(path), entries);
    var simple := kind == S.ExistingBackups && highest == 0;
    var name := if simple then path + suffix else PathNames.NumberedBackupPath(path, highest + 1);
    if !openable && err == Errno.ENOMEM {
      choice := S.OutOfMemory;
    } else if err == Errno.EILSEQ {
      choice := S.PartlyListed;
    } else if (highest == 0 || S.AllNines(highest)) && |Utf8.Encode(S.BaseName(name))| > 254 {
      choice := S.Shortened;
    } else {
      choice := S.Chosen(name, !simple);
    }
  }

  method SourceIsBackup(
    settings: S.Settings, job: S.Job, source: FileStatus, io: BenchIO.IO, ghost context: S.Observed)
    returns (holds: bool)
    requires Current(context, io)
    modifies io.statusObservationsRegion
    ensures Current(context, io)
    ensures S.SourceIsBackup(context, settings, job, io.fs(), source, holds)
  {
    hide *;
    reveal S.SourceIsBackup;
    if settings.backup == S.NumberedBackups || S.LastPart(job.src) != S.LastPart(job.dst) + settings.suffix {
      return false;
    }
    var result := Stat(job.dst + settings.suffix, true, io, context);
    holds := result.Found? && result.status.hostKey == source.hostKey;
  }

  // ----- Before the copy -----

  // How a source that is done with before the copy, or one for which the way is free, leaves the run.
  datatype Prep =
    | Halt(memory: S.Memory, parts: seq<Part>, ok: bool)
    | Go(vacant: bool, backup: OptionalString, parts: seq<Part>)

  ghost function Readied(prep: Prep, after: FileSystem): S.Readiness
  {
    match prep
    case Halt(memory, parts, ok) => S.Stopped(after, memory, parts, ok)
    case Go(vacant, backup, parts) => S.Ready(after, vacant, backup, parts)
  }

  method Alias(
    settings: S.Settings, raw: CpCmdRaw, job: S.Job, path: Path, io: BenchIO.IO, ghost context: S.Observed)
    returns (parts: seq<Part>, ok: bool)
    requires Current(context, io)
    modifies io.fsRegion, io.statusObservationsRegion
    ensures Current(context, io)
    ensures S.Aliased(context, settings, raw, job, old(io.fs()), path, io.fs(), parts, ok)
  {
    hide *;
    reveal Current, S.Aliased;
    var result := io.CreateHardLink(path, job.dst, S.Follows(settings, job));
    ok := result.Ok?;
    var err := C.ResultErrno(result);
    parts := [];
    if ok {
      return;
    }
    if err != Errno.EEXIST {
      var part := LinkFailure("cp: cannot create hard link", job.dst, path, err, io);
      parts := [part];
      return;
    }
    ghost var after := io.fs();
    var copy := Stat(path, S.Follows(settings, job), io, context);
    var present := Stat(job.dst, false, io, context);
    ok := copy.Found? && present.Found? && copy.status.hostKey == present.status.hostKey;
    parts := if !ok then [Diag(S.LinkReplacement())] else if raw.verbose then [Out(S.Removed(job.dst))] else [];
    assert S.NamesCopy(context, after, path, S.Follows(settings, job), job.dst, ok) by {
      reveal S.NamesCopy;
    }
  }

  method LeaveNewer(
    settings: S.Settings, raw: CpCmdRaw, job: S.Job, memory: S.Memory, source: FileStatus, io: BenchIO.IO,
    ghost context: S.Observed)
    returns (prep: Prep)
    requires Current(context, io)
    modifies io.fsRegion, io.statusObservationsRegion
    ensures Current(context, io)
    ensures S.LeftNewer(context, settings, raw, job, old(io.fs()), memory, source, Readied(prep, io.fs()))
  {
    hide *;
    reveal S.LeftNewer, Readied;
    if source.hostKey !in memory.copies {
      return Halt(S.WithCopy(memory, source.hostKey, job.dst), [], true);
    }
    var parts, ok := Alias(settings, raw, job, memory.copies[source.hostKey], io, context);
    prep := Halt(memory, parts, ok);
  }

  method Move(job: S.Job, name: Path, memory: S.Memory, io: BenchIO.IO, ghost context: S.Observed)
    returns (prep: Prep)
    requires Current(context, io)
    modifies io.fsRegion
    ensures Current(context, io)
    ensures S.Moved(context, job, old(io.fs()), memory, name, Readied(prep, io.fs()))
  {
    hide *;
    reveal Current, S.Moved, Readied;
    var result := io.RenamePath(job.dst, name);
    var err := C.ResultErrno(result);
    if result.Ok? {
      prep := Go(true, Some(name), []);
    } else if err == Errno.ENOENT {
      prep := Go(true, None, []);
    } else {
      var part := Failure("cp: cannot backup", job.dst, err, io);
      prep := Halt(memory, [part], false);
    }
  }

  method BackUp(
    settings: S.Settings, job: S.Job, memory: S.Memory, io: BenchIO.IO, ghost context: S.Observed)
    returns (prep: Prep)
    requires Current(context, io) && settings.backup != S.NoBackups
    modifies io.fsRegion, io.dirHandlesRegion, io.statusObservationsRegion
    ensures Current(context, io)
    ensures S.BackedUp(context, settings, job, old(io.fs()), memory, Readied(prep, io.fs()))
  {
    hide *;
    reveal S.BackedUp, Readied;
    ghost var before := io.fs();
    var choice := BackupName(settings.backup, settings.suffix, job.dst, io, context);
    if choice.OutOfMemory? {
      var part := Failure("cp: cannot backup", job.dst, Errno.ENOMEM, io);
      return Halt(memory, [part], false);
    }
    if choice.PartlyListed? {
      var part := Failure("cp: cannot backup", job.dst, Errno.EILSEQ, io);
      return Halt(memory, [part], false);
    }
    if choice.Shortened? {
      return Halt(memory, [Diag(S.ShortenedName())], false);
    }
    if choice.exclusive {
      var present := Stat(choice.name, false, io, context);
      if !(present.Unfound? && (present.err == Errno.ENOENT || present.err == Errno.ENAMETOOLONG)) {
        var part := Failure("cp: cannot backup", job.dst, if present.Found? then Errno.EEXIST else present.err, io);
        return Halt(memory, [part], false);
      }
    }
    prep := Move(job, choice.name, memory, io, context);
  }

  method Unlink(raw: CpCmdRaw, job: S.Job, memory: S.Memory, io: BenchIO.IO, ghost context: S.Observed)
    returns (prep: Prep)
    requires Current(context, io)
    modifies io.fsRegion
    ensures Current(context, io)
    ensures S.Unlinked(context, raw, job, old(io.fs()), memory, Readied(prep, io.fs()))
  {
    hide *;
    reveal Current, S.Unlinked, Readied;
    var result := io.UnlinkPath(job.dst);
    var err := C.ResultErrno(result);
    if !result.Ok? && err != Errno.ENOENT {
      var part := Failure("cp: cannot remove", job.dst, err, io);
      prep := Halt(memory, [part], false);
    } else {
      prep := Go(true, None, if raw.verbose then [Out(S.Removed(job.dst))] else []);
    }
  }

  method Clear(
    settings: S.Settings, raw: CpCmdRaw, job: S.Job, memory: S.Memory, source: FileStatus, target: FileStatus,
    io: BenchIO.IO, ghost context: S.Observed)
    returns (prep: Prep)
    requires Current(context, io)
    modifies io.fsRegion, io.dirHandlesRegion, io.statusObservationsRegion
    ensures Current(context, io)
    ensures S.Cleared(context, settings, raw, job, old(io.fs()), memory, source, target, Readied(prep, io.fs()))
  {
    hide *;
    reveal S.Cleared, Readied;
    if S.NeedsNode(raw, source) {
      return Halt(memory, [Diag(S.SpecialText(job.src))], false);
    }
    if settings.backup != S.NoBackups && S.BaseName(job.src) != "." && S.BaseName(job.src) != ".." &&
       !S.IsDirectory(target) {
      var holds := SourceIsBackup(settings, job, source, io, context);
      if holds {
        return Halt(memory,
                    [Diag("cp: backing up " + S.Quoted(job.dst) + " might destroy source;  " + S.Quoted(job.src) +
                          " not copied\n")], false);
      }
      prep := BackUp(settings, job, memory, io, context);
    } else if !S.IsDirectory(target) &&
              (raw.removeDestination ||
               (!raw.attributesOnly &&
                ((settings.keepLinks && target.linkCount > 1) ||
                 (!S.Follows(settings, job) && source.kind != RegularKind)))) {
      prep := Unlink(raw, job, memory, io, context);
    } else {
      return Go(false, None, []);
    }
  }

  method Overwrite(
    settings: S.Settings, raw: CpCmdRaw, job: S.Job, memory: S.Memory, source: FileStatus, target: FileStatus,
    io: BenchIO.IO, ghost context: S.Observed)
    returns (prep: Prep)
    requires Current(context, io)
    modifies io.fsRegion, io.dirHandlesRegion, io.statusObservationsRegion
    ensures Current(context, io)
    ensures S.Overwritten(context, settings, raw, job, old(io.fs()), memory, source, target,
                          Readied(prep, io.fs()))
  {
    hide *;
    reveal S.Overwritten, Readied;
    if S.IsDirectory(source) != S.IsDirectory(target) && settings.backup == S.NoBackups {
      var text := if S.IsDirectory(source) then
        "cp: cannot overwrite non-directory " + S.Quoted(job.dst) + " with directory " +
        S.Quoted(job.src) + "\n"
      else
        "cp: cannot overwrite directory " + S.Quoted(job.dst) + " with non-directory " +
        S.Quoted(job.src) + "\n";
      return Halt(memory, [Diag(text)], false);
    }
    var seen := false;
    if !S.IsDirectory(target) && job.ancestors == [] && settings.backup != S.NumberedBackups && settings.several {
      seen := Seen(memory.made, job.dst, target.hostKey, io, context);
    }
    assert S.JustCreated(context, settings, job, io.fs(), memory, target, seen) by {
      reveal S.JustCreated;
    }
    if seen {
      return Halt(memory,
                  [Diag("cp: will not overwrite just-created " + S.Quoted(job.dst) + " with " + S.Quoted(job.src) +
                        "\n")], false);
    }
    prep := Clear(settings, raw, job, memory, source, target, io, context);
  }

  method Prepare(
    settings: S.Settings, raw: CpCmdRaw, job: S.Job, memory: S.Memory, source: FileStatus,
    destination: S.Destination, io: BenchIO.IO, ghost context: S.Observed)
    returns (prep: Prep)
    requires Current(context, io) && !destination.Unreadable?
    modifies io.fsRegion, io.dirHandlesRegion, io.statusObservationsRegion
    ensures Current(context, io)
    ensures S.Prepared(context, settings, raw, job, old(io.fs()), memory, source, destination,
                       Readied(prep, io.fs()))
  {
    hide *;
    reveal S.Prepared, Readied;
    match destination {
      case Absent =>
        if S.NeedsNode(raw, source) {
          return Halt(memory, [Diag(S.SpecialText(job.src))], false);
        }
        return Go(true, None, []);
      case Looping =>
        return Go(false, None, []);
      case Present(target) =>
        var verdict := Check(settings, raw, job, source, target, io, context);
        if verdict == S.SameFile {
          return Halt(memory,
                      [Diag("cp: " + S.Quoted(job.src) + " and " + S.Quoted(job.dst) + " are the same file\n")],
                      false);
        }
        if settings.update == UpdateOlder && !S.IsDirectory(source) && S.NotOlder(target, source) {
          prep := LeaveNewer(settings, raw, job, memory, source, io, context);
          return;
        }
        if !S.IsDirectory(source) && !S.Overwrites(settings) {
          if settings.update == UpdateNone {
            return Halt(memory, [], true);
          }
          return Halt(memory, [Diag("cp: not replacing " + S.Quoted(job.dst) + "\n")], false);
        }
        if verdict == S.Nothing {
          return Halt(memory, [], true);
        }
        prep := Overwrite(settings, raw, job, memory, source, target, io, context);
    }
  }

  // ----- Making the copy -----

  // What one step printed, and whether it succeeded.
  datatype Outcome = Outcome(parts: seq<Part>, ok: bool)

  ghost function Stepped(outcome: Outcome, after: FileSystem): S.Step
  {
    S.Step(after, outcome.parts, outcome.ok)
  }

  // What the copy of one source did.
  datatype Done = Done(memory: S.Memory, parts: seq<Part>, ok: bool, intoSelf: bool)

  ghost function Visited(done: Done, after: FileSystem, children: seq<S.Visit>): S.Visit
  {
    S.Visit(after, done.memory, done.parts, done.ok, done.intoSelf, children)
  }

  method Undo(
    raw: CpCmdRaw, job: S.Job, memory: S.Memory, backup: OptionalString, parts: seq<Part>, intoSelf: bool,
    io: BenchIO.IO, ghost context: S.Observed)
    returns (done: Done)
    requires Current(context, io)
    modifies io.fsRegion
    ensures Current(context, io)
    ensures S.Undone(context, raw, job, old(io.fs()), memory, backup, parts, intoSelf, Visited(done, io.fs(), []))
  {
    hide *;
    reveal Current, S.Undone, Visited;
    if backup.None? {
      return Done(memory, parts, false, intoSelf);
    }
    var result := io.RenamePath(backup.value, job.dst);
    var said: seq<Part> := [];
    if !result.Ok? {
      var part := Failure("cp: cannot un-backup", job.dst, C.ResultErrno(result), io);
      said := [part];
    } else if raw.verbose {
      said := [Out(S.Quoted(backup.value) + " -> " + S.Quoted(job.dst) + " (unbackup)\n")];
    }
    done := Done(memory, parts + said, false, intoSelf);
  }

  method Record(
    settings: S.Settings, job: S.Job, memory: S.Memory, io: BenchIO.IO, ghost context: S.Observed)
    returns (recorded: S.Memory)
    requires Current(context, io)
    modifies io.statusObservationsRegion
    ensures Current(context, io)
    ensures S.Recorded(context, settings, job, io.fs(), memory, recorded)
  {
    hide *;
    reveal S.Recorded;
    recorded := memory;
    if job.ancestors == [] && settings.several {
      var present := Stat(job.dst, false, io, context);
      if present.Found? {
        recorded := memory.(made := memory.made + [S.Remembered(job.dst, present.status.hostKey)]);
      }
    }
  }

  method Read(path: Path, contents: bool, io: BenchIO.IO, ghost context: S.Observed)
    returns (data: Bytes, err: int, stage: FileReadStage)
    requires Current(context, io)
    modifies io.stdinRegion
    ensures Current(context, io)
    ensures S.SourceRead(context, io.fs(), path, contents, data, err, stage)
  {
    hide *;
    reveal Current, C.InputAfterFileRead;
    ghost var moment := io.stdin().moment;
    assert io.stdin() == context.input.(moment := moment);
    var result: IOResult<Bytes>;
    if contents {
      result := io.ReadFile(path);
    } else {
      result := io.ProbeReadFile(path);
    }
    data, err, stage := C.ReadResultData(result), C.ResultErrno(result), C.ReadResultStage(result);
    assert S.SourceRead(context, io.fs(), path, contents, data, err, stage) by {
      reveal S.SourceRead();
    }
  }

  method WriteText(path: Path, err: int, stage: FileWriteStage, io: BenchIO.IO) returns (parts: seq<Part>)
    requires stage != WriteSucceeded
    ensures parts == [Diag(S.WriteText(path, err, stage))]
  {
    var part: Part;
    match stage {
      case WriteOpenFailed =>
        var reason := if err == Errno.EISDIR && |path| > 0 && path[|path| - 1] == '/' then Errno.ENOTDIR else err;
        part := Failure("cp: cannot create regular file", path, reason, io);
      case WriteFailed =>
        part := Failure("cp: error writing", path, err, io);
      case WriteCloseFailed =>
        part := Failure("cp: failed to close", path, err, io);
    }
    parts := [part];
  }

  // A new destination file.
  method Create(
    settings: S.Settings, raw: CpCmdRaw, job: S.Job, data: Bytes, createMode: bv32, io: BenchIO.IO,
    ghost context: S.Observed)
    returns (outcome: Outcome)
    requires Current(context, io) && createMode & 511 == createMode
    modifies io.fsRegion, io.statusObservationsRegion
    ensures Current(context, io)
    ensures S.Created(context, settings, raw, job, old(io.fs()), data, createMode, Stepped(outcome, io.fs()))
  {
    hide *;
    reveal Current, S.Created, Stepped;
    var present := Stat(job.dst, false, io, context);
    if present.Found? && S.IsSymlink(present.status) && !settings.posixly {
      return Outcome([Diag("cp: not writing through dangling symlink " + S.Quoted(job.dst) + "\n")], false);
    } else if present.Found? && !S.IsSymlink(present.status) {
      var part := Failure("cp: cannot create regular file", job.dst, Errno.EEXIST, io);
      return Outcome([part], false);
    } else if present.Unfound? && present.err != Errno.ENOENT {
      var part := Failure("cp: cannot create regular file", job.dst, present.err, io);
      return Outcome([part], false);
    }
    var result := io.WriteFile(job.dst, data, createMode);
    assert result.Ok? || C.WriteResultStage(result) != WriteSucceeded by {
      reveal C.WriteFileSpec, C.WriteFileOutcomeFields, C.ValidFilesystemObservation, C.WriteResultStage;
    }
    var parts: seq<Part> := [];
    if !result.Ok? {
      parts := WriteText(job.dst, C.ResultErrno(result), C.WriteResultStage(result), io);
    }
    outcome := Outcome(parts, result.Ok?);
  }

  // One write of `data` over the file that is there, or of nothing for --attributes-only.
  method Write(raw: CpCmdRaw, path: Path, data: Bytes, createMode: bv32, io: BenchIO.IO, ghost context: S.Observed)
    returns (ok: bool, err: int, stage: FileWriteStage)
    requires Current(context, io) && createMode & 511 == createMode
    modifies io.fsRegion
    ensures Current(context, io)
    ensures S.Wrote(context, raw, old(io.fs()), path, data, createMode, io.fs(), ok, err, stage)
    ensures !ok ==> stage != WriteSucceeded
  {
    hide *;
    reveal Current, S.Wrote;
    var result: IOResult<WriteReceipt>;
    if raw.attributesOnly {
      result := io.AppendFile(path, []);
      assert result.Ok? || C.WriteResultStage(result) != WriteSucceeded by {
        reveal C.AppendFileSpec, C.WriteFileOutcomeFields, C.ValidFilesystemObservation, C.WriteResultStage;
      }
    } else {
      result := io.WriteFile(path, data, createMode);
      assert result.Ok? || C.WriteResultStage(result) != WriteSucceeded by {
        reveal C.WriteFileSpec, C.WriteFileOutcomeFields, C.ValidFilesystemObservation, C.WriteResultStage;
      }
    }
    ok, err, stage := result.Ok?, C.ResultErrno(result), C.WriteResultStage(result);
  }

  method Store(
    settings: S.Settings, raw: CpCmdRaw, job: S.Job, vacant: bool, data: Bytes, createMode: bv32, io: BenchIO.IO,
    ghost context: S.Observed)
    returns (outcome: Outcome, made: bool)
    requires Current(context, io) && createMode & 511 == createMode
    modifies io.fsRegion, io.statusObservationsRegion
    ensures Current(context, io)
    ensures S.Stored(context, settings, raw, job, old(io.fs()), vacant, data, createMode, Stepped(outcome, io.fs()),
                     made)
  {
    hide *;
    reveal Current, S.Stored, Stepped;
    if vacant {
      outcome := Create(settings, raw, job, data, createMode, io, context);
      return outcome, true;
    }
    var ok, err, stage := Write(raw, job.dst, data, createMode, io, context);
    if stage == WriteOpenFailed && err != Errno.ENOENT && raw.force {
      var removed := io.UnlinkPath(job.dst);
      var unlinkError := C.ResultErrno(removed);
      if !removed.Ok? && unlinkError != Errno.ENOENT {
        var part := Failure("cp: cannot remove", job.dst, unlinkError, io);
        return Outcome([part], false), true;
      }
      var rest := Create(settings, raw, job, data, createMode, io, context);
      var said := if removed.Ok? && raw.verbose then [Out(S.Removed(job.dst))] else [];
      return Outcome(said + rest.parts, rest.ok), true;
    }
    var parts: seq<Part> := [];
    if !ok {
      parts := WriteText(job.dst, err, stage, io);
    }
    return Outcome(parts, ok), false;
  }

  method SetTimes(
    settings: S.Settings, path: Path, follow: bool, source: FileStatus, what: Bytes, io: BenchIO.IO,
    ghost context: S.Observed)
    returns (outcome: Outcome)
    requires Current(context, io)
    modifies io.fsRegion
    ensures Current(context, io)
    ensures S.Timed(context, settings, old(io.fs()), path, follow, source, what, Stepped(outcome, io.fs()))
  {
    hide *;
    reveal Current, S.Timed, Stepped;
    if !settings.keepTimes {
      return Outcome([], true);
    }
    var result := io.SetFileTimes(path, follow, source.times.atimeSec, source.times.atimeNsec,
                                  source.times.mtimeSec, source.times.mtimeNsec);
    var parts: seq<Part> := [];
    if !result.Ok? {
      var part := Failure(what, path, C.ResultErrno(result), io);
      parts := [part];
    }
    outcome := Outcome(parts, result.Ok?);
  }

  method SetMode(path: Path, mode: bv32, what: Bytes, gnulib: bool, io: BenchIO.IO, ghost context: S.Observed)
    returns (outcome: Outcome)
    requires Current(context, io)
    modifies io.fsRegion
    ensures Current(context, io)
    ensures S.ModeSet(context, old(io.fs()), path, mode, what, gnulib, Stepped(outcome, io.fs()))
  {
    hide *;
    reveal Current, S.ModeSet, Stepped;
    var result := io.SetFileMode(path, true, mode);
    var parts: seq<Part> := [];
    if !result.Ok? && gnulib {
      var part := AclFailure(what, path, C.ResultErrno(result), io);
      parts := [part];
    } else if !result.Ok? {
      var part := Failure(what, path, C.ResultErrno(result), io);
      parts := [part];
    }
    outcome := Outcome(parts, result.Ok?);
  }

  method SetFileAttributes(
    settings: S.Settings, job: S.Job, source: FileStatus, made: bool, io: BenchIO.IO, ghost context: S.Observed)
    returns (outcome: Outcome)
    requires Current(context, io)
    modifies io.fsRegion, io.statusObservationsRegion
    ensures Current(context, io)
    ensures S.FileAttributes(context, settings, job, old(io.fs()), source, made, Stepped(outcome, io.fs()))
  {
    hide *;
    reveal S.FileAttributes, S.FileMode, Stepped;
    var times := SetTimes(settings, job.dst, true, source, "cp: preserving times for", io, context);
    if !times.ok {
      return times;
    }
    ghost var timed := io.fs();
    var mask := io.GetUmask();
    assert mask == context.umask by {
      reveal Current, C.GetUmaskSpec();
    }
    var mode := Outcome([], true);
    if settings.keepMode {
      var copy := S.Unfound(0);
      if settings.keepOwnership {
        copy := Stat(job.dst, true, io, context);
      }
      mode := SetMode(job.dst, S.CopiedMode(settings, source, copy), "cp: preserving permissions for", true, io,
                      context);
    } else if settings.defaultMode && made {
      mode := SetMode(job.dst, S.Without(438, mask), "cp: setting permissions for", true, io, context);
    } else if made && !S.Has(mask, S.Withheld(settings, source)) {
      mode := SetMode(job.dst, S.Without(source.mode & 511, mask), "cp: preserving permissions for", false, io,
                      context);
    }
    assert S.FileMode(context, settings, job, timed, source, made, Stepped(mode, io.fs()));
    outcome := Outcome(times.parts + mode.parts, mode.ok);
  }

  method CopyData(
    settings: S.Settings, raw: CpCmdRaw, job: S.Job, source: FileStatus, vacant: bool, io: BenchIO.IO,
    ghost context: S.Observed)
    returns (outcome: Outcome)
    requires Current(context, io)
    modifies io.fsRegion, io.stdinRegion, io.statusObservationsRegion
    ensures Current(context, io)
    ensures S.DataCopied(context, settings, raw, job, old(io.fs()), source, vacant, Stepped(outcome, io.fs()))
  {
    hide *;
    reveal S.DataCopied, Stepped, S.ReadsData;
    var data, readError, readStage := Read(job.src, S.ReadsData(raw), io, context);
    if readStage == OpenFailed {
      var reason := Reason(readError, io);
      return Outcome([Diag("cp: cannot open " + S.Quoted(job.src) + " for reading: " + reason + "\n")], false);
    }
    var createMode := S.CreateMode(settings, source);
    assert createMode & 511 == createMode by {
      reveal S.CreateMode;
    }
    var stored, made := Store(settings, raw, job, vacant, data, createMode, io, context);
    if !stored.ok {
      return stored;
    }
    if readStage == ReadFailed {
      var part := Failure("cp: error reading", job.src, readError, io);
      return Outcome(stored.parts + [part], false);
    }
    var attributes := SetFileAttributes(settings, job, source, made, io, context);
    if readStage == CloseFailed {
      var part := Failure("cp: failed to close", job.src, readError, io);
      return Outcome(stored.parts + attributes.parts + [part], false);
    }
    outcome := Outcome(stored.parts + attributes.parts, attributes.ok);
  }

  method CopyLink(
    settings: S.Settings, raw: CpCmdRaw, job: S.Job, destination: S.Destination, vacant: bool, io: BenchIO.IO,
    ghost context: S.Observed)
    returns (outcome: Outcome)
    requires Current(context, io)
    modifies io.fsRegion
    ensures Current(context, io)
    ensures S.LinkCopied(context, settings, raw, job, old(io.fs()), destination, vacant, Stepped(outcome, io.fs()))
  {
    hide *;
    reveal Current, S.LinkCopied, S.AlreadyLinked, Stepped;
    var content := io.ReadLink(job.src);
    if content.Err? {
      var part := Failure("cp: cannot read symbolic link", job.src, C.IOErrorErrno(content.e), io);
      return Outcome([part], false);
    }
    var result := io.CreateSymlink(job.dst, content.v);
    var err := C.ResultErrno(result);
    if err == Errno.EEXIST && raw.force {
      return Outcome([Diag(S.LinkReplacement())], false);
    }
    var untouched := false;
    if !result.Ok? && settings.update == UpdateOlder && !vacant && destination.Present? &&
       S.IsSymlink(destination.status) {
      var previous := io.ReadLink(job.dst);
      untouched := previous.Ok? && previous.v == content.v;
    }
    assert S.AlreadyLinked(context, settings, job, io.fs(), destination, vacant, result.Ok?, content.v, untouched);
    var ok := result.Ok? || untouched;
    var parts: seq<Part> := [];
    if !ok {
      var part := Failure("cp: cannot create symbolic link", job.dst, err, io);
      parts := [part];
    }
    outcome := Outcome(parts, ok);
  }

  method SymbolicLink(raw: CpCmdRaw, job: S.Job, io: BenchIO.IO, ghost context: S.Observed)
    returns (outcome: Outcome)
    requires Current(context, io)
    modifies io.fsRegion, io.statusObservationsRegion
    ensures Current(context, io)
    ensures S.SymbolicCopy(context, raw, job, old(io.fs()), Stepped(outcome, io.fs()))
  {
    hide *;
    reveal Current, S.SymbolicCopy, S.InPlace, Stepped;
    ghost var before := io.fs();
    var here := true;
    if !S.Rooted(job.src) {
      var dot := Stat(".", true, io, context);
      var parent := Stat(S.DirName(job.dst), true, io, context);
      here := !(parent.Found? &&
                if dot.Found? then dot.status.hostKey != parent.status.hostKey else dot.err == Errno.ENOENT);
    }
    assert S.InPlace(context, job, before, here);
    if !here {
      return Outcome([Diag("cp: " + Quote.SpecQuoteFBytes(Utf8.Encode(job.dst)) +
                           Utf8.Encode(": can make relative symbolic links only in current directory\n"))], false);
    }
    var result := io.CreateSymlink(job.dst, job.src);
    var err := C.ResultErrno(result);
    var parts: seq<Part> := [];
    if !result.Ok? {
      if err == Errno.EEXIST && raw.force {
        parts := [Diag(S.LinkReplacement())];
      } else {
        var part := LinkFailure("cp: cannot create symbolic link", job.dst, job.src, err, io);
        parts := [part];
      }
    }
    outcome := Outcome(parts, result.Ok?);
  }

  method HardLink(settings: S.Settings, raw: CpCmdRaw, job: S.Job, io: BenchIO.IO, ghost context: S.Observed)
    returns (outcome: Outcome)
    requires Current(context, io)
    modifies io.fsRegion
    ensures Current(context, io)
    ensures S.HardCopy(context, settings, raw, job, old(io.fs()), Stepped(outcome, io.fs()))
  {
    hide *;
    reveal Current, S.HardCopy, Stepped;
    var result := io.CreateHardLink(job.src, job.dst, S.Follows(settings, job));
    var err := C.ResultErrno(result);
    var parts: seq<Part> := [];
    if !result.Ok? {
      if err == Errno.EEXIST && raw.force {
        parts := [Diag(S.LinkReplacement())];
      } else {
        var part := LinkFailure("cp: cannot create hard link", job.dst, job.src, err, io);
        parts := [part];
      }
    }
    outcome := Outcome(parts, result.Ok?);
  }

  // The copy of a source that is not a directory.
  method CopyFile(
    settings: S.Settings, raw: CpCmdRaw, job: S.Job, memory: S.Memory, source: FileStatus,
    destination: S.Destination, prep: Prep, parts: seq<Part>, io: BenchIO.IO, ghost context: S.Observed)
    returns (done: Done)
    requires Current(context, io) && prep.Go?
    modifies io.fsRegion, io.stdinRegion, io.statusObservationsRegion
    ensures Current(context, io)
    ensures S.FileCopied(context, settings, raw, job, old(io.fs()), memory, source, destination,
                         Readied(prep, old(io.fs())), parts, Visited(done, io.fs(), []))
  {
    hide *;
    reveal S.FileCopied, S.FileMade, S.LinkTimed, Readied, Stepped, Visited;
    var copied: Outcome;
    if raw.symbolicLink {
      copied := SymbolicLink(raw, job, io, context);
    } else if raw.link {
      copied := HardLink(settings, raw, job, io, context);
    } else if S.CopiesData(raw, source) {
      copied := CopyData(settings, raw, job, source, prep.vacant, io, context);
    } else {
      copied := CopyLink(settings, raw, job, destination, prep.vacant, io, context);
    }
    ghost var after := io.fs();
    assert S.FileMade(context, settings, raw, job, old(io.fs()), source, destination, prep.vacant,
                      Stepped(copied, after));
    if !copied.ok {
      done := Undo(raw, job, S.WithoutCopy(memory, source.hostKey), prep.backup, parts + copied.parts, false, io,
                   context);
      return;
    }
    var recorded := Record(settings, job, memory, io, context);
    var times := Outcome([], true);
    if raw.symbolicLink || (!raw.link && !S.CopiesData(raw, source)) {
      times := SetTimes(settings, job.dst, false, source, "cp: preserving times for", io, context);
    }
    assert S.LinkTimed(context, settings, raw, job, after, source, Stepped(times, io.fs()));
    done := Done(recorded, parts + copied.parts + times.parts, times.ok, false);
  }

  // ----- Directories -----

  datatype Dir =
    | NoDir(parts: seq<Part>)
    | Dir(memory: S.Memory, parts: seq<Part>, made: bool, covered: bool, status: S.Lookup, restore: bool)

  ghost function Directed(dir: Dir, after: FileSystem): S.DirectoryReady
  {
    match dir
    case NoDir(parts) => S.NoDirectory(after, parts)
    case Dir(memory, parts, made, covered, status, restore) =>
      S.DirectoryAt(after, memory, parts, made, covered, status, restore)
  }

  method OpenDirectory(
    settings: S.Settings, raw: CpCmdRaw, job: S.Job, memory: S.Memory, status: FileStatus, io: BenchIO.IO,
    ghost context: S.Observed)
    returns (dir: Dir)
    requires Current(context, io)
    modifies io.fsRegion
    ensures Current(context, io)
    ensures S.DirectoryOpened(context, settings, raw, job, old(io.fs()), memory, status, Directed(dir, io.fs()))
    ensures dir.Dir? ==> dir.status == S.Found(status)
  {
    hide *;
    ghost var before := io.fs();
    var recorded := if job.covered then memory else S.WithCopy(memory, status.hostKey, job.dst);
    var said := if raw.verbose then [Out(S.CopiedText(job.src, job.dst, None))] else [];
    if S.OwnerFull(status.mode) {
      dir := Dir(recorded, said, true, true, S.Found(status), false);
      assert S.DirectoryOpened(context, settings, raw, job, before, memory, status, Directed(dir, before)) by {
        reveal S.DirectoryOpened, Directed;
      }
      return;
    }
    var widened := SetMode(job.dst, S.WithOwnerFull(status.mode), "cp: setting permissions for", false, io, context);
    ghost var step := Stepped(widened, io.fs());
    assert step == S.Step(io.fs(), widened.parts, widened.ok) by {
      reveal Stepped;
    }
    if !widened.ok {
      dir := NoDir(widened.parts);
    } else {
      dir := Dir(recorded, said + widened.parts, true, true, S.Found(status), true);
    }
    assert S.DirectoryOpened(context, settings, raw, job, before, memory, status, Directed(dir, io.fs())) by {
      reveal S.DirectoryOpened, Directed;
      assert S.ModeSet(context, before, job.dst, S.WithOwnerFull(status.mode), "cp: setting permissions for", false,
                       step);
    }
  }

  method MakeDirectory(
    settings: S.Settings, raw: CpCmdRaw, job: S.Job, memory: S.Memory, source: FileStatus, io: BenchIO.IO,
    ghost context: S.Observed)
    returns (dir: Dir)
    requires Current(context, io)
    modifies io.fsRegion, io.statusObservationsRegion
    ensures Current(context, io)
    ensures S.DirectoryMade(context, settings, raw, job, old(io.fs()), memory, source, Directed(dir, io.fs()))
    ensures dir.Dir? ==> dir.status.Found?
  {
    hide *;
    ghost var before := io.fs();
    var mode := S.DirectoryCreateMode(settings, source);
    var result := io.CreateDirectory(job.dst, mode);
    ghost var created := io.fs();
    var ok, err := result.Ok?, C.ResultErrno(result);
    assert Current(context, io) &&
           C.CreateDirectorySpec(before, context.now, context.trusted, context.umask, created, job.dst, mode, ok, err)
    by {
      reveal Current;
    }
    if !ok {
      var part := Failure("cp: cannot create directory", job.dst, err, io);
      dir := NoDir([part]);
      assert S.DirectoryMade(context, settings, raw, job, before, memory, source, Directed(dir, created)) by {
        reveal S.DirectoryMade, Directed;
      }
      return;
    }
    var status := Stat(job.dst, false, io, context);
    if status.Unfound? {
      var part := Failure("cp: cannot stat", job.dst, status.err, io);
      dir := NoDir([part]);
      assert S.DirectoryMade(context, settings, raw, job, before, memory, source, Directed(dir, created)) by {
        reveal S.DirectoryMade, Directed;
      }
      return;
    }
    dir := OpenDirectory(settings, raw, job, memory, status.status, io, context);
    assert S.DirectoryMade(context, settings, raw, job, before, memory, source, Directed(dir, io.fs())) by {
      reveal S.DirectoryMade;
    }
  }

  method PrepareDirectory(
    settings: S.Settings, raw: CpCmdRaw, job: S.Job, memory: S.Memory, source: FileStatus,
    destination: S.Destination, prep: Prep, io: BenchIO.IO, ghost context: S.Observed)
    returns (dir: Dir)
    requires Current(context, io) && prep.Go?
    modifies io.fsRegion, io.statusObservationsRegion
    ensures Current(context, io)
    ensures S.DirectoryPrepared(context, settings, raw, job, memory, source, destination,
                                Readied(prep, old(io.fs())), Directed(dir, io.fs()))
    ensures dir.Dir? ==> dir.status.Found?
  {
    hide *;
    reveal S.DirectoryPrepared, Directed, Readied;
    if !prep.vacant && destination.Present? && S.IsDirectory(destination.status) {
      return Dir(memory, [], false, job.covered, S.Found(destination.status), false);
    }
    dir := MakeDirectory(settings, raw, job, memory, source, io, context);
  }

  method Restore(
    settings: S.Settings, job: S.Job, mode: bv32, io: BenchIO.IO, ghost context: S.Observed)
    returns (outcome: Outcome)
    requires Current(context, io)
    modifies io.fsRegion
    ensures Current(context, io)
    ensures S.Restored(context, settings, job, old(io.fs()), mode, Stepped(outcome, io.fs()))
  {
    hide *;
    reveal S.Restored, Stepped;
    var restored := SetMode(job.dst, mode, "cp: preserving permissions for", false, io, context);
    outcome := Outcome(restored.parts, restored.ok || !settings.strict);
  }

  method RestoreWithheld(
    settings: S.Settings, job: S.Job, source: FileStatus, status: FileStatus, restore: bool, io: BenchIO.IO,
    ghost context: S.Observed)
    returns (outcome: Outcome)
    requires Current(context, io)
    modifies io.fsRegion, io.statusObservationsRegion
    ensures Current(context, io)
    ensures S.WithheldRestored(context, settings, job, old(io.fs()), source, status, restore,
                               Stepped(outcome, io.fs()))
  {
    hide *;
    ghost var before := io.fs();
    var mask := io.GetUmask();
    assert mask == context.umask by {
      reveal Current, C.GetUmaskSpec();
    }
    var withheld := S.Without(S.Withheld(settings, source), mask);
    if restore {
      outcome := Restore(settings, job, S.Union(status.mode, withheld), io, context);
      assert S.WithheldRestored(context, settings, job, before, source, status, restore, Stepped(outcome, io.fs()))
      by {
        reveal S.WithheldRestored;
      }
    } else if withheld == 0 {
      outcome := Outcome([], true);
      assert S.WithheldRestored(context, settings, job, before, source, status, restore, Stepped(outcome, before)) by {
        reveal S.WithheldRestored, Stepped;
      }
    } else {
      var present := Stat(job.dst, false, io, context);
      if present.Unfound? {
        var part := Failure("cp: cannot stat", job.dst, present.err, io);
        outcome := Outcome([part], false);
        assert S.WithheldRestored(context, settings, job, before, source, status, restore, Stepped(outcome, before))
        by {
          reveal S.WithheldRestored, Stepped;
        }
      } else if S.Has(present.status.mode, withheld) {
        outcome := Outcome([], true);
        assert S.WithheldRestored(context, settings, job, before, source, status, restore, Stepped(outcome, before))
        by {
          reveal S.WithheldRestored, Stepped;
        }
      } else {
        outcome := Restore(settings, job, S.Union(present.status.mode, withheld), io, context);
        assert S.WithheldRestored(context, settings, job, before, source, status, restore, Stepped(outcome, io.fs()))
        by {
          reveal S.WithheldRestored;
        }
      }
    }
  }

  method SetDirectoryMode(
    settings: S.Settings, job: S.Job, source: FileStatus, made: bool, status: S.Lookup, restore: bool,
    io: BenchIO.IO, ghost context: S.Observed, ghost directory: S.DirectoryReady)
    returns (outcome: Outcome)
    requires Current(context, io) && status.Found?
    requires directory.DirectoryAt? && directory.made == made && directory.status == status &&
             directory.restore == restore
    modifies io.fsRegion, io.statusObservationsRegion
    ensures Current(context, io)
    ensures S.DirectoryMode(context, settings, job, old(io.fs()), source, directory, Stepped(outcome, io.fs()))
  {
    hide *;
    reveal S.DirectoryMode, Stepped;
    if settings.keepMode {
      outcome := SetMode(job.dst, S.CopiedMode(settings, source, status), "cp: preserving permissions for", true, io,
                         context);
    } else if !made {
      outcome := Outcome([], true);
    } else if settings.defaultMode {
      var mask := io.GetUmask();
      assert mask == context.umask by {
        reveal Current, C.GetUmaskSpec();
      }
      outcome := SetMode(job.dst, S.Without(S.NewDirectoryMode(status.status), mask), "cp: setting permissions for",
                         true, io, context);
    } else {
      outcome := RestoreWithheld(settings, job, source, status.status, restore, io, context);
    }
  }

  method SetDirectoryAttributes(
    settings: S.Settings, job: S.Job, source: FileStatus, made: bool, status: S.Lookup, restore: bool,
    io: BenchIO.IO, ghost context: S.Observed, ghost directory: S.DirectoryReady)
    returns (outcome: Outcome)
    requires Current(context, io) && status.Found?
    requires directory.DirectoryAt? && directory.made == made && directory.status == status &&
             directory.restore == restore
    modifies io.fsRegion, io.statusObservationsRegion
    ensures Current(context, io)
    ensures S.DirectoryAttributes(context, settings, job, old(io.fs()), source, directory,
                                  Stepped(outcome, io.fs()))
  {
    hide *;
    reveal S.DirectoryAttributes, Stepped;
    var times := SetTimes(settings, job.dst, true, source, "cp: preserving times for", io, context);
    if !times.ok {
      return times;
    }
    var mode := SetDirectoryMode(settings, job, source, made, status, restore, io, context, directory);
    outcome := Outcome(times.parts + mode.parts, mode.ok);
  }

  // The copies of the entries of a source directory.
  method CopyEntries(
    settings: S.Settings, raw: CpCmdRaw, job: S.Job, source: FileStatus, vacant: bool, covered: bool,
    memory: S.Memory, io: BenchIO.IO, ghost context: S.Observed)
    returns (done: Done, ghost visit: S.Visit)
    requires Current(context, io) && |job.ancestors| < S.DepthLimit
    modifies io.fsRegion, io.dirHandlesRegion, io.stdinRegion, io.statusObservationsRegion
    ensures Current(context, io)
    ensures S.Entries(context, settings, raw, job, source, vacant, covered, old(io.fs()), memory, visit,
                      S.Gathered(io.fs(), done.memory, done.parts, done.ok, done.intoSelf))
    decreases S.DepthLimit - |job.ancestors|, 1
  {
    hide *;
    ghost var before := io.fs();
    if S.Crosses(raw, job, source) {
      done := Done(memory, [], true, false);
      visit := S.Visit(before, memory, [], true, false, []);
      assert S.Entries(context, settings, raw, job, source, vacant, covered, before, memory, visit,
                       S.Gathered(before, memory, [], true, false)) by {
        reveal S.Entries;
      }
      return;
    }
    var listed, openable, err, closeErr := ReadListing(job.src, io, context);
    var failure := if closeErr != 0 then closeErr else err;
    if failure != 0 {
      var part := Failure("cp: cannot access", job.src, failure, io);
      done := Done(memory, [part], false, false);
      visit := S.Visit(before, memory, [], true, false, []);
      assert S.Entries(context, settings, raw, job, source, vacant, covered, before, memory, visit,
                       S.Gathered(before, memory, [part], false, false)) by {
        reveal S.Entries;
        assert S.Listed(context, before, job.src, listed, openable, err, closeErr);
      }
      return;
    }
    var names := SortByInode(listed);
    ghost var children: seq<S.Visit> := [];
    var current := memory;
    var parts: seq<Part> := [];
    var ok, intoSelf := true, false;
    var i := 0;
    Proof.NoChildren();
    while i < |names| && !intoSelf
      invariant Current(context, io)
      invariant 0 <= i <= |names| && |children| == i
      invariant intoSelf ==> i > 0 && children[i - 1].intoSelf
      invariant forall k | 0 <= k < i - 1 :: !children[k].intoSelf
      invariant i > 0 && children[i - 1].intoSelf ==> intoSelf
      invariant current == if i == 0 then memory else children[i - 1].memory
      invariant io.fs() == if i == 0 then before else children[i - 1].after
      invariant forall k: nat | k < |children| ::
                  S.EntryCopied(
                    context, settings, raw, job, source, names, vacant, covered, before, memory, children, k)
      invariant parts == S.ChildParts(children)
      invariant ok == S.AllSucceeded(children)
      invariant intoSelf == S.AnyIntoSelf(children)
    {
      var child := S.Child(job, source, names[i].name, vacant, covered);
      assert |child.ancestors| == |job.ancestors| + 1 by {
        reveal S.Child;
      }
      var copied, inner := Copy(settings, raw, child, current, io, context);
      ghost var next := Visited(copied, io.fs(), inner);
      assert next.memory == copied.memory && next.ok == copied.ok && next.intoSelf == copied.intoSelf &&
             next.parts == copied.parts && next.after == io.fs() by {
        reveal Visited;
      }
      Proof.ExtendChildren(children, next);
      Proof.ExtendCopied(context, settings, raw, job, source, names, vacant, covered, before, memory, children,
                         next);
      children := children + [next];
      current := copied.memory;
      parts := parts + copied.parts;
      ok := ok && copied.ok;
      intoSelf := copied.intoSelf;
      assert children[i] == next;
      i := i + 1;
    }
    done := Done(current, parts, ok, intoSelf);
    visit := S.Visit(io.fs(), current, parts, ok, intoSelf, children);
    assert S.Traversed(context, settings, raw, job, source, names, vacant, covered, before, memory, visit) by {
      reveal S.Traversed;
    }
    assert S.Entries(context, settings, raw, job, source, vacant, covered, before, memory, visit,
                     S.Gathered(io.fs(), current, parts, ok, intoSelf)) by {
      reveal S.Entries;
      assert S.Listed(context, before, job.src, listed, openable, 0, 0);
      assert S.InodeOrder(listed, names);
    }
  }

  method CopyDirectory(
    settings: S.Settings, raw: CpCmdRaw, job: S.Job, memory: S.Memory, earlier: S.Memory, source: FileStatus,
    destination: S.Destination, prep: Prep, parts: seq<Part>, io: BenchIO.IO, ghost context: S.Observed)
    returns (done: Done, ghost children: seq<S.Visit>)
    requires Current(context, io) && prep.Go? && |job.ancestors| < S.DepthLimit
    modifies io.fsRegion, io.dirHandlesRegion, io.stdinRegion, io.statusObservationsRegion
    ensures Current(context, io)
    ensures S.DirectoryCopied(context, settings, raw, job, old(io.fs()), memory, earlier, source, destination,
                              Readied(prep, old(io.fs())), parts, Visited(done, io.fs(), children))
    decreases S.DepthLimit - |job.ancestors|, 2
  {
    hide *;
    reveal S.DirectoryCopied, Readied, Visited, Directed;
    children := [];
    if source.hostKey in job.ancestors {
      done := Undo(raw, job, earlier, prep.backup,
                   parts + [Diag("cp: cannot copy cyclic symbolic link " + S.Quoted(job.src) + "\n")], false, io,
                   context);
      return;
    }
    ghost var before := io.fs();
    var dir := PrepareDirectory(settings, raw, job, memory, source, destination, prep, io, context);
    ghost var directory := Directed(dir, io.fs());
    if dir.NoDir? {
      done := Undo(raw, job, earlier, prep.backup, parts + dir.parts, false, io, context);
      return;
    }
    var gathered, entries := CopyEntries(settings, raw, job, source, dir.made, dir.covered, dir.memory, io, context);
    children := entries.children;
    ghost var listed := io.fs();
    ghost var summary := S.Gathered(listed, gathered.memory, gathered.parts, gathered.ok, gathered.intoSelf);
    var recorded := Record(settings, job, gathered.memory, io, context);
    var attributes := SetDirectoryAttributes(settings, job, source, dir.made, dir.status, dir.restore, io, context,
                                             directory);
    done := Done(recorded, parts + dir.parts + gathered.parts + attributes.parts, gathered.ok && attributes.ok,
                 gathered.intoSelf);
    ghost var visit := Visited(done, io.fs(), children);
    assert visit.children == children && visit.after == io.fs() && visit.memory == recorded &&
           visit.parts == done.parts && visit.ok == done.ok && visit.intoSelf == done.intoSelf by {
      reveal Visited;
    }
    Proof.SameEntries(context, settings, raw, job, source, dir.made, dir.covered, directory.after,
                      directory.memory, entries, visit, summary);
    assert S.DirectoryCopied(context, settings, raw, job, before, memory, earlier, source, destination,
                             Readied(prep, before), parts, visit) by {
      reveal S.DirectoryCopied;
      assert S.DirectoryPrepared(context, settings, raw, job, memory, source, destination, Readied(prep, before),
                                 directory);
      assert directory.memory == dir.memory &&
             directory.parts == dir.parts && directory.made == dir.made && directory.covered == dir.covered by {
        reveal Directed;
      }
      assert S.Recorded(context, settings, job, summary.after, summary.memory, recorded);
      assert S.DirectoryAttributes(context, settings, job, summary.after, source, directory,
                                   S.Step(io.fs(), attributes.parts, attributes.ok)) by {
        reveal Stepped;
      }
    }
  }

  method Tabulate(
    settings: S.Settings, raw: CpCmdRaw, job: S.Job, memory: S.Memory, source: FileStatus,
    destination: S.Destination, prep: Prep, parts: seq<Part>, io: BenchIO.IO, ghost context: S.Observed)
    returns (done: Done, ghost children: seq<S.Visit>)
    requires Current(context, io) && prep.Go? && |job.ancestors| < S.DepthLimit
    modifies io.fsRegion, io.dirHandlesRegion, io.stdinRegion, io.statusObservationsRegion
    ensures Current(context, io)
    ensures S.Tabulated(context, settings, raw, job, old(io.fs()), memory, source, destination,
                        Readied(prep, old(io.fs())), parts, Visited(done, io.fs(), children))
    decreases S.DepthLimit - |job.ancestors|, 3
  {
    hide *;
    reveal S.Tabulated, Readied, Visited;
    children := [];
    var remembers := S.Remembers(settings, raw, job, source);
    if (S.IsDirectory(source) || remembers) && source.hostKey in memory.copies {
      var earlier := memory.copies[source.hostKey];
      if S.IsDirectory(source) {
        var itself := SameName(job.src, false, earlier, S.HeldEntry(settings, earlier), io, context);
        if itself {
          done := Undo(raw, job, memory, prep.backup,
                       parts + [Diag("cp: cannot copy a directory, " + S.Quoted(job.topSrc) + ", into itself, " +
                                     S.Quoted(job.topDst) + "\n")], true, io, context);
          return;
        }
        var repeated := SameName(job.dst, S.HeldEntry(settings, job.dst), earlier, S.HeldEntry(settings, earlier), io,
                                 context);
        if repeated {
          done := Done(memory, parts + [Diag("cp: warning: source directory " + S.Quoted(job.topSrc) +
                                             " specified more than once\n")], true, false);
          return;
        }
        if S.Follows(settings, job) {
          done, children := CopyDirectory(settings, raw, job, memory, memory, source, destination, prep, parts, io,
                                          context);
          return;
        }
        done := Undo(raw, job, memory, prep.backup,
                     parts + [Diag("cp: will not create hard link " + S.Quoted(job.dst) + " to directory " +
                                   S.Quoted(earlier) + "\n")], false, io, context);
        return;
      }
      var linked, ok := Alias(settings, raw, job, earlier, io, context);
      if ok {
        done := Done(memory, parts + linked, true, false);
        return;
      }
      done := Undo(raw, job, memory, prep.backup, parts + linked, false, io, context);
      return;
    }
    var table := if remembers then S.WithCopy(memory, source.hostKey, job.dst) else memory;
    if S.IsDirectory(source) {
      done, children := CopyDirectory(settings, raw, job, table, memory, source, destination, prep, parts, io,
                                      context);
    } else {
      done := CopyFile(settings, raw, job, table, source, destination, prep, parts, io, context);
    }
  }

  method ThroughMadeLink(
    settings: S.Settings, job: S.Job, memory: S.Memory, io: BenchIO.IO, ghost context: S.Observed)
    returns (through: bool)
    requires Current(context, io)
    modifies io.statusObservationsRegion
    ensures Current(context, io)
    ensures S.ThroughMadeLink(context, settings, job, io.fs(), memory, through)
  {
    hide *;
    reveal S.ThroughMadeLink;
    through := false;
    if job.ancestors == [] && settings.several && settings.backup == S.NoBackups {
      var present := Stat(job.dst, false, io, context);
      if present.Found? && S.IsSymlink(present.status) {
        through := Seen(memory.made, job.dst, present.status.hostKey, io, context);
      }
    }
  }

  method Deliver(
    settings: S.Settings, raw: CpCmdRaw, job: S.Job, memory: S.Memory, source: FileStatus,
    destination: S.Destination, prep: Prep, io: BenchIO.IO, ghost context: S.Observed)
    returns (done: Done, ghost children: seq<S.Visit>)
    requires Current(context, io) && prep.Go? && |job.ancestors| < S.DepthLimit
    modifies io.fsRegion, io.dirHandlesRegion, io.stdinRegion, io.statusObservationsRegion
    ensures Current(context, io)
    ensures S.Delivered(context, settings, raw, job, memory, source, destination, Readied(prep, old(io.fs())),
                        Visited(done, io.fs(), children))
    decreases S.DepthLimit - |job.ancestors|, 4
  {
    hide *;
    reveal S.Delivered, Readied, Visited;
    children := [];
    var through := ThroughMadeLink(settings, job, memory, io, context);
    if through {
      done := Done(memory, prep.parts + [Diag("cp: will not copy " + S.Quoted(job.src) +
                                              " through just-created symlink " + S.Quoted(job.dst) + "\n")],
                   false, false);
      return;
    }
    var said := if raw.verbose && !S.IsDirectory(source) then [Out(S.CopiedText(job.src, job.dst, prep.backup))]
    else [];
    done, children := Tabulate(settings, raw, job, memory, source, destination, prep, prep.parts + said, io, context);
  }

  method Copy(
    settings: S.Settings, raw: CpCmdRaw, job: S.Job, memory: S.Memory, io: BenchIO.IO, ghost context: S.Observed)
    returns (done: Done, ghost children: seq<S.Visit>)
    requires Current(context, io)
    modifies io.fsRegion, io.dirHandlesRegion, io.stdinRegion, io.statusObservationsRegion
    ensures Current(context, io)
    ensures S.Copied(context, settings, raw, job, old(io.fs()), memory, Visited(done, io.fs(), children))
    decreases S.DepthLimit - |job.ancestors|, 5
  {
    hide *;
    reveal S.Copied, S.Repeated, Visited, Readied;
    children := [];
    if |job.ancestors| >= S.DepthLimit {
      var part := Failure("cp: cannot stat", job.src, Errno.ENAMETOOLONG, io);
      done := Done(memory, [part], false, false);
      return;
    }
    var found := Stat(job.src, S.Follows(settings, job), io, context);
    if found.Unfound? {
      var part := Failure("cp: cannot stat", job.src, found.err, io);
      done := Done(memory, [part], false, false);
      return;
    }
    var source := found.status;
    if S.IsDirectory(source) && !raw.recursive {
      done := Done(memory, [Diag("cp: -r not specified; omitting directory " + S.Quoted(job.src) + "\n")], false,
                   false);
      return;
    }
    var tracked := job.ancestors == [] && settings.several;
    var seen := false;
    ghost var before := io.fs();
    if tracked && !S.IsDirectory(source) && settings.backup == S.NoBackups {
      seen := Seen(memory.sources, job.src, source.hostKey, io, context);
    }
    assert S.Repeated(context, settings, job, before, memory, source, seen);
    if seen {
      done := Done(memory, [Diag("cp: warning: source file " + S.Quoted(job.src) + " specified more than once\n")],
                   true, false);
      return;
    }
    var noted := if tracked then memory.(sources := memory.sources + [S.Remembered(job.src, source.hostKey)])
    else memory;
    var destination := Destined(settings, raw, job, source, io, context);
    if destination.Unreadable? {
      var part := Failure("cp: cannot stat", job.dst, destination.err, io);
      done := Done(noted, [part], false, false);
      return;
    }
    var prep := Prepare(settings, raw, job, noted, source, destination, io, context);
    ghost var ready := Readied(prep, io.fs());
    assert S.Prepared(context, settings, raw, job, before, noted, source, destination, ready);
    if prep.Halt? {
      done := Done(prep.memory, prep.parts, prep.ok, false);
      return;
    }
    done, children := Deliver(settings, raw, job, noted, source, destination, prep, io, context);
    assert S.Delivered(context, settings, raw, job, noted, source, destination, ready,
                       Visited(done, io.fs(), children));
  }

  // ----- --parents -----

  datatype Rung = Rung(parts: seq<Part>, ok: bool, newParent: bool, protection: seq<S.Protection>)

  ghost function Runged(rung: Rung, after: FileSystem): S.ParentStep
  {
    S.ParentStep(after, rung.parts, rung.ok, rung.newParent, rung.protection)
  }

  method KeepParent(
    settings: S.Settings, name: string, path: Path, source: FileStatus, status: FileStatus, verbose: seq<Part>,
    io: BenchIO.IO, ghost context: S.Observed)
    returns (rung: Rung)
    requires Current(context, io)
    modifies io.fsRegion
    ensures Current(context, io)
    ensures S.KeptParent(context, settings, old(io.fs()), name, path, source, status, verbose,
                         Runged(rung, io.fs()))
    ensures rung.newParent
  {
    hide *;
    ghost var before := io.fs();
    var withheld := S.ParentWithheld(settings, source);
    var mask := io.GetUmask();
    assert mask == context.umask by {
      reveal Current, C.GetUmaskSpec();
    }
    var back := if S.Has(status.mode, withheld) then withheld else S.Without(withheld, mask);
    var restore := !settings.keepMode && (!S.Has(status.mode, back) || !S.OwnerFull(status.mode));
    var protection := [S.Protection(name, path, source, restore, S.Union(status.mode, back))];
    if S.OwnerFull(status.mode) {
      rung := Rung(verbose, true, true, protection);
      assert S.KeptParent(context, settings, before, name, path, source, status, verbose, Runged(rung, before)) by {
        reveal S.KeptParent, Runged;
      }
      return;
    }
    var widened := SetMode(path, S.WithOwnerFull(status.mode), "cp: setting permissions for", false, io, context);
    ghost var step := Stepped(widened, io.fs());
    assert step == S.Step(io.fs(), widened.parts, widened.ok) by {
      reveal Stepped;
    }
    rung := Rung(verbose + widened.parts, widened.ok, true, if widened.ok then protection else []);
    assert S.KeptParent(context, settings, before, name, path, source, status, verbose, Runged(rung, io.fs())) by {
      reveal S.KeptParent, Runged;
      assert S.ModeSet(context, before, path, S.WithOwnerFull(status.mode), "cp: setting permissions for", false, step);
    }
  }

  method MakeMissingParent(
    settings: S.Settings, name: string, path: Path, source: FileStatus, said: bool, io: BenchIO.IO,
    ghost context: S.Observed)
    returns (rung: Rung)
    requires Current(context, io)
    modifies io.fsRegion, io.statusObservationsRegion
    ensures Current(context, io)
    ensures S.MissingParent(context, settings, old(io.fs()), name, path, source, said, Runged(rung, io.fs()))
    ensures rung.newParent
  {
    hide *;
    ghost var before := io.fs();
    var mode := S.ParentCreateMode(settings, source);
    var result := io.CreateDirectory(path, mode);
    ghost var created := io.fs();
    var ok, err := result.Ok?, C.ResultErrno(result);
    assert Current(context, io) &&
           C.CreateDirectorySpec(before, context.now, context.trusted, context.umask, created, path, mode, ok, err)
    by {
      reveal Current;
    }
    if !ok {
      var part := Failure("cp: cannot make directory", path, err, io);
      rung := Rung([part], false, true, []);
      assert S.MissingParent(context, settings, before, name, path, source, said, Runged(rung, created)) by {
        reveal S.MissingParent, Runged;
      }
      return;
    }
    var verbose := if said then [Out(S.ParentText(name, path))] else [];
    var made := Stat(path, false, io, context);
    if made.Unfound? {
      var part := Failure("cp: failed to get attributes of", path, made.err, io);
      rung := Rung(verbose + [part], false, true, []);
      assert S.CreatedParent(context, settings, created, name, path, source, said, Runged(rung, created)) by {
        reveal S.CreatedParent, Runged;
      }
    } else {
      rung := KeepParent(settings, name, path, source, made.status, verbose, io, context);
      assert S.CreatedParent(context, settings, created, name, path, source, said, Runged(rung, io.fs())) by {
        reveal S.CreatedParent;
      }
    }
    assert S.MissingParent(context, settings, before, name, path, source, said, Runged(rung, io.fs())) by {
      reveal S.MissingParent, Runged;
    }
  }

  method MakeParent(
    settings: S.Settings, raw: CpCmdRaw, directory: string, name: string, newParent: bool, io: BenchIO.IO,
    ghost context: S.Observed)
    returns (rung: Rung)
    requires Current(context, io)
    modifies io.fsRegion, io.statusObservationsRegion
    ensures Current(context, io)
    ensures S.ParentMade(context, settings, raw, directory, name, old(io.fs()), newParent, Runged(rung, io.fs()))
  {
    hide *;
    reveal S.ParentMade, S.SourceWanted, S.FoundDirectory, S.AttributesFailure, Runged;
    ghost var before := io.fs();
    var path := S.Concat(directory, name);
    var present := Stat(path, true, io, context);
    var wanted := present.Unfound? || S.RestoresParents(settings);
    var found := S.Unfound(0);
    if wanted {
      found := Stat(name, true, io, context);
    }
    assert S.SourceWanted(context, before, name, wanted, found);
    if wanted && !S.FoundDirectory(found) {
      var part := Failure("cp: failed to get attributes of", name,
                          if found.Unfound? then found.err else Errno.ENOTDIR, io);
      return Rung([part], false, newParent, []);
    }
    if present.Unfound? {
      rung := MakeMissingParent(settings, name, path, found.status, raw.verbose, io, context);
      return;
    }
    if !S.IsDirectory(present.status) {
      return Rung([Diag("cp: " + S.Quoted(path) + " exists but is not a directory\n")], false, newParent, []);
    }
    return Rung([], true, false, if wanted then [S.Protection(name, path, found.status, false, 0)] else []);
  }

  method ParentPrefixes(arg: string) returns (names: seq<string>)
    ensures S.ParentNames(arg, names)
    ensures names == [] <==> forall i: nat :: !S.Boundary(arg, i)
  {
    hide *;
    reveal S.ParentNames, S.Boundary;
    names := [];
    var i: nat := 0;
    while i < |arg|
      invariant i <= |arg|
      invariant forall k | 0 <= k < |names| ::
                  |names[k]| < i && S.Boundary(arg, |names[k]|) && names[k] == arg[..|names[k]|]
      invariant forall k, l | 0 <= k < l < |names| :: |names[k]| < |names[l]|
      invariant forall j: nat | j < i && S.Boundary(arg, j) :: exists k | 0 <= k < |names| :: |names[k]| == j
    {
      if S.Boundary(arg, i) {
        ghost var previous := names;
        names := names + [arg[..i]];
        assert |names[|previous|]| == i;
        forall j: nat | j < i && S.Boundary(arg, j)
          ensures exists k | 0 <= k < |names| :: |names[k]| == j
        {
          var k :| 0 <= k < |previous| && |previous[k]| == j;
          assert names[k] == previous[k];
        }
      }
      i := i + 1;
    }
    if names != [] {
      assert S.Boundary(arg, |names[0]|);
    }
  }

  method MakeParents(
    settings: S.Settings, raw: CpCmdRaw, directory: string, arg: string, newParent: bool, io: BenchIO.IO,
    ghost context: S.Observed)
    returns (parts: seq<Part>, ok: bool, newer: bool, protections: seq<S.Protection>)
    requires Current(context, io)
    modifies io.fsRegion, io.statusObservationsRegion
    ensures Current(context, io)
    ensures S.MadeParents(context, settings, raw, directory, arg, old(io.fs()), newParent,
                          S.ParentsMade(io.fs(), parts, ok, newer, protections))
  {
    hide *;
    reveal S.MadeParents;
    ghost var before := io.fs();
    var names := ParentPrefixes(arg);
    if names == [] {
      return [], true, newParent, [];
    }
    var above := S.DirName(S.Concat(directory, arg));
    var present := Stat(above, true, io, context);
    if present.Found? && S.IsDirectory(present.status) {
      return [], true, false, [];
    }
    if present.Found? {
      return [Diag("cp: " + S.Quoted(above) + " exists but is not a directory\n")], false, newParent, [];
    }
    ghost var steps: seq<S.ParentStep> := [];
    parts, ok, newer, protections := [], true, newParent, [];
    var i := 0;
    Proof.NoSteps();
    while i < |names| && ok
      invariant Current(context, io)
      invariant 0 <= i <= |names| && |steps| == i
      invariant ok ==> forall k | 0 <= k < i :: steps[k].ok
      invariant !ok ==> i > 0 && !steps[i - 1].ok
      invariant forall k | 0 <= k < i - 1 :: steps[k].ok
      invariant io.fs() == if i == 0 then before else steps[i - 1].after
      invariant forall k: nat | k < |steps| ::
                  S.ParentStepMade(context, settings, raw, directory, names, before, newParent, steps, k)
      invariant parts == S.StepParts(steps) && protections == S.StepProtections(steps)
      invariant i > 0 ==> ok == steps[i - 1].ok
      invariant newer == if i == 0 then newParent else steps[i - 1].newParent
    {
      var rung := MakeParent(settings, raw, directory, names[i], newer, io, context);
      ghost var next := Runged(rung, io.fs());
      Proof.ExtendSteps(steps, next);
      Proof.ExtendMade(context, settings, raw, directory, names, before, newParent, steps, next);
      assert next.parts == rung.parts && next.ok == rung.ok && next.newParent == rung.newParent &&
             next.protection == rung.protection && next.after == io.fs() by {
        reveal Runged;
      }
      steps := steps + [next];
      parts := parts + rung.parts;
      protections := protections + rung.protection;
      ok, newer := rung.ok, rung.newParent;
      i := i + 1;
    }
    assert |steps| > 0;
    assert S.StepsMade(context, settings, raw, directory, names, before, newParent, steps) by {
      reveal S.StepsMade;
    }
  }

  method Protect(
    settings: S.Settings, protection: S.Protection, io: BenchIO.IO, ghost context: S.Observed)
    returns (outcome: Outcome)
    requires Current(context, io)
    modifies io.fsRegion
    ensures Current(context, io)
    ensures S.Protected(context, settings, old(io.fs()), protection, Stepped(outcome, io.fs()))
  {
    hide *;
    reveal S.Protected, S.ProtectedMode, Stepped;
    var times := SetTimes(settings, protection.path, true, protection.source, "cp: failed to preserve times for", io,
                          context);
    if !times.ok {
      return times;
    }
    ghost var timed := io.fs();
    var mode := Outcome([], true);
    if settings.keepMode {
      mode := SetMode(protection.path, protection.source.mode, "cp: preserving permissions for", true, io, context);
    } else if protection.restore {
      mode := SetMode(protection.path, protection.mode, "cp: failed to preserve permissions for", false, io, context);
    }
    assert S.ProtectedMode(context, settings, timed, protection, Stepped(mode, io.fs()));
    outcome := Outcome(times.parts + mode.parts, mode.ok);
  }

  method Reprotect(
    settings: S.Settings, protections: seq<S.Protection>, io: BenchIO.IO, ghost context: S.Observed)
    returns (outcome: Outcome)
    requires Current(context, io)
    modifies io.fsRegion
    ensures Current(context, io)
    ensures S.Reprotected(context, settings, old(io.fs()), protections, Stepped(outcome, io.fs()))
    decreases |protections|
  {
    hide *;
    reveal S.Reprotected, Stepped;
    if protections == [] {
      return Outcome([], true);
    }
    var first := Protect(settings, protections[|protections| - 1], io, context);
    if !first.ok {
      return first;
    }
    var rest := Reprotect(settings, protections[..|protections| - 1], io, context);
    outcome := Outcome(first.parts + rest.parts, rest.ok);
  }

  // ----- The operands -----

  method CopyInto(
    settings: S.Settings, raw: CpCmdRaw, directory: string, arg: string, memory: S.Memory, newParent: bool,
    io: BenchIO.IO, ghost context: S.Observed)
    returns (next: S.Memory, newer: bool, parts: seq<Part>, ok: bool)
    requires Current(context, io)
    modifies io.fsRegion, io.dirHandlesRegion, io.stdinRegion, io.statusObservationsRegion
    ensures Current(context, io)
    ensures S.CopiedInto(context, settings, raw, directory, arg, old(io.fs()), memory, newParent,
                         S.Operand(io.fs(), next, newer, parts, ok))
  {
    hide *;
    ghost var before := io.fs();
    var source := if raw.stripTrailingSlashes then S.Stripped(arg) else arg;
    if raw.parents {
      var trimmed := S.Stripped(source);
      var said, made, missing, protections := MakeParents(settings, raw, directory, trimmed, newParent, io, context);
      ghost var parents := S.ParentsMade(io.fs(), said, made, missing, protections);
      assert S.MadeParents(context, settings, raw, directory, trimmed, before, newParent, parents);
      if !made {
        next, newer, parts, ok := memory, missing, said, false;
        assert S.CopiedInto(context, settings, raw, directory, arg, before, memory, newParent,
                            S.Operand(io.fs(), next, newer, parts, ok)) by {
          reveal S.CopiedInto;
        }
        return;
      }
      var job := S.OperandJob(source, S.Concat(directory, trimmed), missing, false);
      var done, children := Copy(settings, raw, job, memory, io, context);
      ghost var visit := Visited(done, io.fs(), children);
      assert S.Copied(context, settings, raw, job, parents.after, memory, visit);
      assert visit.after == io.fs() && visit.memory == done.memory && visit.parts == done.parts &&
             visit.ok == done.ok by {
        reveal Visited;
      }
      var restored := Reprotect(settings, protections, io, context);
      ghost var protected := Stepped(restored, io.fs());
      assert protected.after == io.fs() && protected.parts == restored.parts && protected.ok == restored.ok by {
        reveal Stepped;
      }
      assert S.Reprotected(context, settings, visit.after, parents.protections, protected);
      next, newer, parts, ok := done.memory, missing, said + done.parts + restored.parts, done.ok && restored.ok;
      assert S.CopiedInto(context, settings, raw, directory, arg, before, memory, newParent,
                          S.Operand(io.fs(), next, newer, parts, ok)) by {
        reveal S.CopiedInto;
      }
      return;
    }
    var base := S.BaseName(source);
    var name := if base == ".." then "." else base;
    var job := S.OperandJob(source, S.Concat(directory, name), newParent, false);
    var done, children := Copy(settings, raw, job, memory, io, context);
    ghost var visit := Visited(done, io.fs(), children);
    assert S.Copied(context, settings, raw, job, before, memory, visit);
    assert visit.after == io.fs() && visit.memory == done.memory && visit.parts == done.parts &&
           visit.ok == done.ok by {
      reveal Visited;
    }
    next, newer, parts, ok := done.memory, newParent, done.parts, done.ok;
    assert S.CopiedInto(context, settings, raw, directory, arg, before, memory, newParent,
                        S.Operand(io.fs(), next, newer, parts, ok)) by {
      reveal S.CopiedInto;
    }
  }

  method CopyAll(
    settings: S.Settings, raw: CpCmdRaw, directory: string, sources: seq<string>, io: BenchIO.IO,
    ghost context: S.Observed)
    returns (report: Report)
    requires Current(context, io)
    modifies io.fsRegion, io.dirHandlesRegion, io.stdinRegion, io.statusObservationsRegion
    ensures Current(context, io)
    ensures S.CopiedAll(context, settings, raw, directory, sources, old(io.fs()), io.fs(), report)
  {
    hide *;
    ghost var before := io.fs();
    ghost var operands: seq<S.Operand> := [];
    var memory := S.NoMemory;
    var newParent := false;
    var parts: seq<Part> := [];
    var ok := true;
    var local := settings.(several := |sources| >= 2, held := Some(directory));
    Proof.NoOperands();
    for i := 0 to |sources|
      invariant Current(context, io)
      invariant |operands| == i
      invariant io.fs() == if i == 0 then before else operands[i - 1].after
      invariant memory == if i == 0 then S.NoMemory else operands[i - 1].memory
      invariant newParent == (i > 0 && operands[i - 1].newParent)
      invariant forall k: nat | k < |operands| ::
          S.OperandCopied(context, local, raw, directory, sources, before, operands, k)
      invariant parts == S.OperandParts(operands)
      invariant ok == S.AllOperandsCopied(operands)
    {
      var after, missing, said, copied := CopyInto(local, raw, directory, sources[i], memory, newParent, io, context);
      ghost var next := S.Operand(io.fs(), after, missing, said, copied);
      Proof.ExtendOperands(operands, next);
      Proof.ExtendOperandsEach(context, local, raw, directory, sources, before, operands, next);
      operands := operands + [next];
      parts := parts + said;
      ok := ok && copied;
      memory, newParent := after, missing;
    }
    report := Report(parts, if ok then 0 else 1);
    assert S.CopiedAll(context, settings, raw, directory, sources, before, io.fs(), report) by {
      reveal S.CopiedAll;
    }
  }

  method CopyOnto(
    settings: S.Settings, raw: CpCmdRaw, source: string, dest: string, newDst: bool, io: BenchIO.IO,
    ghost context: S.Observed)
    returns (report: Report)
    requires Current(context, io)
    modifies io.fsRegion, io.dirHandlesRegion, io.stdinRegion, io.statusObservationsRegion
    ensures Current(context, io)
    ensures S.CopiedOnto(context, settings, raw, source, dest, newDst, old(io.fs()), io.fs(), report)
  {
    hide *;
    reveal S.CopiedOnto, S.Redirected, Visited, S.OperandJob;
    if raw.parents {
      return Rejected(S.UsageText(Utf8.Encode("cp: with --parents, the destination must be a directory")), 1);
    }
    ghost var before := io.fs();
    var choice, kind := S.Chosen(dest, false), settings.backup;
    if raw.force && settings.backup != S.NoBackups && source == dest && !newDst {
      var present := Stat(dest, true, io, context);
      if present.Found? && present.status.kind == RegularKind {
        choice := BackupName(settings.backup, settings.suffix, dest, io, context);
        kind := S.NoBackups;
      }
    }
    assert S.Redirected(context, settings, raw, source, dest, newDst, before, kind, choice);
    if choice.OutOfMemory? {
      return Rejected("cp: memory exhausted\n", 1);
    }
    if choice.PartlyListed? {
      var part := Failure("cp: cannot backup", dest, Errno.EILSEQ, io);
      return Rejected(part.text, 1);
    }
    if choice.Shortened? {
      return Rejected(S.ShortenedName(), 1);
    }
    var job := S.OperandJob(source, choice.name, false, newDst);
    var done, children := Copy(settings.(backup := kind), raw, job, S.NoMemory, io,
                               context);
    report := Report(done.parts, if done.ok then 0 else 1);
  }

  method Run(settings: S.Settings, raw: CpCmdRaw, io: BenchIO.IO, ghost context: S.Observed) returns (report: Report)
    requires Current(context, io)
    modifies io.fsRegion, io.dirHandlesRegion, io.stdinRegion, io.statusObservationsRegion
    ensures Current(context, io)
    ensures S.Ran(context, settings, raw, old(io.fs()), io.fs(), report)
  {
    hide *;
    reveal S.Ran, S.TargetText, Rejected;
    var operands := raw.operands;
    var target := raw.targetDirectory;
    if operands == [] {
      return Rejected(S.UsageText("cp: missing file operand"), 1);
    } else if |operands| == 1 && target.None? {
      return Rejected(S.UsageText(
                        Utf8.Encode("cp: missing destination file operand after ") + S.Quoted(operands[0])), 1);
    } else if raw.noTargetDirectory && target.Some? {
      return Rejected(Utf8.Encode("cp: cannot combine --target-directory (-t) and --no-target-directory (-T)\n"), 1);
    } else if raw.noTargetDirectory && |operands| > 2 {
      return Rejected(S.UsageText("cp: extra operand " + S.Quoted(operands[2])), 1);
    } else if raw.noTargetDirectory {
      report := CopyOnto(settings, raw, operands[0], operands[1], false, io, context);
    } else if target.Some? {
      var found := Stat(target.value, true, io, context);
      if found.Found? && S.IsDirectory(found.status) {
        report := CopyAll(settings, raw, target.value, operands, io, context);
      } else {
        var part := Failure("cp: target directory", target.value,
                            if found.Unfound? then found.err else Errno.ENOTDIR, io);
        report := Rejected(part.text, 1);
      }
    } else {
      var last := operands[|operands| - 1];
      var found := Stat(last, true, io, context);
      if found.Found? && S.IsDirectory(found.status) {
        report := CopyAll(settings, raw, last, operands[..|operands| - 1], io, context);
      } else if |operands| > 2 {
        var part := Failure("cp: target", last, if found.Unfound? then found.err else Errno.ENOTDIR, io);
        report := Rejected(part.text, 1);
      } else {
        report := CopyOnto(settings, raw, operands[0], last, found.Unfound? && found.err == Errno.ENOENT, io,
                           context);
      }
    }
  }

  // ----- The run -----

  method Variable(key: string, io: BenchIO.IO) returns (value: OptionalString)
    ensures S.Environment(io.env(), key, value)
  {
    var result := io.GetEnv(key);
    value := if result.Ok? then Some(result.v) else None;
    assert S.Environment(io.env(), key, value) by {
      assert C.GetEnvSpec(io.env(), key, result);
    }
  }

  method Configure(raw: CpCmdRaw, io: BenchIO.IO) returns (setup: S.Setup)
    ensures S.Configure(io.env(), raw, setup)
  {
    hide *;
    reveal S.Configure, S.BackupControl, S.Suffix;
    var update := S.UpdateOf(raw);
    if raw.link && raw.symbolicLink {
      return S.Refused(Rejected(S.UsageText(Utf8.Encode("cp: cannot make both hard and symbolic links")), 1));
    }
    if raw.backup && (update == UpdateNone || update == UpdateNoneFail) {
      return S.Refused(Rejected(S.UsageText(
                                  Utf8.Encode("cp: --backup is mutually exclusive with -n or --update=none-fail")), 1));
    }
    var control: S.Control;
    if raw.backupControl.Some? && raw.backupControl.value != "" {
      control := S.Control("backup type", raw.backupControl.value);
    } else {
      var value := Variable("VERSION_CONTROL", io);
      control := S.Control("$VERSION_CONTROL",
                           if value.Some? && value.value != "" then value.value else "existing");
    }
    assert S.BackupControl(io.env(), raw, control);
    var word := CliText.MatchWord(control.word, S.BackupWords());
    if raw.backup && !word.WordMatched? {
      return S.Refused(Rejected(CliText.InvalidWordText("cp", control.what, control.word, S.BackupWords()), 1));
    }
    if S.Kept(raw.preservations, AttrContext) {
      return S.Refused(Rejected(
                         Utf8.Encode("cp: cannot preserve security context without an SELinux-enabled kernel\n"), 1));
    }
    if S.Kept(raw.preservations, AttrXattr) {
      return S.Refused(Rejected(
                         Utf8.Encode(
                           "cp: cannot preserve extended attributes, cp is built without xattr support\n"), 1));
    }
    var variable := Variable("SIMPLE_BACKUP_SUFFIX", io);
    var given := if raw.suffix.Some? then raw.suffix else variable;
    var suffix := if given.Some? && S.SimpleSuffix(given.value) then given.value else "~";
    assert S.Suffix(io.env(), raw, suffix);
    var posixly := Variable("POSIXLY_CORRECT", io);
    setup := S.Configured(S.Settings(
                            if raw.dereference != DerefUnsaid then raw.dereference
                            else if raw.recursive && !raw.link then DerefNever
                            else DerefAlways,
                            update,
                            if raw.backup && word.WordMatched? then word.meaning else S.NoBackups,
                            suffix,
                            S.Kept(raw.preservations, AttrMode),
                            S.Kept(raw.preservations, AttrTimestamps),
                            S.Kept(raw.preservations, AttrOwnership),
                            S.Kept(raw.preservations, AttrLinks),
                            S.ModeRefused(raw.preservations),
                            exists i | 0 <= i < |raw.preservations| ::
                              raw.preservations[i].PreserveDefault? || raw.preservations[i].Preserve?,
                            posixly.Some?,
                            false,
                            None));
  }

  method Perform(raw: CpCmdRaw, io: BenchIO.IO) returns (report: Report)
    modifies io.fsRegion, io.dirHandlesRegion, io.stdinRegion, io.statusObservationsRegion
    ensures S.PreparedSpec(raw, io, report)
  {
    hide *;
    reveal S.PreparedSpec, Current, Printed, Rejected;
    ghost var context := S.Observed(io.now(), io.umask(), io.credentials(), io.trustedFilesystem(),
                                    io.trustedStreams(), io.stdin(), io.trustedNativeFailures(),
                                    io.statusObservations(), io.dirHandles());
    assert Current(context, io);
    match raw.mode {
      case ModeRun =>
        var setup := Configure(raw, io);
        if setup.Refused? {
          report := setup.report;
        } else {
          report := Run(setup.settings, raw, io, context);
        }
        assert context.statuses == io.statusObservations() && context.handles == io.dirHandles() &&
               context.input.bytes == io.stdin().bytes by {
          reveal Current;
        }
      case ModeHelp =>
        report := Printed(Utf8.Encode(S.HelpText()), 0);
      case ModeVersion =>
        report := Printed(Utf8.Encode(S.VersionText()), 0);
      case ModeManyTargets =>
        report := Rejected("cp: multiple target directories specified\n", 1);
      case ModeInvalidUpdate(text) =>
        report := Rejected(CliText.InvalidWordText("cp", "--update", text, UpdateWords()), 1);
      case ModeInvalidPreserve(text) =>
        report := Rejected(CliText.InvalidWordText("cp", "--preserve", text, AttributeWords()), 1);
      case ModeInvalidNoPreserve(text) =>
        report := Rejected(CliText.InvalidWordText("cp", "--no-preserve", text, AttributeWords()), 1);
      case ModeInvalidSparse(text) =>
        report := Rejected(CliText.InvalidWordText("cp", "--sparse", text, SparseWords()), 1);
      case ModeInvalidReflink(text) =>
        report := Rejected(CliText.InvalidWordText("cp", "--reflink", text, ReflinkWords()), 1);
      case ModeUnsupported(option) =>
        report := Rejected(CliText.UnsupportedOptionText("cp", option), 1);
    }
  }

  method Print(report: Report, io: BenchIO.IO) returns (exit: int)
    modifies io.stdoutRegion, io.stderrRegion
    ensures Emitted(io, report, S.OnWriteError, exit)
  {
    var output := Output(report.parts);
    var committed: nat, outErr := 0, 0;
    var reason := "";
    if output != [] {
      var result := io.WriteStdout(output);
      committed, outErr := C.WriteResultCommitted(result), C.ResultErrno(result);
      reason := io.GetCLocaleErrnoText(outErr);
    }
    var errors := ErrorOutput(report.parts, S.OnWriteError, committed, outErr, reason);
    var errCommitted: nat, errErr := 0, 0;
    if errors != [] {
      var result := io.WriteStderr(errors);
      errCommitted, errErr := C.WriteResultCommitted(result), C.ResultErrno(result);
    }
    exit := if outErr != 0 || errErr != 0 then S.OnWriteError.exit else report.exit;
    assert StdoutWritten(old(io.stdout()), io.trustedStreams(), io.stdout(), output, committed, outErr);
    assert StderrWritten(old(io.stderr()), io.trustedStreams(), io.stderr(),
                         ErrorOutput(report.parts, S.OnWriteError, committed, outErr, C.CLocaleErrnoTextResult(outErr)),
                         errCommitted, errErr);
  }

  method RunCore(raw: CpCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.fsRegion, io.dirHandlesRegion, io.stdinRegion, io.statusObservationsRegion, io.stdoutRegion,
             io.stderrRegion
    ensures S.PreparedSpec(raw, io, report) && Emitted(io, report, S.OnWriteError, exit)
  {
    var planned := Perform(raw, io);
    exit := Print(planned, io);
    report := planned;
  }
}
