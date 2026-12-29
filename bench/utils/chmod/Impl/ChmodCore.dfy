include "../Spec/ChmodSpec.dfy"
include "ChmodModeCore.dfy"
include "../Proof/ChmodModeProof.dfy"
include "../Proof/ChmodProof.dfy"

module ChmodCore {
  import BenchIO
  import C = IOContract
  import Errno = Errnos
  import CliText
  import Utf8 = Utf8Semantics
  import Quote = StringEscaping
  import Sequences
  import Mode = ChmodModeSpec
  import P = ChmodModeCore
  import MP = ChmodModeProof
  import Proof = ChmodProof
  import opened BenchWorld
  import opened Emission
  import opened ChmodSchema
  import opened ChmodSpec

  ghost function Now(io: BenchIO.IO): State
    reads io.fsRegion, io.directoryStateRegion
  {
    State(io.fs(), Uncounted(io.cwdContext()))
  }

  // `env` holds the observations of this run.
  ghost predicate Current(env: Env, io: BenchIO.IO)
    reads io.nowRegion, io.trustedNativeFailuresRegion, io.directoryStateRegion
  {
    env == Env(io.now(), io.trustedNativeFailures(), io.statusObservations(), io.directoryObservations())
  }

  // ---------------------------------------------------------------------------
  // One call each
  // ---------------------------------------------------------------------------

  method Status(place: Place, follow: bool, io: BenchIO.IO, ghost env: Env) returns (status: IOResult<FileStatus>)
    requires Current(env, io) && Proof.Reachable(Now(io), place)
    modifies io.directoryStateRegion, io.statusObservationsRegion
    ensures Current(env, io) && Now(io) == old(Now(io))
    ensures Statted(env, Now(io), place, follow, status)
  {
    hide *;
    reveal Current, Now, Uncounted, Statted, Proof.Reachable, Proof.IsOpen;
    ghost var context := io.cwdContext();
    ghost var cursor := io.statusCursor();
    match place {
      case AtCwd(path) =>
        status := io.GetFileStatusAtCwd(path, follow);
      case Member(directory, name) =>
        assert C.DirectoryParentAnchorForContextRequestFields(io.fs(), context, directory, name) by {
          reveal C.DirectoryParentAnchorForContextRequestFields;
        }
        status := io.GetFileStatusAtDir(directory, name, follow);
    }
    assert Uncounted(io.cwdContext()) == Uncounted(context) by {
      reveal C.CwdContextReadStepFields;
    }
    assert Uncounted(context).(ordinal := context.ordinal) == context;
    assert Now(io).context.(ordinal := context.ordinal) == context;
    assert io.statusCursor() == cursor + 1 by {
      reveal C.GetFileStatusAtCwdSpec, C.GetFileStatusAtDirSpec;
    }
    assert StattedAt(env, Now(io), place, follow, status, context.ordinal, cursor) by {
      reveal StattedAt;
    }
    assert Statted(env, Now(io), place, follow, status) by {
      reveal Statted;
    }
  }

  method SetMode(place: Place, follow: bool, mode: bv32, io: BenchIO.IO, ghost env: Env) returns (err: int)
    requires Current(env, io) && Proof.Reachable(Now(io), place)
    modifies io.fsRegion, io.directoryStateRegion
    ensures Current(env, io) && Proof.Kept(old(Now(io)), Now(io))
    ensures ModeSet(env, old(Now(io)), place, follow, mode, Now(io), err)
  {
    hide *;
    reveal Current, Now, Uncounted, ModeSet, Proof.Reachable, Proof.IsOpen;
    ghost var fs := io.fs();
    ghost var context := io.cwdContext();
    var result: IOResult<Unit>;
    match place {
      case AtCwd(path) =>
        result := io.SetFileModeAtCwd(path, follow, mode);
        err := C.ResultErrno(result);
        assert C.SetFileModeFromCwdTargetContractFields(
            fs, context, env.now, io.fs(), io.cwdContext(),
            C.ResolvePathAtCwdForMetadataFields(fs, context, path, follow), mode, err == 0, err) by {
          reveal C.SetFileModeAtCwdSpec;
        }
        Proof.ModeKept(fs, context, env.now, io.fs(), io.cwdContext(),
                       C.ResolvePathAtCwdForMetadataFields(fs, context, path, follow), mode, err);
      case Member(directory, name) =>
        assert C.DirectoryParentAnchorForContextRequestFields(io.fs(), context, directory, name) by {
          reveal C.DirectoryParentAnchorForContextRequestFields;
        }
        result := io.SetFileModeAtDir(directory, name, follow, mode);
        err := C.ResultErrno(result);
        assert C.SetFileModeFromCwdTargetContractFields(
            fs, context, env.now, io.fs(), io.cwdContext(),
            C.ResolvePathAtDirContextForMetadataFields(fs, context, directory, name, follow), mode, err == 0, err) by {
          reveal C.SetFileModeAtDirSpec;
        }
        Proof.ModeKept(fs, context, env.now, io.fs(), io.cwdContext(),
                       C.ResolvePathAtDirContextForMetadataFields(fs, context, directory, name, follow), mode, err);
    }
    assert Uncounted(context).(ordinal := context.ordinal) == context;
    assert old(Now(io)).context.(ordinal := context.ordinal) == context;
    assert Proof.Kept(old(Now(io)), Now(io)) by {
      reveal Proof.Kept;
    }
  }

  method Open(place: Place, io: BenchIO.IO, ghost env: Env) returns (handle: int, err: int)
    requires Current(env, io) && Proof.Reachable(Now(io), place)
    modifies io.directoryStateRegion
    ensures Current(env, io) && Proof.Kept(old(Now(io)), Now(io))
    ensures Opened(env, old(Now(io)), place, Now(io), handle, err)
    ensures err == 0 ==>
              handle !in old(Now(io)).context.capabilities && handle in Now(io).context.capabilities &&
              Now(io).context.capabilities ==
              old(Now(io)).context.capabilities[handle := Now(io).context.capabilities[handle]] &&
              Proof.Readable(Now(io), handle) && Proof.IsOpen(Now(io), handle)
    ensures err != 0 ==> Now(io) == old(Now(io))
  {
    hide *;
    reveal Current, Now, Uncounted, Opened, Proof.Reachable, Proof.IsOpen;
    ghost var fs := io.fs();
    ghost var context := io.cwdContext();
    var result: IOResult<int>;
    ghost var resolved: IOResult<CwdTarget>;
    match place {
      case AtCwd(path) =>
        result := io.OpenDirAtCwd(path, false);
        handle, err := C.ResultValue(result, 0), C.ResultErrno(result);
        resolved := C.ResolvePathAtCwdForMetadataFields(fs, context, path, true);
        assert C.OpenDirFromCwdTargetContractFields(fs, context, io.cwdContext(), resolved, false, err == 0, handle, err) by {
          reveal C.OpenDirAtCwdSpec;
        }
      case Member(directory, name) =>
        assert C.DirectoryParentAnchorForContextRequestFields(io.fs(), context, directory, name) by {
          reveal C.DirectoryParentAnchorForContextRequestFields;
        }
        result := io.OpenDirAtDir(directory, name, false);
        handle, err := C.ResultValue(result, 0), C.ResultErrno(result);
        resolved := C.ResolvePathAtDirContextForMetadataFields(fs, context, directory, name, true);
        assert C.OpenDirFromCwdTargetContractFields(fs, context, io.cwdContext(), resolved, false, err == 0, handle, err) by {
          reveal C.OpenDirAtDirSpec;
        }
    }
    Proof.OpenKept(fs, context, io.cwdContext(), resolved, handle, err);
    assert Uncounted(context).(ordinal := context.ordinal) == context;
    assert old(Now(io)).context.(ordinal := context.ordinal) == context;
    assert Proof.Kept(old(Now(io)), Now(io)) &&
           (err == 0 ==> Proof.Readable(Now(io), handle) && Proof.IsOpen(Now(io), handle)) by {
      reveal Proof.Kept, Proof.Readable, Proof.IsOpen;
    }
  }

  // One readdir() of an open directory whose names have not all been read.
  method ReadName(handle: int, io: BenchIO.IO, ghost env: Env) returns (result: IOResult<DirectoryRead>)
    requires Current(env, io) && Proof.Readable(Now(io), handle)
    modifies io.directoryStateRegion
    ensures Current(env, io) && Proof.Readable(Now(io), handle)
    ensures Now(io).fs == old(Now(io)).fs && Now(io).context.topology == old(Now(io)).context.topology
    ensures Now(io).context.capabilities.Keys == old(Now(io)).context.capabilities.Keys
    ensures forall other | other in old(Now(io)).context.capabilities && other != handle ::
              Now(io).context.capabilities[other] == old(Now(io)).context.capabilities[other]
    ensures result.Ok? && result.v.DirectoryItem? ==>
              |Now(io).context.capabilities[handle].remaining| < |old(Now(io)).context.capabilities[handle].remaining|
    ensures result.Ok? <==> C.ResultErrno(result) == 0
    ensures exists response: DirectoryResponse ::
              DirectoryStep(env, old(Now(io)), DirectoryReadNext, handle, Now(io), response) &&
              response.err == C.ResultErrno(result) && (result.Ok? ==> response.read == result.v)
  {
    hide *;
    reveal Current, Now, Uncounted, Proof.Readable;
    ghost var layer := io.directoryState();
    ghost var fs := io.fs();
    ghost var context := io.cwdContext();
    ghost var cursor := io.statusCursor();
    assert C.DirectoryOperationCapabilitiesCurrentFields(
        io.directoryTopology(), io.directoryCapabilities(), DirectoryReadNext, handle, 0) by {
      reveal C.DirectoryOperationCapabilitiesCurrentFields;
    }
    result := io.ReadDirectoryCapability(handle);
    assert io.directoryState().model == layer.model;
    assert io.directoryObservations() == env.directories;
    ghost var request := C.DirectoryRequestForContextFields(fs, context, DirectoryReadNext, handle, 0, "", cursor);
    ghost var response := env.directories(request);
    assert result == C.DirectoryReadResultFields(response) by {
      reveal C.DirectoryRequestForContextFields;
    }
    assert C.ResultErrno(result) == response.err && (result.Ok? ==> result.v == response.read) by {
      reveal C.DirectoryReadResultFields, C.ResultErrno, C.IOErrorErrno;
    }
    assert Uncounted(context).(ordinal := context.ordinal) == context;
    assert Proof.Readable(State(fs, context), handle) by {
      reveal Proof.Readable;
    }
    Proof.ReadStep(fs, context, env.directories, handle, cursor, response, io.cwdContext());
    assert Proof.Readable(Now(io), handle) by {
      reveal Proof.Readable;
    }
    assert DirectoryStep(env, old(Now(io)), DirectoryReadNext, handle, Now(io), response) by {
      reveal DirectoryStep;
      assert old(Now(io)).context.(ordinal := context.ordinal) == context;
    }
  }

  method ReadNames(handle: int, io: BenchIO.IO, ghost env: Env) returns (names: seq<string>, err: int)
    requires Current(env, io) && Proof.Readable(Now(io), handle)
    modifies io.directoryStateRegion
    ensures Current(env, io) && Proof.Readable(Now(io), handle)
    ensures Listed(env, old(Now(io)), handle, names, err, Now(io))
    ensures Now(io).fs == old(Now(io)).fs && Now(io).context.topology == old(Now(io)).context.topology
    ensures Now(io).context.capabilities.Keys == old(Now(io)).context.capabilities.Keys
    ensures forall other | other in old(Now(io)).context.capabilities && other != handle ::
              Now(io).context.capabilities[other] == old(Now(io)).context.capabilities[other]
  {
    hide *;
    reveal Current, Proof.Readable;
    ghost var start := Now(io);
    ghost var states: seq<State> := [start];
    names, err := [], 0;
    while true
      invariant Current(env, io) && Proof.Readable(Now(io), handle)
      invariant Now(io).fs == start.fs && Now(io).context.topology == start.context.topology
      invariant Now(io).context.capabilities.Keys == start.context.capabilities.Keys
      invariant forall other | other in start.context.capabilities && other != handle ::
                  Now(io).context.capabilities[other] == start.context.capabilities[other]
      invariant |states| == |names| + 1 && states[0] == start && states[|names|] == Now(io)
      invariant forall k | 0 <= k < |names| :: Gave(env, states[k], handle, names[k], states[k + 1])
      decreases |Now(io).context.capabilities[handle].remaining|
    {
      ghost var before := Now(io);
      var result := ReadName(handle, io, env);
      ghost var response: DirectoryResponse :|
        DirectoryStep(env, before, DirectoryReadNext, handle, Now(io), response) &&
        response.err == C.ResultErrno(result) && (result.Ok? ==> response.read == result.v);
      if result.Err? || result.v.DirectoryEnd? {
        err := C.ResultErrno(result);
        assert Listed(env, start, handle, names, err, Now(io)) by {
          reveal Listed;
          assert states[|names|] == before;
        }
        return;
      }
      assert Gave(env, before, handle, result.v.name, Now(io)) by {
        reveal Gave;
      }
      names := names + [result.v.name];
      states := states + [Now(io)];
    }
  }

  method Close(handle: int, io: BenchIO.IO, ghost env: Env)
    requires Current(env, io)
    modifies io.directoryStateRegion
    ensures Current(env, io)
    ensures Closed(env, old(Now(io)), handle, Now(io))
    ensures Now(io).fs == old(Now(io)).fs && Now(io).context.topology == old(Now(io)).context.topology
    ensures Now(io).context.capabilities == old(Now(io)).context.capabilities - {handle}
  {
    hide *;
    reveal Current, Now, Uncounted;
    ghost var layer := io.directoryState();
    ghost var fs := io.fs();
    ghost var context := io.cwdContext();
    ghost var cursor := io.statusCursor();
    var _ := io.CloseDirectoryCapability(handle);
    assert io.directoryState().model == layer.model;
    assert io.directoryObservations() == env.directories;
    ghost var request := C.DirectoryRequestForContextFields(fs, context, DirectoryClose, handle, 0, "", cursor);
    ghost var response := env.directories(request);
    Proof.CloseStep(fs, context, env.directories, handle, cursor, response, io.cwdContext());
    assert Uncounted(context).(ordinal := context.ordinal) == context;
    assert old(Now(io)).context.(ordinal := context.ordinal) == context;
    assert DirectoryStep(env, old(Now(io)), DirectoryClose, handle, Now(io), response) by {
      reveal DirectoryStep;
    }
    assert Closed(env, old(Now(io)), handle, Now(io)) by {
      reveal Closed;
    }
  }

  // ---------------------------------------------------------------------------
  // Diagnostics
  // ---------------------------------------------------------------------------

  method ErrorText(err: int, io: BenchIO.IO) returns (text: Bytes)
    ensures text == Reason(err)
  {
    var message := io.GetCLocaleErrnoText(err);
    text := Utf8.Encode(message);
  }

  method CannotText(what: string, path: Path, err: int, io: BenchIO.IO) returns (text: Bytes)
    ensures text == Cannot(what, path, err)
  {
    var reason := ErrorText(err, io);
    text := Utf8.Encode("chmod: " + what + " ") + Quoted(path) + ": " + reason + "\n";
  }

  method UnreadableParts(job: Job, path: Path, err: int, io: BenchIO.IO) returns (parts: seq<Part>)
    ensures parts == Unreadable(job, path, err)
  {
    var text := CannotText("cannot read directory", path, err, io);
    parts := NotAccessed(job, path, text);
  }

  method UnfinishedParts(job: Job, path: Path, err: int, io: BenchIO.IO) returns (parts: seq<Part>)
    ensures parts == Unfinished(job, path, err)
  {
    var reason := ErrorText(err, io);
    parts := NotAccessed(job, path, "chmod: " + Quote.SpecQuoteFBytes(Utf8.Encode(path)) + ": " + reason + "\n");
  }

  // ---------------------------------------------------------------------------
  // One name
  // ---------------------------------------------------------------------------

  method Examine(place: Place, follow: bool, io: BenchIO.IO, ghost env: Env) returns (found: Found)
    requires Current(env, io) && Proof.Reachable(Now(io), place)
    modifies io.directoryStateRegion, io.statusObservationsRegion
    ensures Current(env, io) && Now(io) == old(Now(io))
    ensures Examined(env, Now(io), place, follow, found)
    ensures found.Present? ==> found.status.hostKey in Now(io).context.topology.objects
  {
    hide *;
    reveal Current, Proof.Reachable, Examined;
    var first := Status(place, follow, io, env);
    if first.Ok? {
      Proof.StatusKey(env, Now(io), place, follow, first);
      return Present(first.v);
    }
    if follow && C.ResultErrno(first) == Errno.ENOENT {
      var link := Status(place, false, io, env);
      found := if link.Ok? then Dangling(link.v) else Unavailable(C.ResultErrno(link));
      return;
    }
    found := Unavailable(C.ResultErrno(first));
  }

  method Compare(
    job: Job, place: Place, path: Path, was: bv32, wanted: bv32, answer: Outcome, io: BenchIO.IO, ghost env: Env)
    returns (outcome: Outcome, complaint: seq<Part>)
    requires Current(env, io) && Proof.Reachable(Now(io), place)
    modifies io.directoryStateRegion, io.statusObservationsRegion
    ensures Current(env, io) && Now(io) == old(Now(io))
    ensures Compared(job, env, place, path, was, wanted, Now(io), answer, outcome, complaint)
  {
    hide *;
    reveal Current, Proof.Reachable, Compared;
    if job.raw.verbosity == Quiet || answer != Changed {
      return answer, [];
    }
    if wanted & (Mode.SET_ID | Mode.STICKY) == 0 {
      outcome := if (was ^ wanted) & Mode.MODE_BITS != 0 then Changed else Unchanged;
      complaint := [];
      return;
    }
    var again := Status(place, true, io, env);
    if again.Err? {
      var text := CannotText("getting new attributes of", path, C.ResultErrno(again), io);
      outcome, complaint := Unchanged, Complaint(job.raw.silent, text);
      return;
    }
    outcome := if (was ^ again.v.mode) & Mode.MODE_BITS != 0 then Changed else Unchanged;
    complaint := [];
  }

  method SurpriseParts(job: Job, path: Path, was: bv32, wanted: bv32, isDir: bool, outcome: Outcome)
    returns (parts: seq<Part>)
    ensures parts == Surprise(job, path, was, wanted, isDir, outcome)
  {
    hide *;
    reveal Surprise;
    var naive := P.ComputeAdjusted(job.change, was, isDir, 0);
    var surprising := Surprising(job, outcome, wanted, naive);
    parts := if surprising then [Diag(SurpriseText(path, wanted, naive))] else [];
  }

  method Apply(job: Job, place: Place, path: Path, top: bool, status: FileStatus, io: BenchIO.IO, ghost env: Env)
    returns (parts: seq<Part>, failed: bool)
    requires Current(env, io) && Proof.Reachable(Now(io), place)
    modifies io.fsRegion, io.directoryStateRegion, io.statusObservationsRegion
    ensures Current(env, io) && Proof.Kept(old(Now(io)), Now(io))
    ensures Applied(job, env, place, path, top, status, old(Now(io)), Now(io), parts, failed)
  {
    hide *;
    reveal Current, Applied;
    ghost var start := Now(io);
    var was := status.mode & Mode.MODE_BITS;
    var isDir := status.kind == DirectoryKind;
    var wanted := P.ComputeAdjusted(job.change, was, isDir, job.umask);
    var links := Links(job.raw);
    var follow := links == Referent || (links == Unstated && top);
    var err := SetMode(place, follow, wanted, io, env);
    ghost var changed := Now(io);
    var answer := if err == 0 then Changed else if err == Errno.EOPNOTSUPP then NotApplied else Failed;
    Proof.KeptReachable(start, changed, place);
    var outcome, reread := Compare(job, place, path, was, wanted, answer, io, env);
    var surprise := SurpriseParts(job, path, was, wanted, isDir, outcome);
    var complaint := [];
    if answer == Failed {
      var text := CannotText("changing permissions of", path, err, io);
      complaint := Complaint(job.raw.silent, text);
    }
    parts := complaint + reread + Description(job.raw.verbosity, path, outcome, was, wanted) + surprise;
    failed := outcome == Failed || surprise != [];
    Proof.AppliedFields(job, env, place, path, top, status, start, Now(io), parts, failed, err, outcome, reread,
                        was, isDir, wanted, follow, answer, surprise, complaint);
    assert Applied(job, env, place, path, top, status, start, Now(io), parts, failed) by {
      reveal Applied;
    }
  }

  // process_file()
  method Process(
    job: Job, place: Place, path: Path, top: bool, seen: set<HostInodeKey>, found: Found, io: BenchIO.IO,
    ghost env: Env)
    returns (parts: seq<Part>, failed: bool)
    requires Current(env, io) && Proof.Reachable(Now(io), place)
    modifies io.fsRegion, io.directoryStateRegion, io.statusObservationsRegion
    ensures Current(env, io) && Proof.Kept(old(Now(io)), Now(io))
    ensures Processed(job, env, place, path, top, seen, found, old(Now(io)), Now(io), parts, failed)
  {
    hide *;
    reveal Current, Processed;
    Proof.KeptSelf(Now(io));
    var status: FileStatus;
    match found {
      case Unavailable(err) =>
        var text := CannotText("cannot access", path, err, io);
        return NotAccessed(job, path, text), true;
      case Dangling(link) =>
        if Links(job.raw) != Link {
          return NotAccessed(job, path, "chmod: cannot operate on dangling symlink " + Quoted(path) + "\n"), true;
        }
        status := link;
      case Present(present) =>
        status := present;
        if present.kind == SymlinkKind && Links(job.raw) == Referent {
          var target := Status(place, true, io, env);
          if target.Err? {
            var text := CannotText("cannot dereference", path, C.ResultErrno(target), io);
            return NotAccessed(job, path, text), true;
          }
          parts, failed := Guarding(job, place, path, top, target.v, io, env);
          return;
        }
        if present.kind == DirectoryKind && present.hostKey in seen && Walk(job.raw) != FollowAll {
          return [Diag(CycleText(path))], true;
        }
    }
    parts, failed := Guarding(job, place, path, top, status, io, env);
  }

  method Guarding(job: Job, place: Place, path: Path, top: bool, status: FileStatus, io: BenchIO.IO, ghost env: Env)
    returns (parts: seq<Part>, failed: bool)
    requires Current(env, io) && Proof.Reachable(Now(io), place)
    modifies io.fsRegion, io.directoryStateRegion, io.statusObservationsRegion
    ensures Current(env, io) && Proof.Kept(old(Now(io)), Now(io))
    ensures Guarded(job, env, place, path, top, status, old(Now(io)), Now(io), parts, failed)
  {
    hide *;
    reveal Current, Guarded;
    if job.root == Protected(status.hostKey) {
      Proof.KeptSelf(Now(io));
      return [Diag(RootText(path)), Diag("chmod: use --no-preserve-root to override this failsafe\n")], true;
    }
    parts, failed := Apply(job, place, path, top, status, io, env);
  }

  // ---------------------------------------------------------------------------
  // The walk
  // ---------------------------------------------------------------------------

  method Visit(
    job: Job, place: Place, path: Path, top: bool, seen: set<HostInodeKey>, io: BenchIO.IO, ghost env: Env,
    ghost universe: set<HostInodeKey>)
    returns (parts: seq<Part>, failed: bool, ghost visit: ChmodSpec.Visit)
    requires Current(env, io) && Proof.Reachable(Now(io), place)
    requires Now(io).context.topology.objects.Keys == universe
    modifies io.fsRegion, io.directoryStateRegion, io.statusObservationsRegion
    ensures Current(env, io) && Proof.Kept(old(Now(io)), Now(io))
    ensures visit.before == old(Now(io)) && visit.after == Now(io) && visit.parts == parts && visit.failed == failed
    ensures Visited(job, env, place, path, top, seen, visit)
    decreases universe - seen, 0
  {
    hide *;
    reveal Current, Visited, Descends;
    ghost var before := Now(io);
    var follow := Walk(job.raw) == FollowAll || (Walk(job.raw) == FollowOperands && top);
    var found := Examine(place, follow, io, env);
    assert Examined(env, before, place, follow, found);
    parts, failed := Process(job, place, path, top, seen, found, io, env);
    ghost var applied := Now(io);
    ghost var own, ownFailed := parts, failed;
    if !Descends(job, found, seen) {
      visit := ChmodSpec.Visit(before, applied, parts, failed, []);
      return;
    }
    var key := found.status.hostKey;
    Proof.KeptReachable(before, applied, place);
    assert applied.context.topology.objects.Keys == universe by {
      reveal Proof.Kept;
    }
    assert key in universe && key !in seen;
    assert universe - (seen + {key}) < universe - seen;
    parts, failed, visit := Enter(job, place, path, seen + {key}, before, parts, failed, io, env, universe);
    assert Proof.Kept(before, Now(io)) by {
      Proof.KeptChain(before, applied, Now(io));
    }
  }

  method Enter(
    job: Job, place: Place, path: Path, seen: set<HostInodeKey>, ghost before: State, own: seq<Part>,
    ownFailed: bool, io: BenchIO.IO, ghost env: Env, ghost universe: set<HostInodeKey>)
    returns (parts: seq<Part>, failed: bool, ghost visit: ChmodSpec.Visit)
    requires Current(env, io) && Proof.Reachable(Now(io), place)
    requires Now(io).context.topology.objects.Keys == universe
    modifies io.fsRegion, io.directoryStateRegion, io.statusObservationsRegion
    ensures Current(env, io) && Proof.Kept(old(Now(io)), Now(io))
    ensures visit.before == before && visit.after == Now(io) && visit.parts == parts && visit.failed == failed
    ensures Entered(job, env, place, path, seen, old(Now(io)), own, ownFailed, visit)
    decreases universe - seen, 2
  {
    hide *;
    reveal Current, Entered;
    ghost var applied := Now(io);
    var handle, err := Open(place, io, env);
    ghost var inside := Now(io);
    if err != 0 {
      var unreadable := UnreadableParts(job, path, err, io);
      parts, failed := own + unreadable, true;
      visit := ChmodSpec.Visit(before, inside, parts, failed, []);
      return;
    }
    var names, readError := ReadNames(handle, io, env);
    ghost var listed := Now(io);
    if readError != 0 && names == [] {
      var unreadable := UnreadableParts(job, path, readError, io);
      Close(handle, io, env);
      parts, failed := own + unreadable, true;
      visit := ChmodSpec.Visit(before, Now(io), parts, failed, []);
      assert Proof.Kept(applied, Now(io)) by {
        reveal Proof.Kept;
      }
      return;
    }
    // With -L the names are reached by their paths, and the directory is closed first, as fts does.
    var byPath := Walk(job.raw) == FollowAll;
    if byPath {
      Close(handle, io, env);
    } else {
      assert Proof.IsOpen(listed, handle) by {
        reveal Proof.IsOpen, Proof.Readable, C.DirectoryCapabilityReadCurrentFields;
      }
    }
    ghost var entered := Now(io);
    assert entered.context.topology.objects.Keys == universe by {
      reveal Proof.Kept;
    }
    var childParts, childFailed, children := VisitNames(job, handle, path, names, seen, io, env, universe);
    ghost var walked := Now(io);
    if !byPath {
      Close(handle, io, env);
    }
    assert Proof.Kept(applied, Now(io)) by {
      reveal Proof.Kept;
    }
    var unfinished: seq<Part> := [];
    if readError != 0 {
      unfinished := UnfinishedParts(job, path, readError, io);
    }
    parts := own + childParts + unfinished;
    failed := ownFailed || childFailed || readError != 0;
    visit := ChmodSpec.Visit(before, Now(io), parts, failed, children);
    assert Members(job, env, handle, path, names, seen, entered, walked, visit) by {
      reveal Members;
    }
  }

  method VisitNames(
    job: Job, handle: int, path: Path, names: seq<string>, seen: set<HostInodeKey>, io: BenchIO.IO,
    ghost env: Env, ghost universe: set<HostInodeKey>)
    returns (parts: seq<Part>, failed: bool, ghost children: seq<ChmodSpec.Visit>)
    requires Current(env, io) && (Walk(job.raw) != FollowAll ==> Proof.IsOpen(Now(io), handle))
    requires Now(io).context.topology.objects.Keys == universe
    modifies io.fsRegion, io.directoryStateRegion, io.statusObservationsRegion
    ensures Current(env, io) && Proof.Kept(old(Now(io)), Now(io))
    ensures |children| == |names| && Linked(old(Now(io)), Now(io), children)
    ensures forall i | 0 <= i < |children| ::
              Visited(job, env, NamePlace(job.raw, handle, path, names[i]), ChildPath(path, names[i]), false, seen,
                      children[i])
    ensures parts == Printouts(children) && failed == AnyFailed(children)
    decreases universe - seen, 1
  {
    hide *;
    reveal Current, Linked;
    ghost var start := Now(io);
    Proof.KeptSelf(start);
    children, parts, failed := [], [], false;
    assert parts == Printouts(children) && failed == AnyFailed(children) by {
      reveal Printouts, Sequences.Concat, AnyFailed;
    }
    for i := 0 to |names|
      invariant Current(env, io) && Proof.Kept(start, Now(io))
      invariant |children| == i && Linked(start, Now(io), children)
      invariant forall j | 0 <= j < i ::
          Visited(job, env, NamePlace(job.raw, handle, path, names[j]), ChildPath(path, names[j]), false, seen,
                  children[j])
      invariant parts == Printouts(children) && failed == AnyFailed(children)
    {
      ghost var here := Now(io);
      var place := NamePlace(job.raw, handle, path, names[i]);
      assert Proof.Reachable(here, place) by {
        reveal NamePlace, Proof.Reachable;
        if Walk(job.raw) != FollowAll {
          Proof.KeptReachable(start, here, place);
        }
      }
      assert here.context.topology.objects.Keys == universe by {
        reveal Proof.Kept;
      }
      var childParts, childFailed, child :=
        Visit(job, place, ChildPath(path, names[i]), false, seen, io, env, universe);
      Proof.KeptChain(start, here, Now(io));
      Append(children, child);
      children := children + [child];
      parts := parts + childParts;
      failed := failed || childFailed;
    }
  }

  lemma Append(visits: seq<ChmodSpec.Visit>, visit: ChmodSpec.Visit)
    ensures Printouts(visits + [visit]) == Printouts(visits) + visit.parts
    ensures AnyFailed(visits + [visit]) == (AnyFailed(visits) || visit.failed)
  {
    var all := visits + [visit];
    var pieces := seq(|all|, i requires 0 <= i < |all| => all[i].parts);
    assert pieces[..|pieces| - 1] == seq(|visits|, i requires 0 <= i < |visits| => visits[i].parts);
    assert pieces[|pieces| - 1] == visit.parts;
    assert all[|visits|] == visit;
    assert forall i | 0 <= i < |visits| :: all[i] == visits[i];
  }

  // ---------------------------------------------------------------------------
  // The run
  // ---------------------------------------------------------------------------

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

  method WalkOperands(job: Job, io: BenchIO.IO, ghost env: Env) returns (report: Report)
    requires Current(env, io)
    modifies io.fsRegion, io.directoryStateRegion, io.statusObservationsRegion
    ensures Current(env, io)
    ensures Walked(job, env, old(Now(io)), Now(io), report)
  {
    hide *;
    reveal Current, Walked, Linked, Proof.Reachable;
    ghost var start := Now(io);
    ghost var universe := start.context.topology.objects.Keys;
    ghost var visits: seq<ChmodSpec.Visit> := [];
    var files := Files(job.raw);
    var parts: seq<Part> := [];
    var failed := false;
    assert parts == Printouts(visits) && failed == AnyFailed(visits) by {
      reveal Printouts, Sequences.Concat, AnyFailed;
    }
    Proof.KeptSelf(start);
    for i := 0 to |files|
      invariant Current(env, io) && Proof.Kept(start, Now(io))
      invariant |visits| == i && Linked(start, Now(io), visits)
      invariant forall j | 0 <= j < i ::
          exists path: Path ::
            OperandPath(files[j], path) && Visited(job, env, AtCwd(path), path, true, {}, visits[j])
      invariant parts == Printouts(visits) && failed == AnyFailed(visits)
    {
      ghost var here := Now(io);
      var path := TrimOperand(files[i]);
      assert here.context.topology.objects.Keys == universe by {
        reveal Proof.Kept;
      }
      var operandParts, operandFailed, visit := Visit(job, AtCwd(path), path, true, {}, io, env, universe);
      Proof.KeptChain(start, here, Now(io));
      Append(visits, visit);
      visits := visits + [visit];
      parts := parts + operandParts;
      failed := failed || operandFailed;
    }
    report := Report(parts, if failed then 1 else 0);
  }

  method Choose(raw: ChmodCmdRaw, io: BenchIO.IO, ghost env: Env) returns (choice: Choice)
    requires Current(env, io)
    requires raw.reference.Some? || raw.modeOptions != [] || raw.operands != []
    modifies io.directoryStateRegion, io.statusObservationsRegion
    ensures Current(env, io) && Now(io) == old(Now(io))
    ensures Chosen(env, raw, Now(io), choice)
  {
    hide *;
    reveal Current, Chosen, Proof.Reachable;
    match raw.reference {
      case Some(file) =>
        var status := Status(AtCwd(file), true, io, env);
        if status.Err? {
          var text := CannotText("failed to get attributes of", file, C.ResultErrno(status), io);
          return Refused(text);
        }
        return Chose(Mode.Copied(status.v.mode));
      case None =>
        var text := ModeString(raw);
        var parsed := P.ParseMode(text);
        if parsed.None? {
          MP.ParseNoneIsInvalid(text);
          return Refused(InvalidModeText(text));
        }
        MP.ParseSomeDenotes(text);
        return Chose(Mode.Stated(parsed.value));
    }
  }

  method Run(raw: ChmodCmdRaw, change: Mode.Change, umask: bv32, io: BenchIO.IO, ghost env: Env)
    returns (report: Report)
    requires Current(env, io)
    modifies io.fsRegion, io.directoryStateRegion, io.statusObservationsRegion
    ensures Guard(env, raw, change, umask, old(Now(io)), Now(io), report)
  {
    hide *;
    reveal Current, Guard, Proof.Reachable;
    ghost var start := Now(io);
    var root := Unprotected;
    if raw.recursive && raw.preserveRoot {
      var status := Status(AtCwd("/"), false, io, env);
      if status.Err? {
        var text := CannotText("failed to get attributes of", "/", C.ResultErrno(status), io);
        return Rejected(text, 1);
      }
      root := Protected(status.v.hostKey);
    }
    report := WalkOperands(Job(raw, change, umask, root), io, env);
  }

  method Prepare(raw: ChmodCmdRaw, io: BenchIO.IO) returns (report: Report)
    modifies io.fsRegion, io.directoryStateRegion, io.statusObservationsRegion
    ensures PreparedSpec(raw, io, report)
  {
    hide *;
    reveal PreparedSpec, Ran, Current, Now;
    ghost var env := Env(io.now(), io.trustedNativeFailures(), io.statusObservations(), io.directoryObservations());
    ghost var start := Now(io);
    ghost var mask := io.umask();
    assert Ran(env, raw, mask, start, start, Printed(HelpText(), 0)) <== raw.mode == ModeHelp;
    match raw.mode {
      case ModeHelp => return Printed(HelpText(), 0);
      case ModeVersion => return Printed(VersionText(), 0);
      case ModeRun =>
    }
    if raw.recursive && Walk(raw) == FollowNone && raw.dereference == Referent {
      return Rejected("chmod: -R --dereference requires either -H or -L\n", 1);
    }
    if raw.reference.Some? && raw.modeOptions != [] {
      return Rejected("chmod: cannot combine mode and --reference options\n" + CliText.TryHelpText("chmod"), 1);
    }
    if Files(raw) == [] {
      return Rejected(MissingOperandText(raw), 1);
    }
    assert raw.reference.Some? || raw.modeOptions != [] || raw.operands != [] by {
      reveal Files;
    }
    var choice := Choose(raw, io, env);
    if choice.Refused? {
      return Rejected(choice.diagnostic, 1);
    }
    var umask := io.GetUmask();
    assert umask == mask by {
      reveal C.GetUmaskSpec;
    }
    report := Run(raw, choice.change, umask, io, env);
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

  method RunCore(raw: ChmodCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.fsRegion, io.directoryStateRegion, io.statusObservationsRegion, io.stdoutRegion, io.stderrRegion
    ensures PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  {
    var prepared := Prepare(raw, io);
    exit := Print(prepared, io);
    report := prepared;
  }
}
