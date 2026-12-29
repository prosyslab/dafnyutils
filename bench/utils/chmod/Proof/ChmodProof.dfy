include "../Spec/ChmodSpec.dfy"

// How the calls of the walk change the state: directories keep their identities, open directories stay
// open, and reading one only changes its own capability.
module ChmodProof {
  import W = BenchWorld
  import BenchIO
  import C = IOContract
  import Errno = Errnos
  import Emission
  import Mode = ChmodModeSpec
  import Schema = ChmodSchema
  import Spec = ChmodSpec

  ghost predicate IsOpen(s: Spec.State, handle: int)
  {
    handle in s.context.capabilities &&
    C.DirectoryCapabilityAnchorCurrentFields(s.context.topology, s.context.capabilities[handle])
  }

  ghost predicate Reachable(s: Spec.State, place: Spec.Place)
  {
    place.Member? ==> IsOpen(s, place.directory)
  }

  ghost predicate Readable(s: Spec.State, handle: int)
  {
    handle in s.context.capabilities && !s.context.capabilities[handle].includeDots &&
    // No name has been added or removed since the directory was opened.
    s.context.capabilities[handle].openedVersion == |s.context.namespaceHistory| &&
    C.DirectoryCapabilityReadCurrentFields(s.context.topology, s.context.capabilities[handle])
  }

  // The directories stay where they are, and the open ones stay open.
  ghost predicate Kept(before: Spec.State, after: Spec.State)
  {
    after.context.topology.objects.Keys == before.context.topology.objects.Keys &&
    (forall p | p in before.context.topology.nodes ::
       p in after.context.topology.nodes &&
       after.context.topology.nodes[p].status.hostKey == before.context.topology.nodes[p].status.hostKey) &&
    (forall h | h in before.context.capabilities ::
       h in after.context.capabilities && after.context.capabilities[h] == before.context.capabilities[h])
  }

  lemma KeptSelf(s: Spec.State)
    ensures Kept(s, s)
  {}

  lemma KeptChain(first: Spec.State, second: Spec.State, third: Spec.State)
    requires Kept(first, second) && Kept(second, third)
    ensures Kept(first, third)
  {}

  lemma KeptReachable(before: Spec.State, after: Spec.State, place: Spec.Place)
    requires Kept(before, after) && Reachable(before, place)
    ensures Reachable(after, place)
  {
    if place.Member? {
      reveal C.DirectoryCapabilityAnchorCurrentFields;
    }
  }

  lemma {:isolate_assertions} ModeKept(
    fs: W.FileSystem, start: W.CwdContext, now: int, afterFs: W.FileSystem, after: W.CwdContext,
    resolved: W.IOResult<W.CwdTarget>, mode: bv32, err: int)
    requires C.SetFileModeFromCwdTargetContractFields(fs, start, now, afterFs, after, resolved, mode, err == 0, err)
    ensures Kept(Spec.State(fs, start), Spec.State(afterFs, after))
  {
    hide *;
    reveal C.SetFileModeFromCwdTargetContractFields, C.CwdResolvedModeCanSucceedFields, Kept;
    if err != 0 {
      reveal C.CwdContextReadStepFields;
    } else {
      var key := C.CwdTargetRecordFields(fs, start, resolved.v).hostKey;
      var applied: bv32 :| after == start.(topology := C.ModeChangedTopologyFields(start.topology, key, applied, now),
                                    ordinal := start.ordinal + 1);
      ModeTopology(start.topology, key, applied, now);
    }
  }

  lemma {:isolate_assertions} ModeTopology(topology: W.LiveDirectoryTopology, key: W.HostInodeKey, mode: bv32, now: int)
    ensures var after := C.ModeChangedTopologyFields(topology, key, mode, now);
            after.objects.Keys == topology.objects.Keys && after.nodes.Keys == topology.nodes.Keys &&
            forall p | p in topology.nodes :: after.nodes[p].status.hostKey == topology.nodes[p].status.hostKey
  {
    hide *;
    reveal C.ModeChangedTopologyFields, C.ModeChangedDirectoryFields, C.ModeChangedStatusFields,
           C.ModeChangedRecordsFields;
  }

  lemma {:isolate_assertions} OpenKept(
    fs: W.FileSystem, start: W.CwdContext, after: W.CwdContext,
    resolved: W.IOResult<W.CwdTarget>, handle: int, err: int)
    requires C.OpenDirFromCwdTargetContractFields(fs, start, after, resolved, false, err == 0, handle, err)
    ensures Kept(Spec.State(fs, start), Spec.State(fs, after))
    ensures err == 0 ==>
              handle !in start.capabilities && handle in after.capabilities &&
              after.capabilities == start.capabilities[handle := after.capabilities[handle]] &&
              Readable(Spec.State(fs, after), handle) && IsOpen(Spec.State(fs, after), handle)
    ensures err != 0 ==> after == start.(ordinal := start.ordinal + 1)
  {
    hide *;
    reveal C.OpenDirFromCwdTargetContractFields, Kept, Readable, IsOpen;
    if err != 0 {
      reveal C.CwdContextReadStepFields;
    } else {
      reveal C.Extends, C.DirectoryCapabilityReadCurrentFields, C.DirectoryCapabilityAnchorCurrentFields;
    }
  }

  lemma {:isolate_assertions} ReadStep(
    fs: W.FileSystem, before: W.CwdContext, observations: W.DirectoryObservations, handle: int, cursor: nat,
    response: W.DirectoryResponse, after: W.CwdContext)
    requires C.CwdContextFields(fs, before)
    requires Readable(Spec.State(fs, before), handle)
    requires C.ContextOperationSpec(fs, before, observations, W.DirectoryReadNext, handle, 0, "",
                                    cursor, cursor, response, after)
    ensures after.topology == before.topology && after.capabilities.Keys == before.capabilities.Keys
    ensures forall other | other in before.capabilities && other != handle ::
              after.capabilities[other] == before.capabilities[other]
    ensures Readable(Spec.State(fs, after), handle)
    ensures after.namespaceHistory == before.namespaceHistory
    ensures response.err == 0 && response.read.DirectoryItem? ==>
              |after.capabilities[handle].remaining| < |before.capabilities[handle].remaining|
  {
    hide *;
    reveal C.ContextOperationSpec, C.DirectoryRequestForContextFields, C.DirectoryOperationSpec,
           C.DirectoryNextCapabilitiesFields, C.DirectoryResponseFields, C.CwdContextFields,
           C.LiveDirectoryTopologyFields, C.DirectoryCapabilityReadCurrentFields,
           C.DirectoryCapabilityAnchorCurrentFields, C.DirectoryReadNextFields, Readable;
  }

  lemma CloseStep(
    fs: W.FileSystem, before: W.CwdContext, observations: W.DirectoryObservations, handle: int, cursor: nat,
    response: W.DirectoryResponse, after: W.CwdContext)
    requires C.ContextOperationSpec(fs, before, observations, W.DirectoryClose, handle, 0, "",
                                    cursor, cursor, response, after)
    ensures after.topology == before.topology && after.capabilities == before.capabilities - {handle}
  {
    hide *;
    reveal C.ContextOperationSpec, C.DirectoryRequestForContextFields, C.DirectoryOperationSpec,
           C.DirectoryNextCapabilitiesFields;
  }

  // A status that was read names a file of the file system, open or not.
  lemma {:isolate_assertions} StatusKey(
    env: Spec.Env, s: Spec.State, place: Spec.Place, follow: bool, status: W.IOResult<W.FileStatus>)
    requires Spec.Statted(env, s, place, follow, status) && status.Ok?
    ensures status.v.hostKey in s.context.topology.objects
  {
    hide *;
    reveal Spec.Statted, C.ResultValue;
    var ordinal: nat, cursor: nat :| Spec.StattedAt(env, s, place, follow, status, ordinal, cursor);
    reveal Spec.StattedAt;
    var context := s.context.(ordinal := ordinal);
    var resolved: W.IOResult<W.CwdTarget>;
    match place {
      case Operand(path) =>
        assert C.GetFileStatusAtCwdStructureContractFields(s.fs, context, path, follow, true, status.v, C.ResultErrno(status)) by {
          reveal C.GetFileStatusAtCwdSpec;
        }
        resolved := C.ResolvePathAtCwdForMetadataFields(s.fs, context, path, follow);
        assert resolved.Ok? && C.CwdContextFields(s.fs, context) &&
               C.DirectoryStatusSameStructure(W.FileStatusForRecord(C.CwdTargetRecordFields(s.fs, context, resolved.v)), status.v) by {
          reveal C.GetFileStatusAtCwdStructureContractFields, C.GetFileStatusFromCwdContextResultFields,
                 C.ResolvePathAtCwdForMetadataFields;
        }
      case Member(directory, name) =>
        assert C.GetFileStatusAtDirContextStructureContractFields(s.fs, context, directory, name, follow, true, status.v, C.ResultErrno(status)) by {
          reveal C.GetFileStatusAtDirSpec;
        }
        resolved := C.ResolvePathAtDirContextForMetadataFields(s.fs, context, directory, name, follow);
        assert resolved.Ok? && C.CwdContextFields(s.fs, context) &&
               C.DirectoryStatusSameStructure(W.FileStatusForRecord(C.CwdTargetRecordFields(s.fs, context, resolved.v)), status.v) by {
          reveal C.GetFileStatusAtDirContextStructureContractFields, C.GetFileStatusAtDirContextResultFields,
                 C.ResolvePathAtDirContextForMetadataFields;
        }
    }
    RecordKey(s.fs, context, resolved.v);
    reveal C.DirectoryStatusSameStructure, C.SampledStatusFields, C.StatusSampleFields, W.FileStatusForRecord;
  }

  lemma {:isolate_assertions} RecordKey(fs: W.FileSystem, context: W.CwdContext, target: W.CwdTarget)
    requires C.CwdContextFields(fs, context) && C.CwdTargetFields(fs, context, target)
    ensures C.CwdTargetRecordFields(fs, context, target).hostKey in context.topology.objects
  {
    hide *;
    reveal C.CwdContextFields, C.CwdTargetFields, C.CwdTargetRecordFields, C.LiveDirectoryTopologyFields,
           C.LiveObjectRecordsFields;
    if target.CwdNamedTarget? {
      reveal W.FsContainsPath, W.InodeFsContainsPath, W.FsIdAt, W.InodeFsLookupId;
    }
  }

  // Spec.AppliedAs from its parts, proved away from the context of the calls.
  lemma AppliedFields(
    job: Spec.Job, env: Spec.Env, place: Spec.Place, path: W.Path, top: bool, status: W.FileStatus,
    before: Spec.State, after: Spec.State, parts: seq<Emission.Part>, failed: bool, err: int,
    outcome: Spec.Outcome, reread: seq<Emission.Part>, was: bv32, isDir: bool, wanted: bv32, follow: bool,
    answer: Spec.Outcome, surprise: seq<Emission.Part>, complaint: seq<Emission.Part>)
    requires was == status.mode & Mode.MODE_BITS
    requires isDir == (status.kind == W.DirectoryKind)
    requires wanted == Mode.Adjusted(job.change, was, isDir, job.umask)
    requires follow == (Spec.Links(job.raw) == Schema.Referent || (Spec.Links(job.raw) == Schema.Unstated && top))
    requires answer == (if err == 0 then Spec.Changed
                        else if err == Errno.EOPNOTSUPP then Spec.NotApplied else Spec.Failed)
    requires surprise == Spec.Surprise(job, path, was, wanted, isDir, outcome)
    requires complaint ==
             (if answer == Spec.Failed
              then Spec.Complaint(job.raw.silent, Spec.Cannot("changing permissions of", path, err)) else [])
    requires Spec.ModeSet(env, before, place, follow, wanted, after, err)
    requires Spec.Compared(job, env, place, path, was, wanted, after, answer, outcome, reread)
    requires parts == complaint + reread + Spec.Description(job.raw.verbosity, path, outcome, was, wanted) + surprise
    requires failed == (outcome == Spec.Failed || surprise != [])
    ensures Spec.AppliedAs(job, env, place, path, top, status, before, after, parts, failed, err, outcome, reread)
  {
    hide *;
    reveal Spec.AppliedAs;
  }

  twostate lemma ReportImpliesSpec(raw: Schema.ChmodCmdRaw, io: BenchIO.IO, new report: Emission.Report, exit: int)
    requires Spec.PreparedSpec(raw, io, report) && Emission.Emitted(io, report, Spec.OnWriteError, exit)
    ensures Spec.Spec(raw, io, exit)
  {}
}
