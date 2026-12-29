include "../../bench/core/IO.dfy"

// Positive witnesses: the read contract admits what Linux does with a removed or
// changed directory, and stays exact for the entries that did not change.
module LiveDirectoryAdmissibility {
  import opened BenchWorld
  import C = IOContract

  ghost predicate Reading(request: DirectoryRequest)
  {
    C.DirectoryRequestFields(request) && C.WorkingDirectoryAgreesFields(request) &&
    request.operation == DirectoryReadNext && request.handle in request.capabilities &&
    request.capabilities[request.handle].position in request.topology.nodes &&
    request.capabilities[request.handle].position in request.capabilities[request.handle].anchorTopology.nodes
  }

  ghost function Capability(request: DirectoryRequest): DirectoryCapabilityState
    requires Reading(request)
  {
    request.capabilities[request.handle]
  }

  ghost function Node(request: DirectoryRequest): LiveDirectoryNode
    requires Reading(request)
  {
    request.topology.nodes[Capability(request).position]
  }

  ghost function Opened(request: DirectoryRequest): LiveDirectoryNode
    requires Reading(request)
  {
    Capability(request).anchorTopology.nodes[Capability(request).position]
  }

  // Some call since the open may have added, removed or renamed an entry.
  ghost predicate Changed(request: DirectoryRequest)
    requires Reading(request)
  {
    |request.namespaceHistory| != Capability(request).openedVersion
  }

  ghost predicate Kept(request: DirectoryRequest, name: string)
    requires Reading(request)
  {
    C.DirectoryEntryKeptFields(request.namespaceHistory, Capability(request), name)
  }

  function Answer(read: DirectoryRead): DirectoryResponse
  {
    DirectoryResponse(0, "", DEFAULT_FILE_STATUS, 0, 0, read, {})
  }

  lemma RemovedDirectoryMayEndAtOnce(request: DirectoryRequest)
    requires Reading(request)
    requires Node(request).pathname == [] && Node(request).entries == map[]
    ensures C.DirectoryResponseFields(request, Answer(DirectoryEnd))
  {
    reveal C.DirectoryReadNextFields(), InodeChildNameValid();
  }

  // For example an entry that was created, or removed and created again.
  lemma ChangedDirectoryMayReportAName(request: DirectoryRequest, name: string,
                                       kind: DirectoryEntryKind, inode: nat, version: nat, child: HostInodeKey)
    requires Reading(request) && Changed(request) && !Kept(request, name)
    requires InodeChildNameValid(name)
    requires Capability(request).openedVersion <= version < |request.namespaceHistory|
    requires C.FsHasEntryFields(request.namespaceHistory[version], Opened(request).status.hostKey, name, child)
    ensures C.DirectoryResponseFields(request, Answer(DirectoryItem(name, kind, inode)))
  {
    reveal C.DirectoryReadNextFields(), InodeChildNameValid();
  }

  lemma ChangedNamesMayBeSkipped(request: DirectoryRequest)
    requires Reading(request) && Changed(request)
    requires Capability(request).remaining !! {".", ".."}
    requires forall name | name in Capability(request).remaining :: !Kept(request, name)
    ensures C.DirectoryResponseFields(request, Answer(DirectoryEnd))
  {
    reveal C.DirectoryReadNextFields();
  }

  lemma KeptEntryIsNotSkipped(request: DirectoryRequest, response: DirectoryResponse, name: string)
    requires Reading(request) && C.DirectoryResponseFields(request, response) && response.err == 0
    requires name in Capability(request).remaining && name in Opened(request).entries && Kept(request, name)
    ensures !response.read.DirectoryEnd?
  {
    hide *;
    reveal Reading(), Capability(), Node(), Opened(), Kept();
    assert InodeChildNameValid(name) by {
      reveal C.DirectoryRequestFields(), C.LiveDirectoryCapabilitiesFields(), C.LiveDirectoryTopologyFields();
    }
    assert name in Node(request).entries by {
      reveal C.DirectoryRequestFields(), C.DirectoryOperationCapabilitiesCurrentFields();
      reveal C.DirectoryCapabilityReadCurrentFields(), C.DirectoryCapabilityNamesFields(), InodeChildNameValid();
    }
    reveal C.DirectoryResponseFields(), C.DirectoryReadNextFields();
  }

  // A kept entry that is returned was still to come, so it does not come twice.
  lemma KeptEntryIsReportedAsItWas(request: DirectoryRequest, response: DirectoryResponse, name: string)
    requires Reading(request) && Changed(request) && Kept(request, name)
    requires C.DirectoryResponseFields(request, response) && response.err == 0
    requires response.read.DirectoryItem? && response.read.name == name && name != "." && name != ".."
    ensures name in Capability(request).remaining && name in Opened(request).entries
    ensures response.read.kind == Opened(request).entries[name].kind
    ensures response.read.inode == Opened(request).entries[name].rawInode
  {
    reveal C.DirectoryReadNextFields();
  }

  lemma UnseenNameIsNotReported(request: DirectoryRequest, response: DirectoryResponse, name: string)
    requires Reading(request) && Changed(request) && name != "." && name != ".."
    requires !C.DirectoryNameSeenFields(request.namespaceHistory, Capability(request), name)
    requires C.DirectoryResponseFields(request, response) && response.err == 0 && response.read.DirectoryItem?
    ensures response.read.name != name
  {
    reveal C.DirectoryReadNextFields();
  }

  // A later state that still has the entry, for the same object, keeps it.
  lemma EntryStaysKept(history: seq<InodeFileSystemData>, capability: DirectoryCapabilityState, name: string, later: FileSystem)
    requires C.DirectoryEntryKeptFields(history, capability, name)
    requires var atOpen := capability.anchorTopology.nodes[capability.position];
             C.FsHasEntryFields(later, atOpen.status.hostKey, name, atOpen.entries[name].status.hostKey)
    ensures C.DirectoryEntryKeptFields(history + [later], capability, name)
  {
  }

  lemma UnchangedNamedDirectoryReadsExactly(request: DirectoryRequest, response: DirectoryResponse)
    requires Reading(request) && !Changed(request)
    requires Node(request).pathname != []
    requires C.DirectoryResponseFields(request, response) && response.err == 0
    ensures response.read.DirectoryEnd? <==> Capability(request).remaining == {}
    ensures response.read.DirectoryItem? ==> response.read.name in Capability(request).remaining
  {
    reveal C.DirectoryReadNextFields();
  }

  // The raw inode number of ".." on an overlay image layer is not that of the model.
  lemma ParentInodeIsOpen(request: DirectoryRequest, inode: nat)
    requires Reading(request) && !Changed(request)
    requires ".." in Capability(request).remaining && Capability(request).includeDots
    ensures C.DirectoryResponseFields(request, Answer(DirectoryItem("..", DirectoryDirentKind, inode)))
  {
    reveal C.DirectoryReadNextFields();
  }

  // `chmod -R` changes modes while it reads, so its streams stay exact.
  lemma ModeChangeKeepsStreams(fs: FileSystem, before: CwdContext, now: int, afterFs: FileSystem,
                               after: CwdContext, resolved: IOResult<CwdTarget>,
                               mode: bv32, ok: bool, err: int)
    requires C.SetFileModeFromCwdTargetContractFields(fs, before, now, afterFs, after, resolved, mode, ok, err)
    ensures after.namespaceHistory == before.namespaceHistory
  {
    reveal C.SetFileModeFromCwdTargetContractFields(), C.CwdContextReadStepFields();
  }
}
