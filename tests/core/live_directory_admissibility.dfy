include "../../bench/core/IO.dfy"

// Positive witnesses: the read contract admits what Linux does with a removed or
// changed directory, and stays exact while no entry changes.
module LiveDirectoryAdmissibility {
  import opened BenchWorld
  import C = IOContract

  ghost predicate Reading(request: DirectoryRequest)
  {
    C.DirectoryRequestFields(request) && C.WorkingDirectoryAgreesFields(request) &&
    request.operation == DirectoryReadNext && request.handle in request.capabilities &&
    request.capabilities[request.handle].position in request.topology.nodes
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

  function Answer(read: DirectoryRead): DirectoryResponse
  {
    DirectoryResponse(0, "", DEFAULT_FILE_STATUS, 0, 0, read, {})
  }

  lemma RemovedDirectoryMayEndAtOnce(request: DirectoryRequest)
    requires Reading(request)
    requires Node(request).pathname == [] && Node(request).entries == map[]
    ensures C.DirectoryResponseFields(request, Answer(DirectoryEnd))
  {
    reveal C.DirectoryResponseFields(), C.DirectoryReadNextFields();
  }

  lemma ChangedDirectoryMayReportAnyName(request: DirectoryRequest, name: string,
                                         kind: DirectoryEntryKind, inode: nat)
    requires Reading(request) && request.namespaceVersion != Capability(request).openedVersion
    requires InodeChildNameValid(name)
    ensures C.DirectoryResponseFields(request, Answer(DirectoryItem(name, kind, inode)))
  {
    reveal C.DirectoryResponseFields(), C.DirectoryReadNextFields(), InodeChildNameValid();
  }

  lemma ChangedDirectoryMayEndEarly(request: DirectoryRequest)
    requires Reading(request) && request.namespaceVersion != Capability(request).openedVersion
    requires Capability(request).remaining !! {".", ".."}
    ensures C.DirectoryResponseFields(request, Answer(DirectoryEnd))
  {
    reveal C.DirectoryResponseFields(), C.DirectoryReadNextFields();
  }

  lemma UnchangedNamedDirectoryReadsExactly(request: DirectoryRequest, response: DirectoryResponse)
    requires Reading(request) && request.namespaceVersion == Capability(request).openedVersion
    requires Node(request).pathname != []
    requires C.DirectoryResponseFields(request, response) && response.err == 0
    ensures response.read.DirectoryEnd? <==> Capability(request).remaining == {}
    ensures response.read.DirectoryItem? ==> response.read.name in Capability(request).remaining
  {
    reveal C.DirectoryResponseFields(), C.DirectoryReadNextFields();
  }

  // `chmod -R` changes modes while it reads, so its streams stay exact.
  lemma ModeChangeKeepsStreams(fs: FileSystem, before: CwdContext, now: int, afterFs: FileSystem,
                               after: CwdContext, resolved: IOResult<CwdTarget>,
                               mode: bv32, ok: bool, err: int)
    requires C.SetFileModeFromCwdTargetContractFields(fs, before, now, afterFs, after, resolved, mode, ok, err)
    ensures after.namespaceVersion == before.namespaceVersion
  {
    reveal C.SetFileModeFromCwdTargetContractFields(), C.CwdContextReadStepFields();
  }
}
