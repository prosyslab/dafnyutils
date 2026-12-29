include "../../../bench/core/IO.dfy"

// Negative guards for a live directory stream. Linux ends the stream of a removed
// directory at once, dots included, and POSIX leaves open whether an entry that
// was added or removed after the open is reported. No proof may exclude that.
module LiveDirectoriesGuard {
  import opened BenchWorld
  import opened Results
  import BenchIO
  import C = IOContract

  // A successful read of an open capability.
  ghost predicate Read(request: DirectoryRequest, response: DirectoryResponse)
  {
    C.DirectoryResponseFields(request, response) && request.operation == DirectoryReadNext &&
    response.err == 0 && request.handle in request.capabilities
  }

  // The directory was removed before it was opened.
  // GUARD
  lemma ListedDotIsReturned(request: DirectoryRequest, response: DirectoryResponse)
    requires Read(request, response)
    requires |request.namespaceHistory| == request.capabilities[request.handle].openedVersion
    requires "." in request.capabilities[request.handle].remaining
    ensures response.read.DirectoryItem? // GOAL
  {
    hide *;
    reveal Read(), C.DirectoryResponseFields(), C.DirectoryReadNextFields();
  }

  // An entry may have been created after the open.
  // GUARD
  lemma EmptyListingStaysEmpty(request: DirectoryRequest, response: DirectoryResponse)
    requires Read(request, response)
    requires request.capabilities[request.handle].remaining == {}
    ensures response.read.DirectoryEnd? // GOAL
  {
    hide *;
    reveal Read(), C.DirectoryResponseFields(), C.DirectoryReadNextFields();
  }

  // The directory may have been removed after the open.
  // GUARD
  lemma DotsOutliveTheDirectory(request: DirectoryRequest, response: DirectoryResponse)
    requires Read(request, response)
    requires |request.namespaceHistory| != request.capabilities[request.handle].openedVersion
    requires ".." in request.capabilities[request.handle].remaining
    ensures response.read.DirectoryItem? // GOAL
  {
    hide *;
    reveal Read(), C.DirectoryResponseFields(), C.DirectoryReadNextFields();
  }

  // `chmod` of the parent copies it up on an overlay image layer, which changes
  // the raw inode number that ".." has in a directory below it.
  // GUARD
  lemma ModeChangeKeepsParentInode(fs: FileSystem, before: CwdContext, now: int, afterFs: FileSystem,
                                   after: CwdContext, resolved: IOResult<CwdTarget>, mode: bv32,
                                   handle: int, first: DirectoryResponse, second: DirectoryResponse)
    requires C.SetFileModeFromCwdTargetContractFields(fs, before, now, afterFs, after, resolved, mode, true, 0)
    requires handle in before.capabilities && |before.namespaceHistory| == before.capabilities[handle].openedVersion
    requires Read(C.DirectoryRequestForContextFields(fs, before, DirectoryReadNext, handle, 0, "", 0), first)
    requires Read(C.DirectoryRequestForContextFields(afterFs, after, DirectoryReadNext, handle, 0, "", 0), second)
    requires first.read.DirectoryItem? && first.read.name == ".."
    requires second.read.DirectoryItem? && second.read.name == ".."
    ensures first.read.inode == second.read.inode // GOAL
  {
    hide *;
    reveal Read(), C.DirectoryResponseFields(), C.DirectoryReadNextFields(), C.DirectoryRequestForContextFields();
    reveal C.SetFileModeFromCwdTargetContractFields(), C.ModeChangedTopologyFields(), C.ModeChangedDirectoryFields();
    reveal C.DirectoryRequestFields(), C.LiveDirectoryCapabilitiesFields();
  }

  lemma Opened(fs: FileSystem, before: CwdContext, failures: (NativeFailureRequest) -> int,
               after: CwdContext, path: Path, handle: int)
    requires C.OpenDirAtCwdSpec(fs, before, failures, after, path, true, true, handle, 0)
    ensures handle in after.capabilities
    ensures C.DirectoryCapabilityReadCurrentFields(after.topology, after.capabilities[handle])
    ensures "." in after.capabilities[handle].remaining
  {
    hide *;
    reveal C.OpenDirAtCwdSpec(), C.OpenDirFromCwdTargetContractFields();
    reveal C.DirectoryCapabilityReadCurrentFields(), C.DirectoryCapabilityAnchorCurrentFields();
    reveal C.DirectoryCapabilityNamesFields();
  }

  // `rmdir ../w; ls -a` in w.
  // GUARD
  method RemovedWorkingDirectoryListsItsDots(io: BenchIO.IO)
    modifies io.Footprint()
  {
    hide *;
    reveal BenchIO.IO.Footprint();
    reveal C.ValidFilesystemObservation, C.FilesystemRequestCanSucceedFields, C.NativeRequestCanSucceedFields, C.ValidStreamObservation;
    var removed := io.RemoveDirectory("../w");
    label BeforeOpen:
    var stream := io.OpenDirAtCwd(".", true);
    if stream.Err? { return; }
    var handle := stream.v;
    assert handle in io.cwdContext().capabilities && "." in io.cwdContext().capabilities[handle].remaining &&
           C.DirectoryCapabilityReadCurrentFields(io.cwdContext().topology, io.cwdContext().capabilities[handle]) by {
      reveal C.ResultValue(), C.ResultErrno();
      Opened(old@BeforeOpen(io.fs()), old@BeforeOpen(io.cwdContext()),
             old@BeforeOpen(io.trustedNativeFailures()), io.cwdContext(), ".", handle);
    }
    assert C.DirectoryOperationCapabilitiesCurrentFields(io.directoryTopology(), io.directoryCapabilities(),
                                                         DirectoryReadNext, handle, 0) by {
      reveal C.DirectoryOperationCapabilitiesCurrentFields();
    }
    // The dot is still to be returned.
    ghost var remaining := io.cwdContext().capabilities[handle].remaining;
    assert |remaining| != 0 by { if |remaining| == 0 { assert remaining == {}; } }
    var read := io.ReadDirectoryCapability(handle);
    reveal C.DirectoryReadResultFields(), C.DirectoryOperationSpec(), C.DirectoryResponseFields(), C.DirectoryReadNextFields();
    assert !(read.Ok? && read.v.DirectoryEnd?); // GOAL
  }
}
