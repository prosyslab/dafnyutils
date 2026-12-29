include "PwdDirectoryModelProof.dfy"
include "../../../core/IO.dfy"

module PwdRecoveryIOProof {
  import DirectoryModelProof = PwdDirectoryModelProof
  import BenchIO
  import opened BenchWorld
  import C = IOContract

  // The view and the answers of `io` are those of its directory model for the current file machine.
  lemma ViewsOfModel(io: BenchIO.IO)
    ensures io.directoryTopology() == io.directoryModel().views(io.fs())
    ensures io.directoryObservations() == io.directoryModel().observations
  {
    hide *;
    var state := io.directoryState();
  }

  lemma ResponseErrnos(request: DirectoryRequest, response: DirectoryResponse)
    requires C.DirectoryResponseFields(request,response)
    ensures response.err >= 0
    ensures C.ResultErrno(C.DirectoryPathResultFields(response)) == response.err
    ensures C.ResultErrno(C.DirectoryStatusResultFields(response)) == response.err
    ensures C.ResultErrno(C.DirectoryHandleResultFields(response)) == response.err
    ensures C.ResultErrno(C.DirectoryDescriptorResultFields(response)) == response.err
    ensures C.ResultErrno(C.DirectoryReadResultFields(response)) == response.err
    ensures C.ResultErrno(C.DirectoryUnitResultFields(response)) == response.err
  {
    hide *;
    reveal C.DirectoryResponseFields(), C.ResultErrno(), C.IOErrorErrno();
    reveal C.DirectoryPathResultFields(), C.DirectoryStatusResultFields();
    reveal C.DirectoryHandleResultFields(), C.DirectoryDescriptorResultFields();
    reveal C.DirectoryReadResultFields(), C.DirectoryUnitResultFields();
  }

  lemma ReadName(request: DirectoryRequest, response: DirectoryResponse)
    requires C.DirectoryResponseFields(request,response)
    requires request.operation == DirectoryReadNext
    requires request.handle in request.capabilities
    requires !request.capabilities[request.handle].includeDots
    requires request.capabilities[request.handle].openedVersion == |request.namespaceHistory|
    ensures response.err == 0 && response.read.DirectoryItem? ==>
              InodeChildNameValid(response.read.name)
  {
    hide *;
    reveal C.DirectoryResponseFields(), C.DirectoryRequestFields();
    reveal C.LiveDirectoryCapabilitiesFields(), C.LiveDirectoryTopologyFields();
    reveal C.DirectoryOperationCapabilitiesCurrentFields(), C.DirectoryCapabilityReadCurrentFields();
    reveal C.DirectoryCapabilityAnchorCurrentFields(), C.DirectoryCapabilityNamesFields();
    reveal C.DirectoryReadNextFields();
    if response.err == 0 && response.read.DirectoryItem? {
      var capability := request.capabilities[request.handle];
      assert response.read.name in capability.remaining;
      assert response.read.name in request.topology.nodes[capability.position].entries;
    }
  }

  lemma OperationCapabilities(request: DirectoryRequest, observations: DirectoryObservations,
                              response: DirectoryResponse, position: DirectoryPosition,
                              capabilities: map<int,DirectoryCapabilityState>, ordinal: nat,
                              statusOrdinal: nat)
    requires C.DirectoryOperationSpec(request,observations,response,position,
                                      capabilities,ordinal,statusOrdinal)
    ensures (request.operation != DirectoryOpenParent && request.operation != DirectoryGetDescriptor &&
             request.operation != DirectoryReadNext && request.operation != DirectoryClose) ==>
              capabilities == request.capabilities
    ensures request.operation == DirectoryOpenParent && response.err == 0 ==>
              response.handle in capabilities && capabilities[response.handle].anchorFs == request.fs &&
              capabilities[response.handle].openedVersion == |request.namespaceHistory| &&
              !capabilities[response.handle].includeDots &&
              C.DirectoryCapabilityReadCurrentFields(request.topology,capabilities[response.handle])
    ensures request.operation == DirectoryGetDescriptor && response.err == 0 ==>
              request.handle in capabilities && capabilities[request.handle].descriptor == [response.fd] && response.fd >= 0
    ensures request.operation == DirectoryReadNext && request.handle in request.capabilities ==>
              request.handle in capabilities &&
              capabilities[request.handle].openedVersion == request.capabilities[request.handle].openedVersion &&
              capabilities[request.handle].anchorFs == request.capabilities[request.handle].anchorFs &&
              capabilities[request.handle].includeDots == request.capabilities[request.handle].includeDots &&
              C.DirectoryCapabilityReadCurrentFields(request.topology,capabilities[request.handle])
    ensures request.operation == DirectoryClose ==> request.handle !in capabilities
    ensures (request.operation == DirectoryGetDescriptor && request.handle in request.capabilities &&
             C.DirectoryCapabilityReadCurrentFields(request.topology,request.capabilities[request.handle])) ==>
              request.handle in capabilities &&
              capabilities[request.handle].openedVersion == request.capabilities[request.handle].openedVersion &&
              capabilities[request.handle].anchorFs == request.capabilities[request.handle].anchorFs &&
              capabilities[request.handle].includeDots == request.capabilities[request.handle].includeDots &&
              C.DirectoryCapabilityReadCurrentFields(request.topology,capabilities[request.handle]) &&
              (response.err == 0 ==>
                 C.DirectoryOperationCapabilitiesCurrentFields(request.topology,capabilities,DirectoryFchdir,0,response.fd) &&
                 C.DirectoryOperationCapabilitiesCurrentFields(request.topology,capabilities,DirectoryFstat,0,response.fd))
  {
    hide *;
    reveal C.DirectoryOperationSpec(), C.DirectoryResponseFields(), C.DirectoryRequestFields();
    reveal C.DirectoryNextCapabilitiesFields();
    reveal C.DirectoryCapabilityReadCurrentFields(), C.DirectoryCapabilityAnchorCurrentFields();
    reveal C.DirectoryCapabilityNamesFields(), C.DirectoryOperationCapabilitiesCurrentFields();
    if request.operation == DirectoryOpenParent && response.err == 0 {
      assert request.topology.nodes[request.position].parent in request.topology.nodes by {
        reveal C.LiveDirectoryTopologyFields();
      }
    }
  }

  lemma OperationPosition(request: DirectoryRequest, observations: DirectoryObservations,
                          response: DirectoryResponse, position: DirectoryPosition,
                          capabilities: map<int,DirectoryCapabilityState>, ordinal: nat,
                          statusOrdinal: nat)
    requires C.DirectoryOperationSpec(request,observations,response,position,
                                      capabilities,ordinal,statusOrdinal)
    ensures request.position in request.topology.nodes
    ensures request.topology.nodes[request.position].parent in request.topology.nodes
    ensures request.operation != DirectoryFchdir && request.operation != DirectoryChdirParent ==>
              position == request.position
    ensures response.err != 0 ==> position == request.position
    ensures request.operation == DirectoryChdirParent && response.err == 0 ==>
              position == request.topology.nodes[request.position].parent
    ensures request.operation == DirectoryFchdir && response.err == 0 ==>
              forall handle | handle in request.capabilities &&
                              request.capabilities[handle].descriptor == [request.fd] ::
                position == request.capabilities[handle].position
    ensures request.operation == DirectoryOpenParent && response.err == 0 ==>
              response.handle in capabilities &&
              capabilities[response.handle].position == request.topology.nodes[request.position].parent
    ensures request.operation == DirectoryGetDescriptor && request.handle in request.capabilities ==>
              request.handle in capabilities &&
              capabilities[request.handle].position == request.capabilities[request.handle].position
    ensures request.operation == DirectoryReadNext && request.handle in request.capabilities ==>
              request.handle in capabilities &&
              capabilities[request.handle].position == request.capabilities[request.handle].position
    ensures request.operation == DirectoryReadNext && request.handle in request.capabilities &&
            request.capabilities[request.handle].openedVersion == |request.namespaceHistory| &&
            response.err == 0 && response.read.DirectoryItem? ==>
              request.handle in capabilities &&
              capabilities[request.handle].remaining < request.capabilities[request.handle].remaining
  {
    hide *;
    reveal C.DirectoryOperationSpec(), C.DirectoryResponseFields(), C.DirectoryRequestFields();
    reveal C.DirectoryNextCapabilitiesFields(), C.DirectoryNextPositionFields();
    reveal C.LiveDirectoryCapabilitiesFields(), C.DirectoryReadNextFields();
    assert request.topology.nodes[request.position].parent in request.topology.nodes by {
      reveal C.LiveDirectoryTopologyFields();
    }
  }

  // After a move the working directory has the name of its new place; a failed move changes nothing.
  lemma MovedCwd(request: DirectoryRequest, observations: DirectoryObservations,
                 response: DirectoryResponse, position: DirectoryPosition,
                 capabilities: map<int,DirectoryCapabilityState>, ordinal: nat, statusOrdinal: nat,
                 after: FileSystem)
    requires C.DirectoryOperationSpec(request,observations,response,position,capabilities,ordinal,statusOrdinal)
    requires request.operation == DirectoryFchdir || request.operation == DirectoryChdirParent
    requires after == C.DirectoryNextFileSystemFields(request,response)
    ensures response.err != 0 ==> after == request.fs && position == request.position
    ensures response.err == 0 ==>
              position in request.topology.nodes &&
              request.topology.nodes[position].pathname == (if after.cwd == "" then [] else [after.cwd])
  {
    OperationPosition(request,observations,response,position,capabilities,ordinal,statusOrdinal);
    hide *;
    reveal C.DirectoryOperationSpec(), C.DirectoryNextFileSystemFields();
    if response.err == 0 {
      assert C.DirectoryResponseFields(request,response) && position == C.DirectoryNextPositionFields(request,response) by {
        reveal C.DirectoryOperationSpec();
      }
      assert C.LiveDirectoryTopologyFields(request.fs,request.topology) && position in request.topology.nodes by {
        reveal C.DirectoryResponseFields(), C.DirectoryRequestFields(), C.LiveDirectoryCapabilitiesFields();
        reveal C.DirectoryNextPositionFields(), C.LiveDirectoryTopologyFields();
      }
      var pathname := request.topology.nodes[position].pathname;
      assert |pathname| <= 1 && (|pathname| == 1 ==> IsAbsolutePath(pathname[0])) by {
        reveal C.LiveDirectoryTopologyFields();
      }
      assert after.cwd == C.DirectoryPositionPathFields(request.topology,position) by {
        reveal C.DirectoryNextFileSystemFields();
      }
      assert after.cwd == (if |pathname| == 1 then pathname[0] else "") by {
        reveal C.DirectoryPositionPathFields();
      }
      assert pathname == (if after.cwd == "" then [] else [after.cwd]) by {
        reveal IsAbsolutePath();
      }
    }
  }

  lemma StatusKey(request: DirectoryRequest, response: DirectoryResponse)
    requires C.DirectoryResponseFields(request,response)
    requires response.err == 0
    ensures request.operation == DirectoryCurrentStatus ==>
              request.position in request.topology.nodes &&
              response.status.hostKey == request.topology.nodes[request.position].status.hostKey
    ensures request.operation == DirectoryFstat ==>
              forall handle | handle in request.capabilities &&
                              request.capabilities[handle].descriptor == [request.fd] ::
                request.capabilities[handle].position in request.topology.nodes &&
                response.status.hostKey ==
                request.topology.nodes[request.capabilities[handle].position].status.hostKey
  {
    hide *;
    reveal C.DirectoryResponseFields(), C.DirectoryRequestFields();
    reveal C.LiveDirectoryCapabilitiesFields(), C.DirectoryStatusSameStructure();
    reveal C.SampledStatusFields(), C.StatusSampleFields();
  }

  // The operation carries the live tree, in which every parent is nearer the root.
  lemma ParentIsNearerRoot(request: DirectoryRequest, response: DirectoryResponse,
                           position: DirectoryPosition)
    requires C.DirectoryResponseFields(request,response)
    requires position in request.topology.nodes && position != request.topology.root
    ensures var parent := request.topology.nodes[position].parent;
            parent in request.topology.nodes &&
            request.topology.nodes[parent].depth < request.topology.nodes[position].depth
  {
    hide *;
    reveal C.DirectoryResponseFields(), C.DirectoryRequestFields(), C.LiveDirectoryTopologyFields();
  }

  lemma RootStatusKey(request: DirectoryRequest, response: DirectoryResponse,
                      observations: StatusTimeObservations,
                      failures: (NativeFailureRequest)->int, beforeCursor: nat, afterCursor: nat,
                      result: IOResult<FileStatus>)
    requires C.DirectoryResponseFields(request,response)
    requires C.GetFileStatusSpec(observations,failures,beforeCursor,afterCursor,request.fs,"/",false,
                                 result.Ok?,C.ResultValue(result,DEFAULT_FILE_STATUS),C.ResultErrno(result))
    requires result.Ok?
    ensures request.topology.root in request.topology.nodes
    ensures result.v.hostKey == request.topology.nodes[request.topology.root].status.hostKey
  {
    hide *;
    reveal C.DirectoryResponseFields(), C.DirectoryRequestFields(), C.LiveDirectoryTopologyFields();
    reveal C.GetFileStatusSpec(), C.FileStatusStructureContractFields(), C.ResultValue();
    reveal C.DirectoryStatusSameStructure(), C.SampledStatusFields(), C.StatusSampleFields();
    DirectoryModelProof.RootDirectorySnapshotFields(request.fs);
  }

  // A listing of `position`, opened at namespace version `version`, that has `remaining` names still to be read.
  ghost predicate Listing(topology: LiveDirectoryTopology, capabilities: map<int,DirectoryCapabilityState>,
                          handle: int, position: DirectoryPosition, remaining: set<string>, version: nat)
  {
    handle in capabilities && position in topology.nodes &&
    var capability := capabilities[handle];
    capability.position == position && !capability.includeDots && capability.anchorTopology == topology &&
    capability.openedVersion == version &&
    capability.remaining == remaining && remaining <= topology.nodes[position].entries.Keys
  }

  lemma ListingIsCurrent(topology: LiveDirectoryTopology, capabilities: map<int,DirectoryCapabilityState>,
                         handle: int, position: DirectoryPosition, remaining: set<string>, version: nat)
    requires Listing(topology,capabilities,handle,position,remaining,version)
    ensures C.DirectoryCapabilityReadCurrentFields(topology,capabilities[handle])
    ensures C.DirectoryOperationCapabilitiesCurrentFields(topology,capabilities,DirectoryReadNext,handle,0)
  {
    hide *;
    reveal Listing(), C.DirectoryCapabilityReadCurrentFields(), C.DirectoryCapabilityAnchorCurrentFields();
    reveal C.DirectoryCapabilityNamesFields(), C.DirectoryOperationCapabilitiesCurrentFields();
  }

  lemma OpenedListing(request: DirectoryRequest, observations: DirectoryObservations,
                      response: DirectoryResponse, position: DirectoryPosition,
                      capabilities: map<int,DirectoryCapabilityState>, ordinal: nat, statusOrdinal: nat)
    requires C.DirectoryOperationSpec(request,observations,response,position,capabilities,ordinal,statusOrdinal)
    requires request.operation == DirectoryOpenParent && response.err == 0
    ensures request.position in request.topology.nodes
    ensures var above := request.topology.nodes[request.position].parent;
            above in request.topology.nodes &&
            Listing(request.topology,capabilities,response.handle,above,request.topology.nodes[above].entries.Keys,
                    |request.namespaceHistory|)
  {
    OperationPosition(request,observations,response,position,capabilities,ordinal,statusOrdinal);
    hide *;
    reveal Listing(), C.DirectoryOperationSpec(), C.DirectoryNextCapabilitiesFields();
  }

  lemma DescribedListing(request: DirectoryRequest, observations: DirectoryObservations,
                         response: DirectoryResponse, position: DirectoryPosition,
                         capabilities: map<int,DirectoryCapabilityState>, ordinal: nat, statusOrdinal: nat,
                         at: DirectoryPosition, remaining: set<string>, version: nat)
    requires C.DirectoryOperationSpec(request,observations,response,position,capabilities,ordinal,statusOrdinal)
    requires request.operation == DirectoryGetDescriptor
    requires Listing(request.topology,request.capabilities,request.handle,at,remaining,version)
    ensures Listing(request.topology,capabilities,request.handle,at,remaining,version)
    ensures response.err == 0 ==> capabilities[request.handle].descriptor == [response.fd]
  {
    hide *;
    reveal Listing(), C.DirectoryOperationSpec(), C.DirectoryNextCapabilitiesFields();
    reveal C.DirectoryResponseFields();
  }

  lemma ReadListing(request: DirectoryRequest, observations: DirectoryObservations,
                    response: DirectoryResponse, position: DirectoryPosition,
                    capabilities: map<int,DirectoryCapabilityState>, ordinal: nat, statusOrdinal: nat,
                    at: DirectoryPosition, remaining: set<string>, version: nat)
    requires C.DirectoryOperationSpec(request,observations,response,position,capabilities,ordinal,statusOrdinal)
    requires request.operation == DirectoryReadNext
    requires Listing(request.topology,request.capabilities,request.handle,at,remaining,version)
    requires version == |request.namespaceHistory|
    requires response.err == 0
    ensures response.read.DirectoryEnd? ==> remaining == {}
    ensures response.read.DirectoryItem? ==>
              response.read.name in remaining && InodeChildNameValid(response.read.name) &&
              response.read.name in request.topology.nodes[at].entries &&
              response.read.inode == request.topology.nodes[at].entries[response.read.name].rawInode &&
              Listing(request.topology,capabilities,request.handle,at,remaining - {response.read.name},version)
  {
    assert response == observations(request) && C.DirectoryResponseFields(request,response) by {
      hide *;
      reveal C.DirectoryOperationSpec();
    }
    assert request.handle in request.capabilities && !request.capabilities[request.handle].includeDots by {
      reveal Listing();
    }
    ReadName(request,response) by {
      reveal Listing();
    }
    hide *;
    reveal Listing(), C.DirectoryOperationSpec(), C.DirectoryNextCapabilitiesFields();
    reveal C.DirectoryResponseFields(), C.DirectoryReadNextFields();
  }

  lemma LstatEntry(request: DirectoryRequest, response: DirectoryResponse)
    requires C.DirectoryResponseFields(request,response)
    requires request.operation == DirectoryEntryLstat && response.err == 0
    ensures request.position in request.topology.nodes
    ensures request.name in request.topology.nodes[request.position].entries
    ensures response.status.hostKey == request.topology.nodes[request.position].entries[request.name].status.hostKey
  {
    hide *;
    reveal C.DirectoryResponseFields(), C.DirectoryRequestFields();
    reveal C.DirectoryStatusSameStructure(), C.SampledStatusFields(), C.StatusSampleFields();
  }
}
