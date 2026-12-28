include "PwdDirectoryModelProof.dfy"
include "../../../core/IO.dfy"

module PwdRecoveryIOProof {
  import DirectoryModelProof = PwdDirectoryModelProof
  import opened BenchWorld
  import C = IOContract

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
    ensures response.err == 0 && response.read.DirectoryItem? ==>
              InodeChildNameValid(response.read.name)
  {
    hide *;
    reveal C.DirectoryResponseFields(), C.DirectoryRequestFields();
    reveal C.LiveDirectoryCapabilitiesFields(), C.LiveDirectoryTopologyFields();
    reveal C.DirectoryOperationCapabilitiesCurrentFields(), C.DirectoryCapabilityReadCurrentFields();
    reveal C.DirectoryCapabilityAnchorCurrentFields(), C.DirectoryCapabilityNamesFields();
    if response.err == 0 && response.read.DirectoryItem? {
      var capability := request.capabilities[request.handle];
      assert response.read.name in capability.remaining;
      assert response.read.name in request.topology.nodes[capability.position].entries;
    }
  }

  lemma StatusKind(request: DirectoryRequest, response: DirectoryResponse)
    requires C.DirectoryResponseFields(request,response)
    requires request.operation == DirectoryCurrentStatus || request.operation == DirectoryFstat
    ensures response.err == 0 ==> response.status.kind == DirectoryKind
  {
    hide *;
    reveal C.DirectoryResponseFields(), C.DirectoryRequestFields();
    reveal C.LiveDirectoryCapabilitiesFields(), C.LiveDirectoryTopologyFields();
    reveal C.DirectoryStatusSameStructure(), C.SampledStatusFields(), C.StatusSampleFields();
    if response.err == 0 && request.operation == DirectoryFstat {
      var handle :| handle in request.capabilities &&
                    request.capabilities[handle].descriptor == [request.fd] &&
                    C.DirectoryStatusSameStructure(
                      request.topology.nodes[request.capabilities[handle].position].status,response.status);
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
              !capabilities[response.handle].includeDots &&
              C.DirectoryCapabilityReadCurrentFields(request.topology,capabilities[response.handle])
    ensures request.operation == DirectoryGetDescriptor && response.err == 0 ==>
              request.handle in capabilities && capabilities[request.handle].descriptor == [response.fd] && response.fd >= 0
    ensures request.operation == DirectoryReadNext && request.handle in request.capabilities ==>
              request.handle in capabilities &&
              capabilities[request.handle].anchorFs == request.capabilities[request.handle].anchorFs &&
              capabilities[request.handle].includeDots == request.capabilities[request.handle].includeDots &&
              C.DirectoryCapabilityReadCurrentFields(request.topology,capabilities[request.handle])
    ensures request.operation == DirectoryClose ==> request.handle !in capabilities
    ensures (request.operation == DirectoryGetDescriptor && request.handle in request.capabilities &&
             C.DirectoryCapabilityReadCurrentFields(request.topology,request.capabilities[request.handle])) ==>
              request.handle in capabilities &&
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

  // The process moved one step up and `parent` describes the directory it reached.
  ghost predicate MovedToParent(topology: LiveDirectoryTopology, before: DirectoryPosition,
                                after: DirectoryPosition, parent: FileStatus)
  {
    before in topology.nodes && after in topology.nodes &&
    after == topology.nodes[before].parent &&
    parent.hostKey == topology.nodes[after].status.hostKey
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
    ensures request.operation == DirectoryReadNext && request.handle in request.capabilities &&
            response.err == 0 && response.read.DirectoryItem? ==>
              request.handle in capabilities &&
              capabilities[request.handle].remaining < request.capabilities[request.handle].remaining
  {
    hide *;
    reveal C.DirectoryOperationSpec(), C.DirectoryResponseFields(), C.DirectoryRequestFields();
    reveal C.DirectoryNextCapabilitiesFields(), C.DirectoryNextPositionFields();
    reveal C.LiveDirectoryCapabilitiesFields();
    assert request.topology.nodes[request.position].parent in request.topology.nodes by {
      reveal C.LiveDirectoryTopologyFields();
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

  lemma PathIsAbsolute(request: DirectoryRequest, response: DirectoryResponse)
    requires C.DirectoryResponseFields(request,response)
    requires request.operation == DirectoryGetCwd
    ensures response.err == 0 ==> IsAbsolutePath(response.path)
  {
    hide *;
    reveal C.DirectoryResponseFields(), C.DirectoryRequestFields();
    reveal C.LiveDirectoryTopologyFields(), C.WorkingDirectoryAgreesFields();
    if response.err == 0 {
      assert request.topology.nodes[request.position].pathname == [response.path];
    }
  }

  lemma RootStatusKind(observations: StatusTimeObservations,
                       failures: (NativeFailureRequest)->int, beforeCursor: nat, afterCursor: nat,
                       fs: FileSystem, result: IOResult<FileStatus>)
    requires C.GetFileStatusSpec(observations,failures,beforeCursor,afterCursor,fs,"/",false,
                                 result.Ok?,C.ResultValue(result,DEFAULT_FILE_STATUS),C.ResultErrno(result))
    ensures C.ResultErrno(result) >= 0
    ensures result.Err? ==> C.ResultErrno(result) > 0
    ensures result.Ok? ==> result.v.kind == DirectoryKind
  {
    hide *;
    reveal C.GetFileStatusSpec(), C.FileStatusStructureContractFields(), C.ResultValue();
    reveal C.DirectoryStatusSameStructure(), C.SampledStatusFields(), C.StatusSampleFields();
    DirectoryModelProof.RootDirectorySnapshotFields(fs);
  }
}
