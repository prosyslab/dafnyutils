include "namespace_lookup.dfy"

// The model has a valid state after every response that the contract of a directory
// operation admits, after the opening of a directory and after a change of mode.
// Results: DirectoryResourcesNextStateFields, DirectoryResourcesOpenedFields,
// DirectoryResourcesModeFields and DirectoryResourcesReplaceLegacy.
module DirectoryStateValidity {
  import Result = Results
  import opened BenchWorld
  import opened C = IOContract
  import Lookup = NamespaceLookup

  lemma InodeTopologyLookupTreeFields(
    before: FileSystem,
    after: FileSystem,
    tree: InodeTree,
    segs: seq<string>
  )
    requires FileSystemTopologyUnchangedExceptMode(before, after)
    ensures InodeFsLookupTreeSegments(
              before.inodes, tree, segs
            ) == InodeFsLookupTreeSegments(after.inodes, tree, segs)
    decreases |segs|
  {
    reveal FileSystemTopologyUnchangedExceptMode();
    if tree.id in before.inodes && |segs| > 0 {
      assert tree.id in after.inodes;
      assert NodeShapeUnchangedExceptMode(
          before.inodes[tree.id].node,
          after.inodes[tree.id].node
        );
      match (
          before.inodes[tree.id].node,
          after.inodes[tree.id].node
        )
      case (Directory(_, _, _), Directory(_, _, _)) =>
        if segs[0] in tree.children {
          InodeTopologyLookupTreeFields(
            before, after, tree.children[segs[0]], segs[1..]
          );
        }
      case (Regular(_, _, _, _), Regular(_, _, _, _)) =>
      case (Symlink(_, _, _, _), Symlink(_, _, _, _)) =>
      case (Inaccessible(_), Inaccessible(_)) =>
      case _ =>
        assert false by {
          reveal NodeShapeUnchangedExceptMode();
        }
    }
  }

  lemma FileSystemTopologyLookupSegmentsFields(
    before: FileSystem,
    after: FileSystem,
    segs: seq<string>
  )
    requires FileSystemTopologyUnchangedExceptMode(before, after)
    ensures FsLookupSegments(before, segs) ==
            FsLookupSegments(after, segs)
  {
    reveal FileSystemTopologyUnchangedExceptMode();
    assert before.namespace == after.namespace;
    InodeTopologyLookupTreeFields(
      before, after, before.namespace, segs
    );
  }

  lemma FileSystemTopologyPathFields(
    before: FileSystem,
    after: FileSystem,
    path: Path
  )
    requires FileSystemTopologyUnchangedExceptMode(before, after)
    ensures FsContainsPath(before, path) == FsContainsPath(after, path)
    ensures FsContainsPath(before, path) ==>
              NodeShapeUnchangedExceptMode(
                FsNodeAt(before, path), FsNodeAt(after, path)
              )
  {
    FileSystemTopologyLookupSegmentsFields(
      before, after, FsSegments(before, path)
    );
    reveal FsContainsPath(), FsLookupNode(), FsNodeAt();
    reveal InodeFsContainsPath(), InodeFsLookupNode(),
           InodeFsLookupId(), FsSegments(), FsAbsolutePath(), FsLookupSegments();
    if FsContainsPath(before, path) {
      var id := InodeFsLookupId(before, path).v;
      reveal FileSystemTopologyUnchangedExceptMode();
      assert id in before.inodes;
      assert id in after.inodes;
    }
  }

  ghost function DirectoryResourcesReplaceLegacy(resources: ValidDirectoryResources,
                                                 handles: map<int, DirHandleState>, origins: map<int, FileSystem>):
    (after: DirectoryResources)
    requires origins.Keys <= handles.Keys
    requires handles.Keys !! resources.live.capabilities.Keys
    ensures DirectoryResourcesFields(after)
    ensures after.legacy == handles && after.origins == origins
    ensures after.live == resources.live
  {
    DirectoryResources(handles,origins,resources.live)
  }

  ghost function DirectoryResourcesReplaceLive(resources: ValidDirectoryResources,
                                               state: ValidDirectoryState): (after: DirectoryResources)
    requires resources.legacy.Keys !! state.capabilities.Keys
    ensures DirectoryResourcesFields(after)
    ensures after.legacy == resources.legacy && after.origins == resources.origins
    ensures after.live == state
  {
    DirectoryResources(resources.legacy,resources.origins,state)
  }

  ghost predicate DirectoryStateRequestFields(state: ValidDirectoryState, request: DirectoryRequest)
  {
    request.ordinal == state.ordinal && request.position == state.position &&
    request.capabilities == state.capabilities &&
    request.topology == state.model.views(request.fs) && DirectoryRequestFields(request)
  }

  lemma DirectoryTransitionStateFields(state: ValidDirectoryState,
                                       request: DirectoryRequest, response: DirectoryResponse)
    requires DirectoryStateRequestFields(state,request)
    requires DirectoryResponseFields(request,response)
    ensures DirectoryStateFields(DirectoryState(state.model,
                                                DirectoryNextPositionFields(request,response),
                                                DirectoryNextCapabilitiesFields(request,response),state.ordinal + 1))
  {
    hide *;
    reveal DirectoryStateRequestFields(), DirectoryStateFields(), DirectoryModelFields();
    reveal DirectoryResponseFields(), DirectoryRequestFields();
    reveal DirectoryNextPositionFields(), DirectoryNextCapabilitiesFields();
    var afterCapabilities := DirectoryNextCapabilitiesFields(request,response);
    if response.err == 0 && request.operation == DirectoryChdirParent {
      reveal LiveDirectoryTopologyFields();
      assert request.topology.nodes[request.position].parent in request.topology.nodes;
    }
    forall handle | handle in afterCapabilities
      ensures var capability := afterCapabilities[handle];
              LiveDirectoryTopologyFields(capability.anchorFs,capability.anchorTopology) &&
              capability.anchorTopology.nodes.Keys <= state.model.positions &&
              capability.position in state.model.positions && capability.position in capability.anchorTopology.nodes &&
              capability.remaining <= DirectoryCapabilityNamesFields(capability.anchorTopology,capability.position,capability.includeDots) &&
              |capability.descriptor| <= 1 &&
              (|capability.descriptor| == 1 ==> capability.descriptor[0] >= 0)
    {
      if response.err == 0 && request.operation == DirectoryOpenParent && handle == response.handle {
        reveal LiveDirectoryTopologyFields(), DirectoryCapabilityNamesFields();
        var parent := request.topology.nodes[request.position].parent;
        assert parent in request.topology.nodes;
        var openedCapability := afterCapabilities[handle];
        assert openedCapability.anchorTopology == request.topology;
        assert openedCapability.position == parent;
        assert !openedCapability.includeDots;
        assert openedCapability.remaining == request.topology.nodes[parent].entries.Keys;
        assert openedCapability.remaining <= DirectoryCapabilityNamesFields(
                                               openedCapability.anchorTopology,openedCapability.position,openedCapability.includeDots);
      } else {
        assert handle in state.capabilities;
        var prior := state.capabilities[handle];
        assert prior.remaining <= DirectoryCapabilityNamesFields(prior.anchorTopology,prior.position,prior.includeDots);
        assert afterCapabilities[handle].anchorTopology == prior.anchorTopology;
        assert afterCapabilities[handle].position == prior.position;
        assert afterCapabilities[handle].includeDots == prior.includeDots;
        assert afterCapabilities[handle].remaining <= prior.remaining;
        if response.err == 0 && request.operation == DirectoryGetDescriptor && handle == request.handle {
          assert response.fd >= 0;
        }
      }
    }
    forall left, right | left in afterCapabilities && right in afterCapabilities &&
                         |afterCapabilities[left].descriptor| == 1 &&
                         afterCapabilities[left].descriptor == afterCapabilities[right].descriptor
      ensures left == right
    {
      if response.err == 0 && request.operation == DirectoryGetDescriptor &&
         (left == request.handle || right == request.handle) {
        if left != right {
          var other := if left == request.handle then right else left;
          assert other in request.capabilities && other != request.handle;
          assert request.capabilities[other].descriptor != [response.fd];
          assert false;
        }
      } else {
        assert left in state.capabilities && right in state.capabilities;
        assert state.capabilities[left].descriptor == state.capabilities[right].descriptor;
      }
    }
  }

  ghost function DirectoryNextStateFields(state: ValidDirectoryState,
                                          request: DirectoryRequest, response: DirectoryResponse): (next: ValidDirectoryState)
    requires DirectoryStateRequestFields(state,request)
    requires DirectoryResponseFields(request,response)
    ensures next == DirectoryState(state.model,DirectoryNextPositionFields(request,response),
                                   DirectoryNextCapabilitiesFields(request,response),state.ordinal + 1)
  {
    hide *;
    DirectoryTransitionStateFields(state,request,response);
    DirectoryState(state.model,DirectoryNextPositionFields(request,response),
                   DirectoryNextCapabilitiesFields(request,response),state.ordinal + 1)
  }

  lemma DirectoryTransitionOwnershipFields(request: DirectoryRequest, response: DirectoryResponse)
    requires DirectoryResponseFields(request,response)
    ensures DirectoryNextCapabilitiesFields(request,response).Keys !! request.occupiedLegacyHandles
  {
    hide *;
    reveal DirectoryResponseFields(), DirectoryRequestFields(), DirectoryNextCapabilitiesFields();
    var after := DirectoryNextCapabilitiesFields(request,response);
    forall handle | handle in after
      ensures handle !in request.occupiedLegacyHandles
    {
      if response.err == 0 && request.operation == DirectoryOpenParent && handle == response.handle {
        assert handle !in request.occupiedLegacyHandles;
      } else {
        assert handle in request.capabilities;
      }
    }
  }

  ghost function DirectoryResourcesNextStateFields(resources: ValidDirectoryResources,
                                                   request: DirectoryRequest, response: DirectoryResponse): (after: ValidDirectoryResources)
    requires DirectoryStateRequestFields(resources.live,request)
    requires request.occupiedLegacyHandles == resources.legacy.Keys
    requires DirectoryResponseFields(request,response)
    ensures after.legacy == resources.legacy && after.origins == resources.origins
    ensures after.live == DirectoryNextStateFields(resources.live,request,response)
  {
    var next := DirectoryNextStateFields(resources.live,request,response);
    DirectoryTransitionOwnershipFields(request,response);
    DirectoryResourcesReplaceLive(resources,next)
  }

  // A native mode effect may update an unnamed object while the visible
  // filesystem stays equal. Captured descriptor anchors remain authenticated
  // snapshots, independent of the current model view at that same FS value.
  ghost function DirectoryStateAtSnapshotFields(state: ValidDirectoryState,
                                                fs: FileSystem, topology: LiveDirectoryTopology): (after: ValidDirectoryState)
    requires LiveDirectoryTopologyFields(fs,topology)
    requires topology.nodes.Keys == state.model.positions
    ensures after.position == state.position && after.capabilities == state.capabilities
    ensures after.ordinal == state.ordinal && after.model.positions == state.model.positions
    ensures after.model.observations == state.model.observations
    ensures after.model.views(fs) == topology
    ensures forall other: FileSystem | other != fs :: after.model.views(other) == state.model.views(other)
  {
    hide *;
    reveal DirectoryStateFields(), DirectoryModelFields();
    var views := (other: FileSystem) => if other == fs then topology else state.model.views(other);
    var model := DirectoryModel(state.model.positions,views,state.model.observations);
    assert forall other: FileSystem :: LiveDirectoryTopologyFields(other,views(other)) &&
                                       views(other).nodes.Keys == model.positions;
    assert DirectoryModelFields(model);
    DirectoryState(model,state.position,state.capabilities,state.ordinal)
  }

  ghost function ExtendTopologyDomainFields(fs: FileSystem,
                                            before: LiveDirectoryTopology, positions: set<DirectoryPosition>): (after: LiveDirectoryTopology)
    requires LiveDirectoryTopologyFields(fs,before)
    requires before.nodes.Keys <= positions
    ensures LiveDirectoryTopologyFields(fs,after)
    ensures Extends(before,after)
    ensures after.nodes.Keys == positions
  {
    var empty := before.nodes[before.root].(parent := before.root,pathname := [],
                 entries := map[],selfRawInode := 0,parentRawInode := 0,parentMountBoundary := false,
                 depth := before.nodes[before.root].depth+1);
    var nodes := map position | position in positions ::
                   if position in before.nodes then before.nodes[position] else empty;
    var after := before.(nodes := nodes);
    reveal LiveDirectoryTopologyFields();
    forall position | position in before.nodes
      ensures after.nodes[position] == before.nodes[position]
    {
      assert position in positions;
    }
    assert LiveDirectoryTopologyFields(fs,after);
    after
  }

  ghost function ExtendDirectoryModelFields(model: DirectoryModel,
                                            fs: FileSystem, topology: LiveDirectoryTopology): (after: DirectoryModel)
    requires DirectoryModelFields(model)
    requires LiveDirectoryTopologyFields(fs,topology)
    requires model.positions <= topology.nodes.Keys
    ensures DirectoryModelFields(after)
    ensures after.positions == topology.nodes.Keys
    ensures after.observations == model.observations
    ensures after.views(fs) == topology
  {
    var positions := topology.nodes.Keys;
    var views := (other: FileSystem) =>
                   if other == fs then topology
                   else ExtendTopologyDomainFields(other,model.views(other),positions);
    var after := DirectoryModel(positions,views,model.observations);
    reveal DirectoryModelFields();
    assert after.views(fs) == topology;
    assert forall other: FileSystem ::
        LiveDirectoryTopologyFields(other,after.views(other)) &&
        after.views(other).nodes.Keys == after.positions;
    after
  }

  // IOContract keeps its own copy of this lemma private.
  lemma {:isolate_assertions} ModeChangedRecordFacts(record:InodeRecord,mode:bv32,now:int)
    requires InodeStorageConsistent(record) && InodeKindConsistent(record)
    ensures var after:=ModeChangedRecordFields(record,mode,now);
            after.hostKey==record.hostKey && after.links==record.links && after.kind==record.kind &&
            after.ownership==record.ownership && after.storage==record.storage &&
            InodeStorageConsistent(after) && InodeKindConsistent(after) &&
            InodeSameNodeKind(record.node,after.node) && NodeShapeUnchangedExceptMode(record.node,after.node)
    ensures !record.node.Inaccessible? ==> var after:=ModeChangedRecordFields(record,mode,now);
                                           NodeMode(after.node)==NormalizeMode(mode) && NodeTimes(after.node)==NodeTimes(record.node).(ctimeSec:=now,ctimeNsec:=0)
  {
    hide *;
    reveal ModeChangedRecordFields(),InodeRecordWithNode(),WithNodeMode(),WithNodeChangeTime(),WithNodeTimes(),NodeTimes(),NodeMode();
    reveal InodeStorageConsistent(),InodeKindConsistent(),NodeStorageSize(),InodeSameNodeKind(),NodeShapeUnchangedExceptMode(),NormalizeMode();
    assert NormalizeMode(NormalizeMode(mode)) == NormalizeMode(mode);
    if !record.node.Inaccessible? {
      var after := ModeChangedRecordFields(record,mode,now);
      assert NodeMode(after.node) == NormalizeMode(mode) by {
        match record.node
        case Regular(_,_,_,_) =>
        case Directory(_,_,_) =>
        case Symlink(_,_,_,_) =>
        case Inaccessible(_) =>
      }
    }
  }

  lemma {:isolate_assertions} ModeChangedRecordStatus(fs:FileSystem,objects:map<HostInodeKey,InodeRecord>,key:HostInodeKey,
                                                      mode:bv32,now:int,status:FileStatus)
    requires LiveObjectRecordsFields(fs,objects)
    requires key in objects && !objects[key].node.Inaccessible?
    requires LiveRecordStatusFields(objects,status)
    ensures LiveRecordStatusFields(ModeChangedRecordsFields(objects,key,mode,now),ModeChangedStatusFields(status,key,mode,now))
    ensures ModeChangedStatusFields(status,key,mode,now).hostKey==status.hostKey
    ensures ModeChangedStatusFields(status,key,mode,now).kind==status.kind
  {
    hide *;
    reveal LiveObjectRecordsFields(),LiveRecordStatusFields(),DirectoryStatusSameStructure(), StatusSampleFields(), SampledStatusFields(),ModeChangedRecordsFields(),ModeChangedStatusFields();
    if status.hostKey==key {
      ModeChangedRecordFacts(objects[key],mode,now);
      reveal FileStatusForRecord();
    }
  }

  lemma {:isolate_assertions} ModeChangedObjectsValid(fs:FileSystem,topology:LiveDirectoryTopology,key:HostInodeKey,mode:bv32,now:int)
    requires LiveObjectRecordsFields(fs,topology.objects)
    ensures LiveObjectRecordsFields(ModeChangedFilesystemFields(fs,key,mode,now),ModeChangedRecordsFields(topology.objects,key,mode,now))
  {
    hide *;
    reveal LiveObjectRecordsFields(),ModeChangedRecordsFields();
    var after:=ModeChangedFilesystemFields(fs,key,mode,now);
    var objects:=ModeChangedRecordsFields(topology.objects,key,mode,now);
    forall id | id in topology.objects
      ensures objects[id].hostKey==id && objects[id].links.LinkCountKnown?
      ensures InodeStorageConsistent(objects[id]) && InodeKindConsistent(objects[id])
    {
      if id==key { ModeChangedRecordFacts(topology.objects[id],mode,now); }
    }
    forall id | id in fs.inodes
      ensures after.inodes[id].hostKey in objects && objects[after.inodes[id].hostKey]==after.inodes[id]
    {
      assert topology.objects[fs.inodes[id].hostKey]==fs.inodes[id];
      if fs.inodes[id].hostKey==key { ModeChangedRecordFacts(fs.inodes[id],mode,now); }
    }
  }

  lemma {:isolate_assertions} ModeChangedPath(fs:FileSystem,key:HostInodeKey,mode:bv32,now:int,path:Path)
    requires FsContainsPath(fs,path)
    ensures var after:=ModeChangedFilesystemFields(fs,key,mode,now);
            FsContainsPath(after,path) && FsIdAt(after,path)==FsIdAt(fs,path)
    ensures var after:=ModeChangedFilesystemFields(fs,key,mode,now);
            NodeShapeUnchangedExceptMode(FsNodeAt(fs,path),FsNodeAt(after,path))
  {
    hide *;
    var after:=ModeChangedFilesystemFields(fs,key,mode,now);
    FileSystemTopologyPathFields(fs,after,path);
    FileSystemTopologyLookupSegmentsFields(fs,after,FsSegments(fs,path));
    reveal FsIdAt(),InodeFsLookupId(), FsSegments(), FsAbsolutePath(),FsLookupSegments();
  }

  lemma DirectoryEntryShapeFields(path:Path,before:FsNode,after:FsNode)
    requires NodeShapeUnchangedExceptMode(before,after)
    ensures EntryForNode(path,before)==EntryForNode(path,after)
  {
    hide *;
    reveal NodeShapeUnchangedExceptMode(),EntryForNode();
  }

  lemma {:isolate_assertions} DirectorySnapshotShape(before:FileSystem,after:FileSystem,path:Path)
    requires FileSystemTopologyUnchangedExceptMode(before,after)
    requires FsContainsPath(before,path)
    ensures FsContainsPath(after,path)
    ensures DirectoryEntriesForPathFields(before,path)==DirectoryEntriesForPathFields(after,path)
  {
    hide *;
    var segments:=FsSegments(before,path);
    assert FsSegments(after,path)==segments by {
      reveal FsSegments(),FsAbsolutePath(),FileSystemTopologyUnchangedExceptMode();
    }
    FileSystemTopologyPathFields(before,after,path);
    FileSystemTopologyLookupSegmentsFields(before,after,segments);
    reveal DirectoryEntriesForPathFields(),FsLookupSegments(),FsContainsPath(),InodeFsContainsPath(),InodeFsLookupId(), FsSegments(), FsAbsolutePath();
    var tree:=InodeFsLookupTreeSegments(before.inodes,before.namespace,segments).v;
    assert InodeTreeWellFormed(before.namespace,before.inodes) && InodeTreeWellFormed(after.namespace,after.inodes) by {
      reveal ValidInodeFileSystemData(),InodeNamespaceWellFormed();
    }
    C.KernelLookupTreeWellFormed(before.inodes,before.namespace,segments,tree);
    C.KernelLookupTreeWellFormed(after.inodes,after.namespace,segments,tree);
    reveal DirectoryEntriesForTreeFields();
    forall name | name in tree.children && ValidLeafName(name)
      ensures EntryForNode(name,InodeTreeChildNodeFields(before,tree,name))==EntryForNode(name,InodeTreeChildNodeFields(after,tree,name))
    {
      reveal InodeTreeChildNodeFields(),FileSystemTopologyUnchangedExceptMode();
      var child:=tree.children[name].id;
      assert child in before.inodes && child in after.inodes by {
        reveal InodeTreeWellFormed();
        assert InodeTreeWellFormed(tree.children[name],before.inodes) && InodeTreeWellFormed(tree.children[name],after.inodes);
      }
      assert NodeShapeUnchangedExceptMode(before.inodes[child].node,after.inodes[child].node);
      assert InodeTreeChildNodeFields(before,tree,name)==before.inodes[child].node;
      assert InodeTreeChildNodeFields(after,tree,name)==after.inodes[child].node;
      assert NodeShapeUnchangedExceptMode(InodeTreeChildNodeFields(before,tree,name),InodeTreeChildNodeFields(after,tree,name));
      DirectoryEntryShapeFields(name,InodeTreeChildNodeFields(before,tree,name),InodeTreeChildNodeFields(after,tree,name));
    }
  }

  lemma {:isolate_assertions} ModeChangedTopologyValid(fs:FileSystem,topology:LiveDirectoryTopology,key:HostInodeKey,mode:bv32,now:int)
    requires LiveDirectoryTopologyFields(fs,topology)
    requires key in topology.objects
    requires !topology.objects[key].node.Inaccessible? && !topology.objects[key].node.Symlink?
    ensures LiveDirectoryTopologyFields(ModeChangedFilesystemFields(fs,key,mode,now),ModeChangedTopologyFields(topology,key,mode,now))
  {
    hide *;
    reveal LiveDirectoryTopologyFields(),LiveRecordStatusFields(),LiveObjectRecordsFields(),ModeChangedRecordsFields();
    reveal ModeChangedTopologyFields(),ModeChangedDirectoryFields(),ModeChangedEntryFields(),ModeChangedStatusFields();
    reveal FsIdAt(),FsContainsPath(),InodeFsContainsPath(),InodeFsLookupId(), FsSegments(), FsAbsolutePath();
    var afterFs:=ModeChangedFilesystemFields(fs,key,mode,now);
    var after:=ModeChangedTopologyFields(topology,key,mode,now);
    ModeChangedObjectsValid(fs,topology,key,mode,now);
    assert after.root==topology.root && after.nodes.Keys==topology.nodes.Keys;
    forall position | position in after.nodes
      ensures var node := after.nodes[position];
              node.status.kind == DirectoryKind && node.parent in after.nodes &&
              (position != after.root ==> after.nodes[node.parent].depth < node.depth) &&
              (node.selfRawInode != 0 ==> node.selfRawInode == node.status.hostKey.inode) &&
              LiveRecordStatusFields(after.objects, node.status) &&
              after.objects[node.status.hostKey].node.Directory? &&
              |node.pathname| <= 1 &&
              (forall name | name in node.entries ::
                 InodeChildNameValid(name) && node.entries[name].rawInode >= 0 &&
                 LiveRecordStatusFields(after.objects, node.entries[name].status) &&
                 |node.entries[name].directory| <= 1 &&
                 (node.pathname == [] && node.entries[name].status.kind == DirectoryKind ==>
                    |node.entries[name].directory| == 1) &&
                 DirectoryEntryKindAgreesFields(node.entries[name].kind, node.entries[name].status.kind) &&
                 (!node.entries[name].mountBoundary &&
                  node.status.hostKey.device == node.entries[name].status.hostKey.device &&
                  node.entries[name].rawInode != 0 ==>
                    node.entries[name].rawInode == node.entries[name].status.hostKey.inode) &&
                 (|node.entries[name].directory| == 1 ==>
                    node.entries[name].directory[0] in after.nodes &&
                    node.entries[name].status.kind == DirectoryKind &&
                    after.nodes[node.entries[name].directory[0]].status.hostKey == node.entries[name].status.hostKey &&
                    after.nodes[node.entries[name].directory[0]].parent == position)) &&
              (|node.pathname| == 1 ==>
                 var path := node.pathname[0];
                 IsAbsolutePath(path) && NormalizePath(path) == path &&
                 FsContainsPath(afterFs,path) && FsNodeAt(afterFs,path).Directory? &&
                 node.status.hostKey == afterFs.inodes[FsIdAt(afterFs,path)].hostKey &&
                 DirectoryStatusSameStructure(FileStatusForRecord(afterFs.inodes[FsIdAt(afterFs,path)]), node.status) &&
                 (position == after.root || after.nodes[node.parent].pathname == [ParentPath(path)]) &&
                 node.entries.Keys == (set entry | entry in DirectoryEntriesForPathFields(afterFs,path) :: entry.name) &&
                 (forall name | name in node.entries ::
                    FsContainsPath(afterFs,AppendPath(path,name)) &&
                    node.entries[name].status.hostKey == afterFs.inodes[FsIdAt(afterFs,AppendPath(path,name))].hostKey &&
                    DirectoryStatusSameStructure(FileStatusForRecord(afterFs.inodes[FsIdAt(afterFs,AppendPath(path,name))]),
                                                 node.entries[name].status) &&
                    (|node.entries[name].directory| == 1 ==>
                       after.nodes[node.entries[name].directory[0]].pathname == [AppendPath(path,name)])))
    {
      var priorNode:=topology.nodes[position];
      var node:=after.nodes[position];
      ModeChangedRecordStatus(fs,topology.objects,key,mode,now,priorNode.status);
      assert after.objects[node.status.hostKey].node.Directory? by {
        reveal ModeChangedRecordsFields();
        if node.status.hostKey==key { ModeChangedRecordFacts(topology.objects[key],mode,now); }
        reveal InodeSameNodeKind();
      }
      forall name | name in priorNode.entries
        ensures LiveRecordStatusFields(after.objects,node.entries[name].status)
      {
        ModeChangedRecordStatus(fs,topology.objects,key,mode,now,priorNode.entries[name].status);
      }
      if |priorNode.pathname|==1 {
        var path:=priorNode.pathname[0];
        ModeChangedPath(fs,key,mode,now,path);
        DirectorySnapshotShape(fs,afterFs,path);
        assert FsNodeAt(afterFs,path).Directory? by { reveal NodeShapeUnchangedExceptMode(); }
        assert DirectoryStatusSameStructure(FileStatusForRecord(afterFs.inodes[FsIdAt(afterFs,path)]),node.status) by {
          reveal LiveRecordStatusFields(),LiveObjectRecordsFields();
        }
        forall name | name in priorNode.entries
          ensures FsContainsPath(afterFs,AppendPath(path,name))
          ensures node.entries[name].status.hostKey==afterFs.inodes[FsIdAt(afterFs,AppendPath(path,name))].hostKey
          ensures DirectoryStatusSameStructure(FileStatusForRecord(afterFs.inodes[FsIdAt(afterFs,AppendPath(path,name))]),node.entries[name].status)
        {
          ModeChangedPath(fs,key,mode,now,AppendPath(path,name));
          reveal LiveRecordStatusFields(),LiveObjectRecordsFields();
        }
      }
    }
    assert LiveObjectRecordsFields(afterFs,after.objects);
    assert after.root in after.nodes && after.nodes[after.root].parent==after.root && after.nodes[after.root].pathname==["/"];
    assert LiveDirectoryTopologyFields(afterFs,after) by {
      hide *;
      reveal LiveDirectoryTopologyFields();
    }
  }

  lemma CwdTargetRecordIsObservedFields(fs: FileSystem,context: CwdContext,target: CwdTarget)
    requires CwdContextFields(fs,context)
    requires CwdTargetFields(fs,context,target)
    ensures CwdTargetRecordFields(fs,context,target).hostKey in context.topology.objects
    ensures context.topology.objects[CwdTargetRecordFields(fs,context,target).hostKey] ==
            CwdTargetRecordFields(fs,context,target)
  {
    reveal CwdContextFields(), CwdTargetFields(), CwdTargetRecordFields();
    reveal LiveDirectoryTopologyFields(), LiveObjectRecordsFields();
    match target
    case CwdNamedTarget(path) =>
      reveal ValidInodeFileSystemData(),InodeNamespaceWellFormed();
             reveal FsContainsPath(),InodeFsContainsPath(),InodeFsLookupId(), FsSegments(), FsAbsolutePath();
                    var tree := InodeFsLookupTreeSegments(fs.inodes,fs.namespace,PathSegments(path)).v;
                    C.KernelLookupTreeWellFormed(fs.inodes,fs.namespace,PathSegments(path),tree);
                    reveal InodeTreeWellFormed(),FsIdAt();
    case CwdDirectoryTarget(position) =>
    case CwdEntryTarget(parent,name) =>
  }

  lemma CwdModeContextValidityFields(fs: FileSystem,context: CwdContext,target: CwdTarget,
                                     mode: bv32,now: int)
    requires CwdContextFields(fs,context)
    requires CwdTargetFields(fs,context,target)
    requires !CwdTargetRecordFields(fs,context,target).node.Inaccessible?
    requires !CwdTargetRecordFields(fs,context,target).node.Symlink?
    ensures var key := CwdTargetRecordFields(fs,context,target).hostKey;
            CwdContextFields(ModeChangedFilesystemFields(fs,key,mode,now),
                             context.(topology := ModeChangedTopologyFields(context.topology,key,mode,now),
                             ordinal := context.ordinal+1))
    ensures var key := CwdTargetRecordFields(fs,context,target).hostKey;
            SetFileModeFromCwdTargetContractFields(fs,context,now,
                                                   ModeChangedFilesystemFields(fs,key,mode,now),
                                                   context.(topology := ModeChangedTopologyFields(context.topology,key,mode,now),
                                                   ordinal := context.ordinal+1),Result.Ok(target),mode,true,0)
  {
    hide *;
    CwdTargetRecordIsObservedFields(fs,context,target);
    var record := CwdTargetRecordFields(fs,context,target);
    var key := record.hostKey;
    assert context.topology.objects[key] == record;
    assert LiveDirectoryTopologyFields(fs,context.topology) by { reveal CwdContextFields(); }
    ModeChangedTopologyValid(fs,context.topology,key,mode,now);
    var afterFs := ModeChangedFilesystemFields(fs,key,mode,now);
    var after := context.(topology := ModeChangedTopologyFields(context.topology,key,mode,now),
    ordinal := context.ordinal+1);
    assert after.topology.nodes.Keys == context.topology.nodes.Keys by {
      reveal ModeChangedTopologyFields();
    }
    assert LiveDirectoryCapabilitiesFields(after.topology,after.capabilities) by {
      reveal LiveDirectoryCapabilitiesFields(),CwdContextFields();
    }
    assert CwdContextFields(afterFs,after) by { reveal CwdContextFields(); }
    assert CwdResolvedModeCanSucceedFields(fs,context,Result.Ok(target)) by {
      reveal CwdResolvedModeCanSucceedFields();
    }
    assert SetFileModeFromCwdTargetContractFields(fs,context,now,afterFs,after,Result.Ok(target),mode,true,0) by {
      reveal SetFileModeFromCwdTargetContractFields();
      assert AppliedModeFields(mode,mode) by { reveal AppliedModeFields(); }
    }
  }

  ghost function DirectoryResourcesAdvanceFields(resources: ValidDirectoryResources):
    (after: ValidDirectoryResources)
    ensures after.legacy == resources.legacy && after.origins == resources.origins
    ensures after.live == resources.live.(ordinal := resources.live.ordinal+1)
  {
    var next := resources.live.(ordinal := resources.live.ordinal+1);
    reveal DirectoryStateFields();
    DirectoryResourcesReplaceLive(resources,next)
  }

  ghost function DirectoryResourcesOpenedFields(fs: FileSystem,
                                                resources: ValidDirectoryResources, target: CwdTarget, handle: int, dots: bool):
    (after: ValidDirectoryResources)
    requires CwdTargetFields(fs,DirectoryResourcesContextViewFields(fs,resources),target)
    requires CwdTargetRecordFields(fs,DirectoryResourcesContextViewFields(fs,resources),target).node.Directory?
    requires handle !in resources.legacy && handle !in resources.live.capabilities
    ensures after.legacy == resources.legacy && after.origins == resources.origins
    ensures after.live.model.observations == resources.live.model.observations
    ensures OpenDirFromCwdTargetContractFields(fs,DirectoryResourcesContextViewFields(fs,resources),
                                               DirectoryResourcesContextViewFields(fs,after),Result.Ok(target),dots,true,handle,0)
  {
    hide *;
    reveal DirectoryStateFields(), DirectoryModelFields(), DirectoryResourcesFields(), Extends();
    var before := DirectoryResourcesContextViewFields(fs,resources);
    var topology := CwdOpenedTopologyFields(fs,before,target);
    var position := CwdOpenedPositionFields(fs,before,target);
    var model := ExtendDirectoryModelFields(resources.live.model,fs,topology);
    var capability := DirectoryCapabilityState(position,DirectoryCapabilityNamesFields(topology,position,dots),
                                               [],fs,topology,dots);
    var capabilities := resources.live.capabilities[handle := capability];
    var state := DirectoryState(model,resources.live.position,capabilities,resources.live.ordinal+1);
    reveal DirectoryStateFields(), DirectoryModelFields(), DirectoryResourcesFields();
    reveal Extends();
    assert resources.live.model.positions == before.topology.nodes.Keys;
    forall item | item in capabilities
      ensures var cap := capabilities[item];
              LiveDirectoryTopologyFields(cap.anchorFs,cap.anchorTopology) &&
              cap.anchorTopology.nodes.Keys <= model.positions &&
              cap.position in model.positions && cap.position in cap.anchorTopology.nodes &&
              cap.remaining <= DirectoryCapabilityNamesFields(cap.anchorTopology,cap.position,cap.includeDots) &&
              |cap.descriptor| <= 1 && (|cap.descriptor| == 1 ==> cap.descriptor[0] >= 0)
    {
      if item == handle {
        assert capabilities[item] == capability;
      } else {
        assert item in resources.live.capabilities;
        assert capabilities[item] == resources.live.capabilities[item];
      }
    }
    forall left,right | left in capabilities && right in capabilities &&
                        |capabilities[left].descriptor| == 1 && capabilities[left].descriptor == capabilities[right].descriptor
      ensures left == right
    {
      assert left != handle && right != handle;
      assert left in resources.live.capabilities && right in resources.live.capabilities;
    }
    assert DirectoryStateFields(state);
    var after := DirectoryResourcesReplaceLive(resources,state);
    var afterContext := DirectoryResourcesContextViewFields(fs,after);
    assert afterContext == before.(topology := topology,ordinal := before.ordinal+1,
                           capabilities := before.capabilities[handle := capability]);
    reveal OpenDirFromCwdTargetContractFields();
    after
  }

  ghost function DirectoryResourcesModeFields(fs: FileSystem,
                                              resources: ValidDirectoryResources, target: CwdTarget, mode: bv32, now: int):
    (after: ValidDirectoryResources)
    requires CwdTargetFields(fs,DirectoryResourcesContextViewFields(fs,resources),target)
    requires !CwdTargetRecordFields(fs,DirectoryResourcesContextViewFields(fs,resources),target).node.Inaccessible?
    requires !CwdTargetRecordFields(fs,DirectoryResourcesContextViewFields(fs,resources),target).node.Symlink?
    ensures after.legacy == resources.legacy && after.origins == resources.origins
    ensures after.live.model.observations == resources.live.model.observations
    ensures var before := DirectoryResourcesContextViewFields(fs,resources);
            var key := CwdTargetRecordFields(fs,before,target).hostKey;
            var afterFs := ModeChangedFilesystemFields(fs,key,mode,now);
            SetFileModeFromCwdTargetContractFields(fs,before,now,afterFs,
                                                   DirectoryResourcesContextViewFields(afterFs,after),Result.Ok(target),mode,true,0)
  {
    hide *;
    var before := DirectoryResourcesContextViewFields(fs,resources);
    var key := CwdTargetRecordFields(fs,before,target).hostKey;
    CwdModeContextValidityFields(fs,before,target,mode,now);
    var afterFs := ModeChangedFilesystemFields(fs,key,mode,now);
    var topology := ModeChangedTopologyFields(before.topology,key,mode,now);
    assert topology.nodes.Keys == resources.live.model.positions by {
      reveal ModeChangedTopologyFields(), DirectoryStateFields(), DirectoryModelFields();
    }
    assert LiveDirectoryTopologyFields(afterFs,topology) by {
      reveal CwdContextFields();
    }
    var next := DirectoryStateAtSnapshotFields(resources.live,afterFs,topology);
    reveal DirectoryResourcesFields();
    var changed := DirectoryResourcesReplaceLive(resources,next);
    var after := DirectoryResourcesAdvanceFields(changed);
    var afterContext := DirectoryResourcesContextViewFields(afterFs,after);
    assert afterContext == before.(topology := topology,ordinal := before.ordinal+1);
    after
  }
}
