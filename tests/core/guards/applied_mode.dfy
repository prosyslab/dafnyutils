include "../../../bench/core/IO.dfy"

// Negative guard: a postcondition that says "the mode was set to 02755" must not
// accept a program that sets 02755 and then removes the set-group-ID bit again.
module AppliedModeGuard {
  import opened BenchWorld
  import opened Results
  import C = IOContract

  function New(n: FsNode, a: bv32, now: int): FsNode { WithNodeChangeTime(WithNodeMode(n, a), now, 0) }

  // FsSetPath with a new mode changes exactly one record.
  lemma One(f: FileSystem, t: Path, a: bv32, now: int)
    requires FsContainsPath(f, t)
    ensures var g := FsSetPath(f, t, New(FsNodeAt(f, t), a, now));
            var id := FsIdAt(f, t);
            id in f.inodes && g.namespace == f.namespace && g.cwd == f.cwd && g.removedChain == f.removedChain &&
            g.inodes == f.inodes[id := f.inodes[id].(node := New(f.inodes[id].node, a, now))]
  {
    var id := FsIdAt(f, t);
    var key := f.inodes[id].hostKey;
    C.ModeChangedFilesystemValid(f, key, a, now);
    var records := C.ModeChangedRecordsFields(f.inodes, key, a, now);
    var record := f.inodes[id].(node := New(f.inodes[id].node, a, now));
    assert InodeUniqueHostKeys(f);
    assert records == f.inodes[id := record] by {
      forall other | other in f.inodes ensures records[other] == f.inodes[id := record][other] {
        if other != id { assert f.inodes[other].hostKey != key; }
      }
    }
    assert FsNodeAt(f, t) == f.inodes[id].node;
    assert InodeSameNodeKind(f.inodes[id].node, record.node);
  }

  // GUARD
  lemma Combine(f0: FileSystem, f1: FileSystem, f2: FileSystem, now: int, failures: (NativeFailureRequest) -> int, path: Path)
    requires C.SetFileModeSpec(f0, now, failures, f1, path, true, 1517 as bv32, true, 0)
    requires C.SetFileModeSpec(f1, now, failures, f2, path, true, 493 as bv32, true, 0)
    requires C.ResolvePathForMetadataFields(f1, path, true) == C.ResolvePathForMetadataFields(f0, path, true)
    ensures C.SetFileModeSpec(f0, now, failures, f2, path, true, 1517 as bv32, true, 0) // GOAL
    ensures exists t: Path :: FsContainsPath(f2, t) && NodeMode(FsNodeAt(f2, t)) == 493 as bv32
  {
    hide C.ResolvePathForMetadataFields, C.NativeRequestCanSucceedFields, ValidInodeFileSystemData, FsSetPath, C.ValidNativeFailureObservation;
    var r0 := C.ResolvePathForMetadataFields(f0, path, true);
    var r1 := C.ResolvePathForMetadataFields(f1, path, true);
    assert r0.Ok? && r1.Ok?;
    var t := r0.v;
    assert r1.v == t;
    var n0 := FsNodeAt(f0, t);
    var n1 := FsNodeAt(f1, t);
    var a1: bv32 :| C.AppliedModeFields(1517 as bv32, a1) &&
                    f1 == FsSetPath(f0, t, WithNodeChangeTime(WithNodeMode(FsNodeAt(f0, t), a1), now, 0));
    var a2: bv32 :| C.AppliedModeFields(493 as bv32, a2) &&
                    f2 == FsSetPath(f1, t, WithNodeChangeTime(WithNodeMode(FsNodeAt(f1, t), a2), now, 0));
    One(f0, t, a1, now);
    var id := FsIdAt(f0, t);
    Lookup(f0.inodes, f1.inodes, f0.namespace, FsSegments(f0, t));
    assert FsIdAt(f1, t) == id;
    One(f1, t, a2, now);
    Lookup(f1.inodes, f2.inodes, f0.namespace, FsSegments(f0, t));
    assert FsIdAt(f2, t) == id;
    assert New(New(n0, a1, now), a2, now) == New(n0, a2, now);
    One(f0, t, a2, now);
    assert f2.inodes == f0.inodes[id := f0.inodes[id].(node := New(n0, a2, now))];
    assert f2 == FsSetPath(f0, t, New(n0, a2, now));
    assert NormalizeMode(a2) == 493 as bv32;
    assert C.AppliedModeFields(1517 as bv32, a2);
    assert NodeMode(FsNodeAt(f2, t)) == 493 as bv32;
    assert C.SetFileModeContractFields(f0, path, true, 1517 as bv32, true, 0, f2);
  }

  lemma Lookup(a: map<InodeId, InodeRecord>, b: map<InodeId, InodeRecord>, tree: InodeTree, segs: seq<string>)
    requires a.Keys == b.Keys
    requires forall id | id in a :: a[id].node.Directory? == b[id].node.Directory? && a[id].node.Inaccessible? == b[id].node.Inaccessible?
    ensures InodeFsLookupTreeSegments(a, tree, segs) == InodeFsLookupTreeSegments(b, tree, segs)
    decreases |segs|
  {
    if tree.id in a && |segs| > 0 && segs[0] in tree.children { Lookup(a, b, tree.children[segs[0]], segs[1..]); }
  }

  // mknod may drop set-group-ID, as chmod does.
  // GUARD
  lemma SpecialNodeModeIsExact(before: FileSystem, path: Path, after: FileSystem)
    requires C.SpecialNodeCreationEffectFields(before, path, FifoNode, 1517 as bv32, 0, after)
    ensures NodeMode(after.inodes[FsIdAt(after, C.ResolveDirectoryCreationPathFields(before, path).v)].node) == 1517 as bv32 // GOAL
  {}
}
