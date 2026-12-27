include "../../bench/core/IOContract.dfy"

// The two outcomes that once proved false both hold in one valid file system,
// so no correct contract can exclude either of them.
module RelativePathWitness {
  import opened BenchWorld
  import C = IOContract

  function Record(key: int): InodeRecord {
    var node := FsNode.Directory(493 as bv32, DEFAULT_FILE_TIMES, map[]);
    InodeRecord(HostInodeKey(0, key), node, LinkCountKnown(2), DEFAULT_OWNERSHIP,
                DefaultStorageInfo(node), DirectoryKind)
  }

  function Leaf(id: nat): InodeTree { InodeTreeNode(InodeId(id), map[]) }

  function Tree(): InodeTree { InodeTreeNode(InodeId(0), map["w" := Leaf(1), "proc" := Leaf(2)]) }

  function Sample(): InodeFileSystemData {
    InodeFileSystemData(Tree(), map[InodeId(0) := Record(0), InodeId(1) := Record(1), InodeId(2) := Record(2)], "/w",
                        RemovedDirectoryChain("", 0))
  }

  lemma Split(s: string, i: nat, start: nat)
    requires start < |s| && start <= i <= |s| && forall k | start <= k < |s| :: s[k] != '/'
    ensures SplitSegments(s, i, start) == [s[start..]]
    decreases |s| - i
  {
    if i < |s| { Split(s, i + 1, start); } else { assert s[start..i] == s[start..]; }
  }

  lemma One(name: string)
    requires InodeChildNameValid(name)
    ensures PathSegments("/" + name) == [name]
  {
    assert StripLeadingSlash("/" + name) == name;
    Split(name, 0, 0);
    assert name[0..] == name;
    assert NormalizeSegments([name], 1, [name]) == [name];
    assert [] + [name] == [name];
  }

  lemma Two()
    ensures PathSegments("/w/proc") == ["w", "proc"]
  {
    var both := "w/proc";
    assert StripLeadingSlash("/w/proc") == both;
    Split(both, 2, 2);
    assert both[2..] == "proc";
    assert both[0..1] == "w";
    assert SplitSegments(both, 1, 0) == ["w"] + SplitSegments(both, 2, 2);
    assert SplitSegments(both, 0, 0) == ["w", "proc"];
    assert NormalizeSegments(["w", "proc"], 2, ["w", "proc"]) == ["w", "proc"];
    assert ["w"] + ["proc"] == ["w", "proc"];
    assert NormalizeSegments(["w", "proc"], 1, ["w"]) == ["w", "proc"];
    assert [] + ["w"] == ["w"];
  }

  lemma Counts(id: InodeId)
    requires id in Sample().inodes
    ensures InodeNamespaceRefCount(Tree(), id) == 1
  {
    assert InodeNamespaceIdPaths(Leaf(1), id) == if id == InodeId(1) then {[]} else {};
    assert InodeNamespaceIdPaths(Leaf(2), id) == if id == InodeId(2) then {[]} else {};
    var expected := if id == InodeId(0) then {[]} else if id == InodeId(1) then {["w"]} else {["proc"]};
    assert ["w"] + [] == ["w"] && ["proc"] + [] == ["proc"];
    assert Tree().children["w"] == Leaf(1) && Tree().children["proc"] == Leaf(2);
    assert InodeNamespaceIdPaths(Tree(), id) == expected;
    assert |expected| == 1;
  }

  lemma RecordFields(key: int)
    ensures InodeStorageConsistent(Record(key)) && InodeKindConsistent(Record(key))
    ensures Record(key).links == LinkCountKnown(2) && Record(key).node.Directory?
  {
  }

  lemma Ids()
    ensures InodeNamespaceIds(Tree()) == {InodeId(0), InodeId(1), InodeId(2)}
  {
    assert InodeNamespaceIds(Leaf(1)) == {InodeId(1)};
    assert InodeNamespaceIds(Leaf(2)) == {InodeId(2)};
    assert Tree().children["w"] == Leaf(1) && Tree().children["proc"] == Leaf(2);
  }

  lemma Shape()
    ensures InodeTreeWellFormed(Tree(), Sample().inodes)
  {
    assert InodeTreeWellFormed(Leaf(1), Sample().inodes);
    assert InodeTreeWellFormed(Leaf(2), Sample().inodes);
    assert Tree().children.Keys == {"w", "proc"};
  }

  lemma Lookups()
    ensures var data := Sample();
            InodeFsLookupTreeSegments(data.inodes, Tree(), ["w"]) == C.Result.Ok(Leaf(1)) &&
            InodeFsLookupTreeSegments(data.inodes, Tree(), ["proc"]) == C.Result.Ok(Leaf(2)) &&
            InodeFsLookupTreeSegments(data.inodes, Tree(), ["w", "proc"]).Err?
  {
    var data := Sample();
    assert Tree().children["w"] == Leaf(1) && Tree().children["proc"] == Leaf(2);
    assert ["w"][1..] == [] && ["proc"][1..] == [] && ["w", "proc"][1..] == ["proc"];
    assert InodeFsLookupTreeSegments(data.inodes, Leaf(1), []) == C.Result.Ok(Leaf(1));
    assert InodeFsLookupTreeSegments(data.inodes, Leaf(2), []) == C.Result.Ok(Leaf(2));
    assert InodeFsLookupTreeSegments(data.inodes, Leaf(1), ["proc"]).Err?;
  }

  lemma SampleValid()
    ensures ValidInodeFileSystemData(Sample())
  {
    Ids(); Shape(); Lookups(); One("w");
    forall id | id in Sample().inodes ensures InodeNamespaceRefCount(Tree(), id) == 1 { Counts(id); }
    RecordFields(0); RecordFields(1); RecordFields(2);
    assert "/" + "w" == "/w";
    assert WorkingDirectoryValid(Sample()) by { reveal WorkingDirectoryValid(); assert NormalizePath("/w") == "/w"; }
    hide InodeTreeWellFormed, InodeNamespaceRefCount, InodeNamespaceIds, InodeStorageConsistent, InodeKindConsistent, WorkingDirectoryValid, Record;
    assert InodeNamespaceWellFormed(Sample());
    assert InodeValidLinkObservations(Sample());
    assert InodeUniqueHostKeys(Sample()) by { reveal Record; }
  }

  lemma BothOutcomesAreReachable()
    ensures ValidInodeFileSystemData(Sample())
    ensures FsContainsPath(Sample(), "/proc") && !FsContainsPath(Sample(), "proc")
  {
    SampleValid(); Lookups(); One("proc"); Two();
    assert "/" + "proc" == "/proc";
    hide ValidInodeFileSystemData;
    assert FsSegments(Sample(), "/proc") == ["proc"];
    assert FsAbsolutePath(Sample(), "proc") == "/w/proc";
    assert FsSegments(Sample(), "proc") == ["w", "proc"];
    hide InodeFsLookupTreeSegments, PathSegments;
  }
}
