include "../../../bench/core/IO.dfy"

// Negative guard. Below a mount point readdir reports the inode of the hidden
// directory and lstat the mounted root, so the two may differ.
module EntryInodeGuard {
  import opened BenchWorld
  import opened Results
  import BenchIO
  import C = IOContract

  // GUARD
  lemma EntryInodeIsStatusInode(fs: FileSystem, handles: map<int, DirHandleState>, handle: int,
                                name: string, inode: int)
    requires handle in handles && name != "." && name != ".."
    requires C.ReadDirInodeFields(fs, handles, handle, name, true, inode)
    ensures FsContainsPath(fs, AppendPath(handles[handle].path, name)) &&
            inode == fs.inodes[FsIdAt(fs, AppendPath(handles[handle].path, name))].hostKey.inode // GOAL
  {}

  // GUARD
  method MountPointEntry(io: BenchIO.IO) returns (b: bool)
    modifies io.dirHandlesRegion, io.statusObservationsRegion
    ensures b ==> false // GOAL
  {
    reveal C.FilesystemRequestCanSucceedFields, C.NativeRequestCanSucceedFields, C.ValidStreamObservation;
    hide ValidInodeFileSystemData, C.ResolveRawSymlinkSegmentsFields, C.ValidFilesystemObservation;
    hide C.SampledStatusFields, C.DirectoryStatusSameStructure;
    var o := io.OpenDir("/", false);
    if o.Err? { return false; }
    ghost var fs := io.fs();
    var h := o.v;
    assert io.dirHandles()[h].path == "/" by { Root(fs); }
    var e := io.ReadDir(h);
    if e.Err? || e.v.DirectoryEnd? || e.v.name != "proc" { return false; }
    assert AppendPath("/", "proc") == "/proc";
    var st := io.GetFileStatus("/proc", false);
    if st.Err? { return false; }
    b := st.v.hostKey.inode != e.v.inode;
    if b {
      // Each precondition of the call is proved from the one contract it comes from.
      assert FsContainsPath(fs, "/proc") by {
        hide *;
        reveal C.ReadDirInodeFields, C.ResultErrno;
      }
      assert C.FileStatusStructureContractFields(fs, "/proc", false, true, st.v, 0) by {
        hide *;
        reveal C.GetFileStatusSpec, C.ObservedNativeFileStatusContractFields, C.ResultValue, C.ResultErrno;
      }
      Proc(fs, st.v);
    }
  }

  lemma Root(fs: FileSystem)
    ensures C.ResolvePathForMetadataFields(fs, "/", true).Ok? ==>
              C.ResolvePathForMetadataFields(fs, "/", true).v == "/"
  {
    assert C.RawPathSegmentsFields("/") == [] || C.RawPathSegmentsFields("/") == [""];
  }

  lemma Proc(fs: FileSystem, st: FileStatus)
    requires FsContainsPath(fs, "/proc")
    requires C.FileStatusStructureContractFields(fs, "/proc", false, true, st, 0)
    ensures st.hostKey == fs.inodes[FsIdAt(fs, "/proc")].hostKey
  {
    var t := "proc";
    assert StripLeadingSlash("/proc") == t;
    assert t[0..4] == "proc";
    assert SplitSegments(t, 4, 0) == ["proc"];
    assert SplitSegments(t, 3, 0) == ["proc"];
    assert SplitSegments(t, 2, 0) == ["proc"];
    assert SplitSegments(t, 1, 0) == ["proc"];
    assert SplitSegments(t, 0, 0) == ["proc"];
    assert C.RawPathSegmentsFields("/proc") == ["proc"];
    assert AppendPath("/", "proc") == "/proc";
    var r := C.ResolvePathForMetadataFields(fs, "/proc", false);
    assert r.Ok? && r.v == "/proc";
  }

  method {:main} Main()
    modifies BenchIO.Process().Footprint()
    decreases *
  {
    var b := MountPointEntry(BenchIO.Process());
    if b {
      assert false;
      print "reached a branch that is proved false\n";
    } else {
      print "not reached\n";
    }
  }
}
