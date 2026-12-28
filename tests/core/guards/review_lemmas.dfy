include "../../../bench/core/IO.dfy"

// Negative guard: statements of the specification review that the contracts once
// entailed and native runs contradict. No GUARD declaration may become provable.
module ReviewLemmaGuard {
  import opened BenchWorld
  import opened Results
  import C = IOContract
  import Errno = Errnos

  // GUARD
  lemma SetTimesAnyFs(fs: FileSystem, any: FileSystem, p: Path, f: bool, now: int)
    requires (0 as char) !in p && C.ResolvePathForMetadataFields(fs, p, f).Ok?
    ensures C.ValidFilesystemObservation(FilesystemSetTimes(fs, p, f, now, Current, Current), // GOAL
                                         TrustedFilesystemResult(true, 0, any, 0, WriteOpenFailed))
  {
    reveal C.ValidFilesystemObservation;
    hide ValidInodeFileSystemData, C.ResolveRawSymlinkSegmentsFields, C.ResolvePathForMetadataFields;
  }

  // GUARD
  lemma MknodAnyFs(fs: FileSystem, any: FileSystem, p: Path, now: int, t: Path)
    requires (0 as char) !in p && p != "" && !C.HasTrailingSlash(p)
    requires C.ResolveDirectoryCreationPathFields(fs, p) == Result.Ok(t) && !FsContainsPath(fs, t)
    ensures C.ValidFilesystemObservation(FilesystemCreateSpecialNode(fs, p, FifoNode, 420 as bv32, 0, 0, 18 as bv32, now), // GOAL
                                         TrustedFilesystemResult(true, 0, any, 0, WriteOpenFailed))
  {
    reveal C.ValidFilesystemObservation;
    hide ValidInodeFileSystemData, C.ResolveRawSymlinkSegmentsFields, C.ResolvePathForMetadataFields;
  }

  // GUARD
  lemma LinkLongName(fs: FileSystem, s: Path, t: Path, rs: Path, rt: Path)
    requires (0 as char) !in s && (0 as char) !in t && t != ""
    requires C.ResolvePathForMetadataFields(fs, s, false) == Result.Ok(rs) && !FsNodeAt(fs, rs).Directory?
    requires C.ResolvePathForCreateNoFollowTerminalFields(fs, t) == Result.Ok(rt) && !FsContainsPath(fs, rt)
    ensures !C.FilesystemFailureErrnoFields(FilesystemCreateHardLink(fs, s, t, 0, false), Errno.ENAMETOOLONG) // GOAL
  {}

  // GUARD
  lemma RenameLongName(fs: FileSystem, s: Path, t: Path, rs: Path)
    requires (0 as char) !in s && (0 as char) !in t && s != "" && t != ""
    requires C.IsNonRootRawEntryPathFields(s) && C.IsNonRootRawEntryPathFields(t)
    requires C.ResolvePathForRenameNoFollowTerminalFields(fs, s) == Result.Ok(rs)
    ensures !C.ValidNativeFailureObservation(RenameRequest(fs, 0, s, t), Errno.ENAMETOOLONG) // GOAL
  {}

  // GUARD
  lemma RenameSlashErrno(fs: FileSystem, s: Path, rs: Path)
    requires (0 as char) !in s && s != "" && C.IsNonRootRawEntryPathFields(s)
    requires C.ResolvePathForRenameNoFollowTerminalFields(fs, s) == Result.Ok(rs)
    requires C.ResolvePathForRenameNoFollowTerminalFields(fs, "new/") == Result.Err(NoSuchFile)
    ensures !C.ValidNativeFailureObservation(RenameRequest(fs, 0, s, "new/"), Errno.ENOTDIR) // GOAL
  {
    assert C.HasTrailingSlash("new/");
  }

  // GUARD
  lemma RenameSlashSuccess(fs: FileSystem, s: Path, rs: Path)
    requires (0 as char) !in s && s != "" && C.IsNonRootRawEntryPathFields(s)
    requires C.ResolvePathForRenameNoFollowTerminalFields(fs, s) == Result.Ok(rs)
    requires C.ResolvePathForRenameNoFollowTerminalFields(fs, "new/") == Result.Err(NoSuchFile)
    ensures !C.NativeRequestCanSucceedFields(RenameRequest(fs, 0, s, "new/")) // GOAL
  {
    reveal C.NativeRequestCanSucceedFields;
    assert C.HasTrailingSlash("new/");
  }

  // GUARD
  lemma CreateErrnos(fs: FileSystem, p: Path, now: int)
    requires C.CreateFileFailureErrFields(fs, p) == 0
    requires (0 as char) !in p
    ensures !C.FilesystemFailureErrnoFields(FilesystemCreate(fs, p, now), 6)  // ENXIO // GOAL
    ensures !C.FilesystemFailureErrnoFields(FilesystemCreate(fs, p, now), Errno.EISDIR)
  {}

  // GUARD
  lemma WriteErrnos(fs: FileSystem, p: Path)
    requires C.WriteFileFailureErrFields(fs, p) == 0
    requires (0 as char) !in p
    ensures !C.PathFailureErrnoFields(p, 26)  // ETXTBSY // GOAL
  {}

  // GUARD
  lemma CreateSlash(fs: FileSystem, now: int)
    requires C.ResolvePathForCreateFields(fs, "new/") == Result.Err(NoSuchFile)
    ensures !C.FilesystemFailureErrnoFields(FilesystemCreate(fs, "new/", now), Errno.EISDIR) // GOAL
  {}
}
