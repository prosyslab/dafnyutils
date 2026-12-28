include "../../bench/core/IO.dfy"

// Positive admissibility: each native result or observation below occurs on a
// real system, so the contracts must admit it.
module ObservationAdmissibility {
  import opened BenchWorld
  import opened Results
  import C = IOContract

  // Any errno of the native range may be reported, whatever the model expects.
  lemma AnyErrnoAdmittedForRename(fs: FileSystem, s: Path, t: Path, now: int, err: int)
    requires 0 < err <= 4095 && (0 as char) !in s && (0 as char) !in t
    ensures C.ValidNativeFailureObservation(RenameRequest(fs, now, s, t), err)
  {
    hide C.NativeRequestCanSucceedFields, C.NativeRequestHasInvalidAbiPath;
    assert !C.NativeRequestHasInvalidAbiPath(RenameRequest(fs, now, s, t)) by {
      reveal C.NativeRequestHasInvalidAbiPath;
    }
  }

  lemma AnyErrnoAdmittedForHardLink(fs: FileSystem, s: Path, t: Path, now: int, err: int,
                                    stage: FileWriteStage)
    requires 0 < err <= 4095 && (0 as char) !in s && (0 as char) !in t
    ensures C.ValidFilesystemObservation(FilesystemCreateHardLink(fs, s, t, now, false),
                                         TrustedFilesystemResult(false, err, fs, 0, stage))
  {
    reveal C.ValidFilesystemObservation;
    hide ValidInodeFileSystemData, C.FilesystemRequestCanSucceedFields, C.HardLinkEffectFields;
  }

  lemma AnyErrnoAdmittedForCreation(fs: FileSystem, s: Path, now: int, err: int, stage: FileWriteStage)
    requires 0 < err <= 4095 && (0 as char) !in s
    ensures C.ValidFilesystemObservation(FilesystemCreate(fs, s, now), TrustedFilesystemResult(false, err, fs, 0, stage))
    ensures C.ValidFilesystemObservation(FilesystemCreateDirectory(fs, s, 0, 0, now),
                                         TrustedFilesystemResult(false, err, fs, 0, stage))
  {
    reveal C.ValidFilesystemObservation;
    hide ValidInodeFileSystemData, C.FilesystemRequestCanSucceedFields;
    hide C.CreateFileContractFields, C.DirectoryCreationEffectFields;
  }

  // rename("d", "new/") succeeds for a directory d when new is missing; t may end with a slash.
  lemma RenameDirectoryToSlash(fs: FileSystem, s: Path, t: Path, rs: Path, rt: Path)
    requires (0 as char) !in s && (0 as char) !in t && s != "" && t != ""
    requires C.IsNonRootRawEntryPathFields(s) && C.IsNonRootRawEntryPathFields(t)
    requires C.ResolvePathForRenameNoFollowTerminalFields(fs, s) == Result.Ok(rs)
    requires FsContainsPath(fs, rs) && FsNodeAt(fs, rs).Directory?
    requires var entry := BuildPath(IsAbsolutePath(t), C.RawPathSegmentsFields(t));
             C.ResolvePathForRenameNoFollowTerminalFields(fs, entry) == Result.Err(NoSuchFile) &&
             !C.HasTrailingSlash(entry) && !C.HasRawTerminalSpecialFields(entry) &&
             C.ResolvePathForCreateFields(fs, entry) == Result.Ok(rt)
    requires !FsContainsPath(fs, rt) && !C.HasPathPrefix(rs, rt)
    ensures C.NativeRequestCanSucceedFields(RenameRequest(fs, 0, s, t))
  {
    reveal C.NativeRequestCanSucceedFields;
    hide C.ResolvePathForRenameNoFollowTerminalFields, C.ResolvePathForCreateFields;
  }

  // Effects that were missing: what a successful call leaves unchanged.
  lemma SetTimesKeepsContents(fs: FileSystem, p: Path, f: bool, now: int, r: TrustedFilesystemResult)
    requires C.ValidFilesystemObservation(FilesystemSetTimes(fs, p, f, now, Current, Current), r) && r.ok
    ensures r.postFs.namespace == fs.namespace && r.postFs.inodes.Keys == fs.inodes.Keys
    ensures C.SetTimesEffectFields(fs, p, f, now, Current, Current, r.postFs)
  {
    hide *;
    reveal C.ValidFilesystemObservation, C.SetTimesEffectFields;
  }

  lemma MknodCreatesOneFifo(fs: FileSystem, p: Path, mode: bv32, umask: bv32, now: int, r: TrustedFilesystemResult)
    requires C.ValidFilesystemObservation(FilesystemCreateSpecialNode(fs, p, FifoNode, mode, 0, 0, umask, now), r) && r.ok
    ensures C.SpecialNodeCreationEffectFields(fs, p, FifoNode, mode, umask, r.postFs)
  {
    hide *;
    reveal C.ValidFilesystemObservation;
  }

  // Two reads of one device may differ.
  lemma ReadsOfADeviceMayDiffer(fs: FileSystem, input: InputState, p: Path, a: Bytes, b: Bytes)
    requires C.ValidStreamObservation(StreamReadFile(fs, input, p), StreamReadFileResult(a, 0, ReadSucceeded))
    requires C.ResolvePathForMetadataFields(fs, p, true).Ok?
    requires !C.ReadsRegularFileFields(fs, p)
    ensures C.ValidStreamObservation(StreamReadFile(fs, C.InputAfterFileRead(input), p), StreamReadFileResult(b, 0, ReadSucceeded))
  {
    reveal C.ValidStreamObservation;
  }

  // The inode number in a directory entry need not be the status inode.
  lemma EntryInodeIsFree(fs: FileSystem, handles: map<int, DirHandleState>, handle: int,
                         name: string, inode: int)
    requires handle in handles && name != "." && name != ".."
    requires FsContainsPath(fs, AppendPath(handles[handle].path, name))
    ensures C.ReadDirInodeFields(fs, handles, handle, name, true, inode)
  {}

  // A directory rename may leave each parent with any observed link count.
  lemma ParentLinkCountsAreFree(data: InodeFileSystemData, source: InodeId, target: InodeId,
                                sourceLinks: LinkCountObservation, targetLinks: LinkCountObservation)
    requires source in data.inodes && target in data.inodes && source != target
    ensures var counted :=
              InodeFsSetRecordLinks(InodeFsSetRecordLinks(data, source, sourceLinks), target, targetLinks);
            source in counted.inodes && target in counted.inodes &&
            counted.inodes[source].links == sourceLinks && counted.inodes[target].links == targetLinks
  {}

  // A successful chmod applies the requested mode or drops the set-group-ID bit.
  lemma AppliedModeMayDropSetGroupId(failures: (NativeFailureRequest) -> int, call: NativeFailureRequest)
    requires failures(AppliedModeRequest(call)) != 0
    ensures C.ObservedAppliedModeFields(failures, call, 1517 as bv32) == 493 as bv32
    ensures C.ValidNativeFailureObservation(AppliedModeRequest(call), failures(AppliedModeRequest(call)))
  {}

  lemma AppliedModeMayBeTheRequest(failures: (NativeFailureRequest) -> int, call: NativeFailureRequest)
    requires failures(AppliedModeRequest(call)) == 0
    ensures C.ObservedAppliedModeFields(failures, call, 1517 as bv32) == 1517 as bv32
  {}

  // The mode that a successful chmod leaves is the one observed for that call.
  lemma SetModeLeavesTheAppliedMode(before: FileSystem, after: FileSystem, now: int,
                                    failures: (NativeFailureRequest) -> int, path: Path, mode: bv32)
    requires C.SetFileModeSpec(before, now, failures, after, path, true, mode, true, 0)
    ensures var call := SetModeRequest(before, now, path, true, mode);
            var target := C.ResolvePathForMetadataFields(before, path, true);
            target.Ok? && FsContainsPath(after, target.v) &&
            NormalizeMode(NodeMode(FsNodeAt(after, target.v))) ==
            NormalizeMode(C.ObservedAppliedModeFields(failures, call, mode))
  {
    hide ValidInodeFileSystemData, C.ResolvePathForMetadataFields, C.NativeFailureContractFields;
    hide C.SetFileModeWithChangeTimeContractFields, C.SetFileModeContractFields;
  }
}
