include "../../../bench/core/IO.dfy"

// Negative guard. A file mounted on another name, as a container does with
// /dev/console, has two names and one link, and readdir reports the type of the
// entry below the mount.
module SecondNamesGuard {
  import opened BenchWorld
  import C = IOContract

  // GUARD
  lemma EntryKindIsStatusKind(fs: FileSystem, parent: Path, name: string, kind: DirectoryEntryKind)
    requires C.DirectoryEntryKindMatchesFilesystemFields(fs, parent, name, kind)
    requires kind != UnknownDirentKind
    ensures kind == C.DirectoryEntryKindForFileKind(fs.inodes[FsIdAt(fs, AppendPath(parent, name))].kind) // GOAL
  {}

  // GUARD
  lemma FileNamesWithinLinkCount(fs: FileSystem, id: InodeId)
    requires id in fs.inodes && !fs.inodes[id].node.Directory?
    ensures fs.inodes[id].links.LinkCountKnown? &&
            InodeNamespaceRefCount(fs.namespace, id) <= fs.inodes[id].links.count // GOAL
  {
    assert ValidInodeFileSystemData(fs);
    reveal ValidInodeFileSystemData(), InodeValidLinkObservations();
  }
}
