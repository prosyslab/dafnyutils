include "../../../bench/core/IO.dfy"

// Negative guard. A merged overlayfs directory keeps the link count 1 when a
// directory moves into it, so no count may follow from the rename alone.
module RenameLinksGuard {
  import opened BenchWorld
  import C = IOContract

  function Count(f: InodeFileSystemData, id: InodeId): nat
    requires id in f.inodes
  {
    match f.inodes[id].links
    case LinkCountKnown(n) => n
    case LinkCountUnknown => 0
  }

  // GUARD
  lemma ParentGainsOneLink(fs: FileSystem, s: Path, t: Path, now: int, a: StorageInfo, b: StorageInfo,
                           sourceLinks: LinkCountObservation, targetLinks: LinkCountObservation,
                           fs2: InodeFileSystemData)
    requires FsContainsPath(fs, s) && FsNodeAt(fs, s).Directory? && !FsContainsPath(fs, t)
    requires FsContainsPath(fs, ParentPath(s)) && FsContainsPath(fs, ParentPath(t))
    requires FsIdAt(fs, ParentPath(s)) != FsIdAt(fs, ParentPath(t))
    requires fs2 == C.RenameFsWithMetadataFields(fs, s, t, now, a, b, sourceLinks, targetLinks)
    requires C.RenameFs(fs, s, t).inodes == fs.inodes
    requires fs2.inodes.Keys == fs.inodes.Keys
    ensures FsIdAt(fs, ParentPath(t)) in fs2.inodes &&
            Count(fs2, FsIdAt(fs, ParentPath(t))) == Count(fs, FsIdAt(fs, ParentPath(t))) + 1 // GOAL
  {
    hide C.RenameFs, ValidInodeFileSystemData;
    var id := FsIdAt(fs, ParentPath(t));
    assert id in fs.inodes && fs.inodes[id].links.LinkCountKnown? by { reveal ValidInodeFileSystemData(); }
    assert !InodeSameObject(fs, s, t);
  }
}
