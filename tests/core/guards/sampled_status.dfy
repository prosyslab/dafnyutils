include "../../../bench/core/IO.dfy"

// Negative guard. Write-back changes the allocated blocks of a file with no call
// (delayed allocation), and copying a directory up in overlayfs changes its link
// count and size, so two status calls may report different values.
module SampledStatusGuard {
  import opened BenchWorld
  import BenchIO

  // GUARD
  method BlocksStayAllocated(io: BenchIO.IO)
    modifies io.statusObservationsRegion
  {
    var a := io.GetFileStatus("/f", false);
    var b := io.GetFileStatus("/f", false);
    if a.Ok? && b.Ok? && a.v.storage.allocatedBlocks != b.v.storage.allocatedBlocks { assert false; } // GOAL
  }

  // GUARD
  method DirectoryLinkCountStays(io: BenchIO.IO)
    modifies io.statusObservationsRegion
  {
    var a := io.GetFileStatus("/", false);
    var b := io.GetFileStatus("/", false);
    if a.Ok? && b.Ok? && a.v.kind == DirectoryKind && a.v.linkCount != b.v.linkCount { assert false; } // GOAL
  }

  // GUARD
  method DirectorySizeStays(io: BenchIO.IO)
    modifies io.statusObservationsRegion
  {
    var a := io.GetFileStatus("/", false);
    var b := io.GetFileStatus("/", false);
    if a.Ok? && b.Ok? && a.v.kind == DirectoryKind && a.v.storage.size != b.v.storage.size { assert false; } // GOAL
  }
}
