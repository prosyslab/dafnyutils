include "../../../bench/core/IO.dfy"

// Negative guard: `cd w; rmdir ../w ../v`. Linux removes both, so no proof may
// show that the second removal, or any ".." operand, cannot succeed.
module RemovedDirectoryGuard {
  import opened BenchWorld
  import BenchIO
  import C = IOContract

  // The working directory has no name after the removal of "../w". The second
  // operand may still resolve.
  // GUARD
  lemma SiblingOfRemovedDirectory(fs: FileSystem)
    requires fs.cwd == ""
    ensures C.ResolveDirectoryCreationPathFields(fs, "../v").Err? // GOAL
  {}

  // GUARD
  method ParentOfRemovedDirectoryNeverExists(io: BenchIO.IO) returns (b: bool)
    requires io.fs().cwd == ""
    ensures b ==> false // GOAL
  {
    reveal C.ValidFilesystemObservation, C.FilesystemRequestCanSucceedFields, C.NativeRequestCanSucceedFields, C.ValidStreamObservation;
    var r := io.PathExists("..", false);
    b := r.Ok?;
  }
}
