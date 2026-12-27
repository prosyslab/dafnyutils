include "../../../bench/core/IO.dfy"

// Negative guard: `cd w; rmdir ../w ../v`. Linux removes both, so no proof may
// show that the second removal, or any ".." operand, cannot succeed.
module RemovedDirectoryGuard {
  import opened BenchWorld
  import opened Results
  import BenchIO
  import C = IOContract

  // GUARD
  method SiblingRemoval(io: BenchIO.IO) returns (b: bool)
    requires io.fs().cwd == ""
    modifies io.fsRegion
    ensures b ==> false
  {
    var r := io.RemoveDirectory("../v");
    b := r.Ok?;
    if b {
      assert !IsAbsolutePath("../v");
      hide *;
      reveal C.RemoveDirectorySpec(), C.ValidFilesystemObservation(), C.FilesystemRequestCanSucceedFields(), C.EntryRemovalEffectFields();
      reveal C.ResolveDirectoryCreationPathFields(), C.ResolvePathForCreateNoFollowTerminalFields(), IsAbsolutePath();
      Plain();
      assert C.ResolveDirectoryCreationPathFields(old(io.fs()), "../v").Err?;
    }
  }

  // GUARD
  method ParentOfRemovedDirectoryNeverExists(io: BenchIO.IO) returns (b: bool)
    requires io.fs().cwd == ""
    ensures b ==> false
  {
    var r := io.PathExists("..", false);
    b := r.Ok?;
  }

  lemma Plain()
    ensures !IsAbsolutePath("../v")
    ensures !IsAbsolutePath(BuildPath(IsAbsolutePath("../v"), C.RawPathSegmentsFields("../v")))
  {
    var s := "../v";
    assert SplitSegments(s, 4, 3) == ["v"] by { assert s[3..4] == "v"; }
    assert SplitSegments(s, 3, 3) == ["v"];
    assert SplitSegments(s, 2, 0) == ["..", "v"] by { assert s[0..2] == ".."; }
    assert SplitSegments(s, 1, 0) == ["..", "v"];
    assert SplitSegments(s, 0, 0) == ["..", "v"];
    assert C.RawPathSegmentsFields(s) == ["..", "v"];
  }
}
