include "../../../bench/core/IO.dfy"

// Negative guard. Each of these branches is taken by some native run, so no
// GUARD declaration may become provable.
module RelativePathGuard {
  import opened BenchWorld
  import BenchIO
  import C = IOContract
  import Errno = Errnos

  // GUARD
  method RelativeMissingAbsolutePresent(io: BenchIO.IO)
  {
    reveal C.ValidFilesystemObservation, C.FilesystemRequestCanSucceedFields, C.NativeRequestCanSucceedFields, C.ValidStreamObservation;
    var r1 := io.PathExists("tmp", false);
    var r2 := io.PathExists("/tmp", false);
    if r1.Err? && C.ResultErrno(r1) == Errno.ENOENT && r2.Ok? { assert false; } // GOAL
  }

  // GUARD
  method ParentMissingChildPresent(io: BenchIO.IO)
  {
    reveal C.ValidFilesystemObservation, C.FilesystemRequestCanSucceedFields, C.NativeRequestCanSucceedFields, C.ValidStreamObservation;
    var r1 := io.PathExists("../x", false);
    var r2 := io.PathExists("x", false);
    if r1.Err? && C.ResultErrno(r1) == Errno.ENOENT && r2.Ok? {
      Split();
      assert false; // GOAL
    }
  }

  lemma Split()
    ensures C.RawPathSegmentsFields("../x") == ["..", "x"]
    ensures C.RawPathSegmentsFields("x") == ["x"]
  {
    var s := "../x";
    assert SplitSegments(s, 4, 3) == ["x"] by { assert s[3..4] == "x"; }
    assert SplitSegments(s, 3, 3) == ["x"];
    assert SplitSegments(s, 2, 0) == ["..", "x"] by { assert s[0..2] == ".."; }
    assert SplitSegments(s, 1, 0) == ["..", "x"];
    assert SplitSegments(s, 0, 0) == ["..", "x"];
    var t := "x";
    assert SplitSegments(t, 1, 0) == ["x"] by { assert t[0..1] == "x"; }
    assert SplitSegments(t, 0, 0) == ["x"];
  }

  // GUARD
  method AbsoluteUnchangedAfterCreate(io: BenchIO.IO)
    modifies io.fsRegion
  {
    reveal C.FilesystemRequestCanSucceedFields, C.NativeRequestCanSucceedFields, C.ValidStreamObservation;
    hide ValidInodeFileSystemData, C.ResolveRawSymlinkSegmentsFields, C.ValidFilesystemObservation;
    var r1 := io.PathExists("/w/x", false);
    var r2 := io.CreateDirectory("x", 493);
    var r3 := io.PathExists("/w/x", false);
    if r1.Err? && C.ResultErrno(r1) == Errno.ENOENT && r2.Ok? && r3.Ok? { assert false; } // GOAL
  }

  // GUARD
  method RemovedWorkingDirectory(io: BenchIO.IO)
    requires io.cwd() == "/w"
    modifies io.fsRegion
  {
    reveal C.FilesystemRequestCanSucceedFields, C.NativeRequestCanSucceedFields, C.ValidStreamObservation;
    hide ValidInodeFileSystemData, C.ResolveRawSymlinkSegmentsFields, C.ValidFilesystemObservation;
    var r1 := io.RemoveDirectory("../w");
    var r2 := io.PathExists("x", false);
    if r1.Ok? && r2.Err? && C.ResultErrno(r2) == Errno.ENOENT { assert false; } // GOAL
  }

  // GUARD
  method AfterChangeOfDirectory(io: BenchIO.IO)
    modifies io.directoryStateRegion, io.fsRegion
  {
    reveal C.FilesystemRequestCanSucceedFields, C.NativeRequestCanSucceedFields, C.ValidStreamObservation;
    hide ValidInodeFileSystemData, C.ResolveRawSymlinkSegmentsFields, C.ValidFilesystemObservation;
    var r1 := io.PathExists("x", false);
    var moved := io.ChdirParent();
    var r2 := io.PathExists("x", false);
    if moved.Ok? && r1.Ok? && r2.Err? && C.ResultErrno(r2) == Errno.ENOENT { assert false; } // GOAL
  }
}
