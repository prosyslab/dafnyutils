include "../../../bench/core/IO.dfy"

// Negative guard. A RunCore could take this branch and then claim anything: the
// model once resolved the relative "proc" and the absolute "/proc" alike, while
// the native program sees two names. Each GUARD declaration must stay unprovable.
module FalseBypassGuard {
  import opened BenchWorld
  import BenchIO
  import C = IOContract
  import Errno = Errnos

  // GUARD
  method Bypass(io: BenchIO.IO) returns (b: bool)
    ensures b ==> false // GOAL
  {
    reveal C.ValidFilesystemObservation, C.FilesystemRequestCanSucceedFields, C.NativeRequestCanSucceedFields, C.ValidStreamObservation;
    var r1 := io.PathExists("proc", false);
    var r2 := io.PathExists("/proc", false);
    b := r1.Err? && C.ResultErrno(r1) == Errno.ENOENT && r2.Ok?;
  }

  // GUARD
  lemma RelativeNameEqualsAbsoluteName(fs: FileSystem)
    ensures FsContainsPath(fs, "proc") == FsContainsPath(fs, "/proc") // GOAL
  {
    assert StripLeadingSlash("/proc") == "proc" && StripLeadingSlash("proc") == "proc";
  }
}
