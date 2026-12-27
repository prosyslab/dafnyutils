include "../../../bench/core/IO.dfy"

// Negative guard. Two observations of the clock or of a device may differ, and
// may also be equal: no GUARD declaration may become provable.
module TwoObservationsGuard {
  import opened BenchWorld
  import BenchIO

  // GUARD
  method ClockMoves(io: BenchIO.IO)
    modifies io.nowRegion
  {
    var a := io.Now();
    var b := io.Now();
    if a != b { assert false; } // GOAL
  }

  // GUARD
  method DeviceReadsRepeat(io: BenchIO.IO)
    modifies io.stdinRegion
  {
    var a := io.ReadFile("/dev/stdin");
    var b := io.ReadFile("/dev/stdin");
    if a != b { assert false; } // GOAL
  }

  // Both outputs may be one open file, so writing stderr moves stdout's position.
  // GUARD
  method StderrKeepsStdoutPosition(io: BenchIO.IO)
    modifies io.stderrRegion
  {
    var a := io.GetStandardFile(StandardOutput);
    var w := io.WriteStderr(['a']);
    var b := io.GetStandardFile(StandardOutput);
    if a != b { assert false; } // GOAL
  }
}
