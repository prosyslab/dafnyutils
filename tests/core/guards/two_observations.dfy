include "../../../bench/core/IO.dfy"

// Negative guard. Two observations of the clock or of a device may differ, and
// may also be equal: no GUARD declaration may become provable.
module TwoObservationsGuard {
  import opened BenchWorld
  import BenchIO

  // GUARD
  method ClockMoves(io: BenchIO.IO)
    modifies io.nowRegion
    decreases *
  {
    var a := io.Now();
    var b := io.Now();
    while b == a decreases * { b := io.Now(); }
    assert false;
  }

  // GUARD
  method DeviceReadsRepeat(io: BenchIO.IO)
    modifies io.stdinRegion
  {
    var a := io.ReadFile("/dev/stdin");
    var b := io.ReadFile("/dev/stdin");
    if a != b { assert false; }
  }
}
