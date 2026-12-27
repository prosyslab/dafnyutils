include "Algorithm63Spec.dfy"
include "Algorithm63Schema.dfy"
include "../../core/IO.dfy"
module Algorithm63Core {
  import BenchIO
  import BenchWorld
  import Schema = Algorithm63Schema
  import CliSpec = Algorithm63Spec
  import AlgorithmIO

  twostate predicate CoreSummary(raw: Schema.Algorithm63CmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdoutRegion, io.stderrRegion
  {
    if CliSpec.Valid(raw) then
      exists result: int ::
        AnswerSummary(raw.n, raw.k, raw.a, result) && AlgorithmIO.Answered(io, CliSpec.OutputText(result), exit)
    else
      AlgorithmIO.InvalidInput(io, CliSpec.InvalidInputText(), exit)
  }

  method RunCore(raw: Schema.Algorithm63CmdRaw, io: BenchIO.IO) returns (exit: int)
    modifies io.stdoutRegion, io.stderrRegion
    ensures CoreSummary(raw, io, exit)
  {
    if !CliSpec.Valid(raw) {
      var written := io.WriteStderr(CliSpec.InvalidInputText());
      exit := if written.Err? then 1 else 2;
      return;
    }
    var result := Solve(raw.n, raw.k, raw.a);
    var text := CliSpec.OutputText(result);
    var written := io.WriteStdout(text);
    exit := if written.Err? then 1 else 0;
  }

  function {:fuel 100} Range(lo: int, hi: int): seq<int>
    decreases hi - lo
  {
    if lo >= hi then [] else [lo] + Range(lo + 1, hi)
  }

  function {:fuel 100} Fold<T, A>(s: seq<T>, acc: A, f: (A, T) -> A): A
    decreases |s|
  {
    if |s| == 0 then acc else Fold(s[1..], f(acc, s[0]), f)
  }

  function InnerCount(n: int, k: int, a: seq<int>, x: int): int
  {
    Fold(Range(0, n), 0, (accy: int, y: int) =>
           accy + (if 0 <= x && 0 <= y && x + y < n && CliSpec.IsValidSubdeck(a, x, y, k) then 1 else 0))
  }

  function Count(n: int, k: int, a: seq<int>): int
  {
    Fold(Range(0, n), 0, (accx: int, x: int) => accx + InnerCount(n, k, a, x))
  }

  method Solve(n: int, k: int, a: seq<int>) returns (result: int)
    requires 0 <= n
    requires |a| == n
    ensures AnswerSummary(n, k, a, result)
  {
    result := Count(n, k, a);
  }

  ghost predicate AnswerSummary(n: int, k: int, a: seq<int>, result: int)
  {
    0 <= n &&
    |a| == n &&
    result == Count(n, k, a)
  }
}
