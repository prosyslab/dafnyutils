include "Algorithm75Schema.dfy"
include "../../core/AlgorithmIO.dfy"
include "../../core/Decimal.dfy"
include "../../core/Utf8.dfy"

module Algorithm75Spec
{
  import BenchIO
  import BenchWorld
  import Utf8 = Utf8Semantics
  import AlgorithmIO
  import Decimal
  import Schema = Algorithm75Schema

  predicate Valid(raw: Schema.Algorithm75CmdRaw)
  {
    raw.parsed && ValidGrid(raw.n, raw.m, raw.grid)
  }

  function InvalidInputText(): BenchWorld.Bytes { "algorithm75: invalid input\n" }

  function OutputText(out_status: string, out_x: int, out_y: int): BenchWorld.Bytes
  {
    var cell := Decimal.IntText(out_x) + " " + Decimal.IntText(out_y) + "\n";
    Utf8.Encode(out_status + "\n" + (if out_status == PositiveResult() then cell else ""))
  }

  twostate predicate Spec(raw: Schema.Algorithm75CmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdoutRegion, io.stderrRegion
  {
    if Valid(raw) then
      exists out_status: string, out_x: int, out_y: int ::
        Answer(raw.n, raw.m, raw.grid, out_status, out_x, out_y) &&
        AlgorithmIO.Answered(io, OutputText(out_status, out_x, out_y), exit)
    else
      AlgorithmIO.InvalidInput(io, InvalidInputText(), exit)
  }

  function PositiveResult(): string
  {
    "YES"
  }

  function NegativeResult(): string
  {
    "NO"
  }

  predicate ValidGrid(n: int, m: int, grid: seq<string>)
  {
    1 <= n <= 1000 &&
    1 <= m <= 1000 &&
    |grid| == n &&
    forall r | 0 <= r < n ::
      |grid[r]| == m &&
      forall c | 0 <= c < m :: grid[r][c] == '.' || grid[r][c] == '*'
  }

  predicate BombCoversAllWalls(n: int, m: int, grid: seq<string>, x: int, y: int)
  {
    ValidGrid(n, m, grid) &&
    1 <= x <= n &&
    1 <= y <= m &&
    forall r, c | 0 <= r < n && 0 <= c < m && grid[r][c] == '*' ::
      r + 1 == x || c + 1 == y
  }

  predicate Answer(n: int, m: int, grid: seq<string>, out_status: string, out_x: int, out_y: int)
  {
    ValidGrid(n, m, grid) &&
    (
      (out_status == PositiveResult() && BombCoversAllWalls(n, m, grid, out_x, out_y)) ||
      (
        out_status == NegativeResult() &&
        out_x == 0 &&
        out_y == 0 &&
        !(exists x, y | 1 <= x <= n && 1 <= y <= m :: BombCoversAllWalls(n, m, grid, x, y))
      )
    )
  }
}
