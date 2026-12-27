include "Algorithm75Schema.dfy"
include "../../core/IO.dfy"
include "Algorithm75Spec.dfy"

module Algorithm75Core {
  import BenchIO
  import BenchWorld
  import Schema = Algorithm75Schema
  import CliSpec = Algorithm75Spec
  import AlgorithmIO

  twostate predicate CoreSummary(raw: Schema.Algorithm75CmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdoutRegion, io.stderrRegion
  {
    if CliSpec.Valid(raw) then
      exists out_status: string, out_x: int, out_y: int ::
        AnswerSummary(raw.n, raw.m, raw.grid, out_status, out_x, out_y) && AlgorithmIO.Answered(io, CliSpec.OutputText(out_status, out_x, out_y), exit)
    else
      AlgorithmIO.InvalidInput(io, CliSpec.InvalidInputText(), exit)
  }

  method RunCore(raw: Schema.Algorithm75CmdRaw, io: BenchIO.IO) returns (exit: int)
    modifies io.stdoutRegion, io.stderrRegion
    ensures CoreSummary(raw, io, exit)
  {
    if !CliSpec.Valid(raw) {
      var written := io.WriteStderr(CliSpec.InvalidInputText());
      exit := if written.Err? then 1 else 2;
      return;
    }
    var out_status, out_x, out_y := Solve(raw.n, raw.m, raw.grid);
    var text := CliSpec.OutputText(out_status, out_x, out_y);
    var written := io.WriteStdout(text);
    exit := if written.Err? then 1 else 0;
  }

  ghost predicate Covers(n: int, m: int, grid: seq<string>, x: int, y: int)
  {
    CliSpec.ValidGrid(n, m, grid) &&
    0 <= x < n &&
    0 <= y < m &&
    forall r, c | 0 <= r < n && 0 <= c < m && grid[r][c] == '*' ::
      r == x || c == y
  }

  ghost predicate AnswerSummary(n: int, m: int, grid: seq<string>, out_status: string, out_x: int, out_y: int)
  {
    CliSpec.ValidGrid(n, m, grid) &&
    (
      (out_status == CliSpec.PositiveResult() && Covers(n, m, grid, out_x - 1, out_y - 1)) ||
      (
        out_status == CliSpec.NegativeResult() &&
        out_x == 0 &&
        out_y == 0 &&
        !(exists x, y | 0 <= x < n && 0 <= y < m :: Covers(n, m, grid, x, y))
      )
    )
  }

  method FirstStar(n: int, m: int, grid: seq<string>) returns (found: bool, row: int, col: int)
    requires 1 <= n && 1 <= m && |grid| == n
    requires forall r :: 0 <= r < n ==> |grid[r]| == m
    ensures found ==> 0 <= row < n && 0 <= col < m && grid[row][col] == '*'
    ensures !found ==> forall r, c :: 0 <= r < n && 0 <= c < m ==> grid[r][c] != '*'
  {
    found := false;
    row := 0;
    col := 0;

    var r := 0;
    while r < n && !found
      invariant 0 <= r <= n
      invariant !found ==> forall rr, cc :: 0 <= rr < r && 0 <= cc < m ==> grid[rr][cc] != '*'
      invariant found ==> 0 <= row < n && 0 <= col < m && grid[row][col] == '*'
    {
      var c := 0;
      while c < m && !found
        invariant 0 <= c <= m
        invariant !found ==> forall rr, cc ::
                      ((0 <= rr < r && 0 <= cc < m) || (rr == r && 0 <= cc < c)) ==> grid[rr][cc] != '*'
        invariant found ==> 0 <= row < n && 0 <= col < m && grid[row][col] == '*'
      {
        if grid[r][c] == '*' {
          found := true;
          row := r;
          col := c;
        }
        c := c + 1;
      }
      if !found {
        assert c == m;
        assert forall rr, cc :: 0 <= rr < r + 1 && 0 <= cc < m ==> grid[rr][cc] != '*';
      }
      r := r + 1;
    }

    if !found {
      assert r == n;
      assert forall rr, cc :: 0 <= rr < n && 0 <= cc < m ==> grid[rr][cc] != '*';
    }
  }

  method FirstUncoveredStar(n: int, m: int, grid: seq<string>, firstRow: int, firstCol: int)
    returns (found: bool, row: int, col: int)
    requires 1 <= n && 1 <= m && |grid| == n
    requires forall r :: 0 <= r < n ==> |grid[r]| == m
    requires 0 <= firstRow < n && 0 <= firstCol < m
    ensures found ==> 0 <= row < n && 0 <= col < m && grid[row][col] == '*' && row != firstRow && col != firstCol
    ensures !found ==> forall r, c :: 0 <= r < n && 0 <= c < m && grid[r][c] == '*' ==> r == firstRow || c == firstCol
  {
    found := false;
    row := 0;
    col := 0;

    var r := 0;
    while r < n && !found
      invariant 0 <= r <= n
      invariant !found ==> forall rr, cc ::
                    (0 <= rr < r && 0 <= cc < m && grid[rr][cc] == '*') ==> rr == firstRow || cc == firstCol
      invariant found ==> 0 <= row < n && 0 <= col < m && grid[row][col] == '*' && row != firstRow && col != firstCol
    {
      var c := 0;
      while c < m && !found
        invariant 0 <= c <= m
        invariant !found ==> forall rr, cc ::
                      (((0 <= rr < r && 0 <= cc < m) || (rr == r && 0 <= cc < c)) &&
                       grid[rr][cc] == '*') ==> rr == firstRow || cc == firstCol
        invariant found ==> 0 <= row < n && 0 <= col < m && grid[row][col] == '*' && row != firstRow && col != firstCol
      {
        if grid[r][c] == '*' && r != firstRow && c != firstCol {
          found := true;
          row := r;
          col := c;
        }
        c := c + 1;
      }
      if !found {
        assert c == m;
        assert forall rr, cc ::
            0 <= rr < r + 1 && 0 <= cc < m && grid[rr][cc] == '*' ==> rr == firstRow || cc == firstCol;
      }
      r := r + 1;
    }

    if !found {
      assert r == n;
      assert forall rr, cc ::
          0 <= rr < n && 0 <= cc < m && grid[rr][cc] == '*' ==> rr == firstRow || cc == firstCol;
    }
  }

  method CandidateCovers(n: int, m: int, grid: seq<string>, x: int, y: int) returns (ok: bool)
    requires 1 <= n && 1 <= m && |grid| == n
    requires forall r :: 0 <= r < n ==> |grid[r]| == m
    requires 0 <= x < n && 0 <= y < m
    ensures CliSpec.ValidGrid(n, m, grid) && ok ==> Covers(n, m, grid, x, y)
    ensures CliSpec.ValidGrid(n, m, grid) && !ok ==> !Covers(n, m, grid, x, y)
  {
    ok := true;
    ghost var badR := 0;
    ghost var badC := 0;
    var r := 0;
    while r < n && ok
      invariant 0 <= r <= n
      invariant ok ==> forall rr, cc ::
                    0 <= rr < r && 0 <= cc < m && grid[rr][cc] == '*' ==> rr == x || cc == y
      invariant !ok ==> 0 <= badR < n && 0 <= badC < m && grid[badR][badC] == '*' && badR != x && badC != y
    {
      var c := 0;
      while c < m && ok
        invariant 0 <= c <= m
        invariant ok ==> forall rr, cc ::
                      (((0 <= rr < r && 0 <= cc < m) || (rr == r && 0 <= cc < c)) &&
                       grid[rr][cc] == '*') ==> rr == x || cc == y
        invariant !ok ==> 0 <= badR < n && 0 <= badC < m && grid[badR][badC] == '*' && badR != x && badC != y
      {
        if grid[r][c] == '*' && r != x && c != y {
          ok := false;
          badR := r;
          badC := c;
        }
        c := c + 1;
      }
      if ok {
        assert c == m;
        assert forall rr, cc ::
            0 <= rr < r + 1 && 0 <= cc < m && grid[rr][cc] == '*' ==> rr == x || cc == y;
      }
      r := r + 1;
    }

    if ok {
      assert r == n;
      assert forall rr, cc :: 0 <= rr < n && 0 <= cc < m && grid[rr][cc] == '*' ==> rr == x || cc == y;
    } else {
      assert 0 <= badR < n && 0 <= badC < m && grid[badR][badC] == '*' && badR != x && badC != y;
    }
  }

  lemma TwoWitnessesLimitCandidates(n: int, m: int, grid: seq<string>, firstRow: int, firstCol: int, secondRow: int, secondCol: int, x: int, y: int)
    requires CliSpec.ValidGrid(n, m, grid)
    requires 0 <= firstRow < n && 0 <= firstCol < m && grid[firstRow][firstCol] == '*'
    requires 0 <= secondRow < n && 0 <= secondCol < m && grid[secondRow][secondCol] == '*'
    requires secondRow != firstRow && secondCol != firstCol
    requires Covers(n, m, grid, x, y)
    ensures (x == secondRow && y == firstCol) || (x == firstRow && y == secondCol)
  {
    assert firstRow == x || firstCol == y;
    assert secondRow == x || secondCol == y;
  }

  method Solve(n: int, m: int, grid: seq<string>) returns (out_status: string, out_x: int, out_y: int)
    requires CliSpec.ValidGrid(n, m, grid)
    ensures AnswerSummary(n, m, grid, out_status, out_x, out_y)
  {
    out_status := CliSpec.NegativeResult();
    out_x := 0;
    out_y := 0;

    var firstFound, firstRow, firstCol := FirstStar(n, m, grid);
    if !firstFound {
      out_status := CliSpec.PositiveResult();
      out_x := 1;
      out_y := 1;
      assert Covers(n, m, grid, 0, 0);
      return;
    }

    var secondFound, secondRow, secondCol := FirstUncoveredStar(n, m, grid, firstRow, firstCol);
    if !secondFound {
      var firstRowCandidateCovers := CandidateCovers(n, m, grid, 0, firstCol);
      out_status := CliSpec.PositiveResult();
      if firstRowCandidateCovers {
        assert Covers(n, m, grid, 0, firstCol);
        out_x := 1;
        out_y := firstCol + 1;
      } else {
        assert Covers(n, m, grid, firstRow, firstCol);
        out_x := firstRow + 1;
        out_y := firstCol + 1;
      }
      return;
    }

    var coversSecondFirst := CandidateCovers(n, m, grid, secondRow, firstCol);
    if coversSecondFirst {
      out_status := CliSpec.PositiveResult();
      out_x := secondRow + 1;
      out_y := firstCol + 1;
      return;
    }

    var coversFirstSecond := CandidateCovers(n, m, grid, firstRow, secondCol);
    if coversFirstSecond {
      out_status := CliSpec.PositiveResult();
      out_x := firstRow + 1;
      out_y := secondCol + 1;
      return;
    }

    out_status := CliSpec.NegativeResult();
    out_x := 0;
    out_y := 0;
    assert !Covers(n, m, grid, secondRow, firstCol);
    assert !Covers(n, m, grid, firstRow, secondCol);
    forall x, y | 0 <= x < n && 0 <= y < m
      ensures !Covers(n, m, grid, x, y)
    {
      if Covers(n, m, grid, x, y) {
        TwoWitnessesLimitCandidates(n, m, grid, firstRow, firstCol, secondRow, secondCol, x, y);
        if x == secondRow && y == firstCol {
          assert false;
        } else {
          assert x == firstRow && y == secondCol;
          assert false;
        }
      }
    }
  }
}
