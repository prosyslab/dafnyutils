include "Algorithm75Spec.dfy"
include "Algorithm75Core.dfy"

module Algorithm75Proof {
  import BenchIO
  import AlgorithmIO
  import Schema = Algorithm75Schema
  import CliSpec = Algorithm75Spec
  import CliCore = Algorithm75Core

  twostate lemma CoreSummaryImpliesSpec(raw: Schema.Algorithm75CmdRaw, io: BenchIO.IO, exit: int)
    requires CliCore.CoreSummary(raw, io, exit)
    ensures CliSpec.Spec(raw, io, exit)
  {
    if CliSpec.Valid(raw) {
      var out_status, out_x, out_y :| CliCore.AnswerSummary(raw.n, raw.m, raw.grid, out_status, out_x, out_y) &&
                                      AlgorithmIO.Answered(io, CliSpec.OutputText(out_status, out_x, out_y), exit);
      AnswerSummaryImpliesAnswer(raw.n, raw.m, raw.grid, out_status, out_x, out_y);
    }
  }

  lemma AnswerSummaryImpliesAnswer(n: int, m: int, grid: seq<string>, out_status: string, out_x: int, out_y: int)
    ensures CliCore.AnswerSummary(n, m, grid, out_status, out_x, out_y) ==>
              CliSpec.Answer(n, m, grid, out_status, out_x, out_y)
  {
    if CliCore.AnswerSummary(n, m, grid, out_status, out_x, out_y) {
      if out_status == CliSpec.PositiveResult() {
        assert CliCore.Covers(n, m, grid, out_x - 1, out_y - 1);
        assert forall r, c | 0 <= r < n && 0 <= c < m && grid[r][c] == '*' ::
            r + 1 == out_x || c + 1 == out_y;
        assert CliSpec.BombCoversAllWalls(n, m, grid, out_x, out_y);
      } else {
        forall x, y | 1 <= x <= n && 1 <= y <= m
          ensures !CliSpec.BombCoversAllWalls(n, m, grid, x, y)
        {
          if CliSpec.BombCoversAllWalls(n, m, grid, x, y) {
            assert forall r, c | 0 <= r < n && 0 <= c < m && grid[r][c] == '*' ::
                r == x - 1 || c == y - 1;
            assert CliCore.Covers(n, m, grid, x - 1, y - 1);
          }
        }
      }
    }
  }
}
