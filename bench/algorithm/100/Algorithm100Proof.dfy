include "Algorithm100Spec.dfy"
include "Algorithm100Core.dfy"

module Algorithm100Proof {
  import BenchIO
  import AlgorithmIO
  import Schema = Algorithm100Schema
  import CliSpec = Algorithm100Spec
  import CliCore = Algorithm100Core

  twostate lemma CoreSummaryImpliesSpec(raw: Schema.Algorithm100CmdRaw, io: BenchIO.IO, exit: int)
    requires CliCore.CoreSummary(raw, io, exit)
    ensures CliSpec.Spec(raw, io, exit)
  {
    if CliSpec.Valid(raw) {
      var output_lines :| CliCore.AnswerSummary(raw.n, raw.m, raw.screen, output_lines) &&
                          AlgorithmIO.Answered(io, CliSpec.OutputText(output_lines), exit);
      AnswerSummaryImpliesAnswer(raw.n, raw.m, raw.screen, output_lines);
    }
  }

  lemma ValidFrameMatches(n: int, m: int, screen: seq<string>, r1: int, c1: int, d: int)
    ensures CliCore.IsValidFrame(n, m, screen, r1, c1, d) <==> CliSpec.IsValidFrame(n, m, screen, r1, c1, d)
  {
    if CliSpec.IsFrameWithinBounds(n, m, r1, c1, d) {
      forall r, c
        ensures (r, c) in CliSpec.FramePixels(r1, c1, d) <==> CliCore.OnFrame(r, c, r1, c1, d)
      {
        OnFrameIsInFramePixels(r, c, r1, c1, d);
      }
    }
  }

  lemma OnFrameIsInFramePixels(r: int, c: int, r1: int, c1: int, d: int)
    requires d >= 1
    ensures (r, c) in CliSpec.FramePixels(r1, c1, d) <==> CliCore.OnFrame(r, c, r1, c1, d)
  {
  }

  lemma AnswerSummaryImpliesAnswer(n: int, m: int, screen: seq<string>, output_lines: seq<string>)
    ensures CliCore.AnswerSummary(n, m, screen, output_lines) ==>
              CliSpec.Answer(n, m, screen, output_lines)
  {
    if CliCore.AnswerSummary(n, m, screen, output_lines) {
      forall r1, c1, d
        ensures CliCore.IsValidFrame(n, m, screen, r1, c1, d) <==> CliSpec.IsValidFrame(n, m, screen, r1, c1, d)
      {
        ValidFrameMatches(n, m, screen, r1, c1, d);
      }
      if exists r1, c1, d ::
          0 <= r1 <= n - d && 0 <= c1 <= m - d && 1 <= d <= CliSpec.Min(n, m) &&
          CliCore.IsValidFrame(n, m, screen, r1, c1, d) && CliCore.IsMinimalFrame(n, m, screen, r1, c1, d) &&
          CliCore.FrameOutputLines(n, m, screen, r1, c1, d, output_lines)
      {
        var r1, c1, d :|
          0 <= r1 <= n - d && 0 <= c1 <= m - d && 1 <= d <= CliSpec.Min(n, m) &&
          CliCore.IsValidFrame(n, m, screen, r1, c1, d) && CliCore.IsMinimalFrame(n, m, screen, r1, c1, d) &&
          CliCore.FrameOutputLines(n, m, screen, r1, c1, d, output_lines);
        forall r, c
          ensures (r, c) in CliSpec.FramePixels(r1, c1, d) <==> CliCore.OnFrame(r, c, r1, c1, d)
        {
          OnFrameIsInFramePixels(r, c, r1, c1, d);
        }
        assert CliSpec.IsMinimalFrame(n, m, screen, r1, c1, d);
        assert CliSpec.FrameOutputLines(n, m, screen, r1, c1, d, output_lines);
      }
    }
  }
}
