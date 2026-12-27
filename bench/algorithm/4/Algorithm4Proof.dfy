include "Algorithm4Spec.dfy"
include "Algorithm4Core.dfy"

module Algorithm4Proof {
  import BenchIO
  import AlgorithmIO
  import Schema = Algorithm4Schema
  import CliSpec = Algorithm4Spec
  import CliCore = Algorithm4Core

  twostate lemma CoreSummaryImpliesSpec(raw: Schema.Algorithm4CmdRaw, io: BenchIO.IO, exit: int)
    requires CliCore.CoreSummary(raw, io, exit)
    ensures CliSpec.Spec(raw, io, exit)
  {
    if CliSpec.Valid(raw) {
      var y :| CliCore.AnswerSummary(raw.x, raw.hh, raw.mm, y) &&
               AlgorithmIO.Answered(io, CliSpec.OutputText(y), exit);
      AnswerSummaryImpliesAnswer(raw.x, raw.hh, raw.mm, y);
    }
  }

  // Counting back from hh:mm, the last snooze that is not before 07:00 rings before 08:00, because x is at most 60.
  lemma ValidHasAnswer(raw: Schema.Algorithm4CmdRaw)
    requires CliSpec.Valid(raw)
    ensures CliCore.HasAnswer(raw.x, raw.hh, raw.mm)
  {
    var total := raw.hh * 60 + raw.mm;
    var delta := (total - 420) % 1440;
    var y, rest := delta / raw.x, delta % raw.x;
    assert raw.x * y == delta - rest;
    var days := (total - 420) / 1440;
    assert total - raw.x * y == 420 + rest + 1440 * days;
    WholeDays(420 + rest, days);
    assert (total - raw.x * y) % 1440 == 420 + rest;
    assert CliSpec.ContainsDigit7(7);
    assert CliSpec.LuckyAfter(raw.x, raw.hh, raw.mm, y);
  }

  lemma WholeDays(minutes: int, days: int)
    ensures (minutes + 1440 * days) % 1440 == minutes % 1440
  {
  }

  lemma AnswerSummaryImpliesAnswer(x: int, hh: int, mm: int, y: int)
    ensures CliCore.AnswerSummary(x, hh, mm, y) ==> CliSpec.Answer(x, hh, mm, y)
  {
  }
}
