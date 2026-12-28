include "../Spec/ExpandSpec.dfy"

module ExpandProof {
  import BenchIO
  import opened BenchWorld
  import opened Emission
  import opened ExpandSchema
  import opened ExpandSpec

  // What one more byte of input does.
  lemma ExpandedNext(raw: ExpandCmdRaw, data: Bytes, before: Bytes, i: nat)
    requires i < |data|
    ensures Expanded(raw, data[..i + 1], before) ==
            Expanded(raw, data[..i], before) + Written(raw, data[i], before + data[..i])
    ensures var line := OpenLine(before + data[..i]);
            var next := OpenLine(before + data[..i + 1]);
            if data[i] == '\n' then next == [] && Column(raw.tabs, next) == 0 && Converts(raw.initialOnly, next)
            else
              Column(raw.tabs, next) == NextColumn(raw.tabs, Column(raw.tabs, line), data[i]) &&
              (Converts(raw.initialOnly, next) <==>
               Converts(raw.initialOnly, line) && (!raw.initialOnly || IsBlank(data[i])))
  {
    assert data[..i + 1][..i] == data[..i];
    var text := before + data[..i + 1];
    assert text[..|text| - 1] == before + data[..i];
    if data[i] != '\n' {
      var line := OpenLine(before + data[..i]);
      var next := OpenLine(text);
      assert next == line + [data[i]];
      assert next[..|next| - 1] == line;
      if raw.initialOnly {
        assert next[|line|] == data[i];
        assert forall k | 0 <= k < |line| :: next[k] == line[k];
      }
    }
  }

  twostate lemma ReportImpliesSpec(raw: ExpandCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
    ensures Spec(raw, io, exit)
  {
  }
}
