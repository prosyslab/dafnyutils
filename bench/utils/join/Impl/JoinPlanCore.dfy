include "../Proof/JoinPlanProof.dfy"

// Plays through the reads of GNU join over the whole files: warnings, the read that ends the run, and the report.
module JoinPlanCore {
  import BenchIO
  import C = IOContract
  import Decimal
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened Emission
  import opened JoinSchema
  import opened JoinDataSpec
  import opened JoinSpec
  import opened Sequences
  import opened JoinDataCore
  import opened JoinPlanProof

  // The stage of the read of every line of one file, and of the read that finds its end.
  method StageList(o: Options, m: Merge, side: nat) returns (stages: seq<int>)
    requires Tiles(o, m.left, m.right, m.tiles) && (side == 1 || side == 2)
    ensures Staged(o, m, side, stages)
  {
    var lines := LinesAt(m, side);
    var start := Start(o, lines);
    stages := if start == 1 then [-2, -1] else [-2];
    BlockBounds(o, m, side);
    for b := 0 to |m.tiles|
      invariant |stages| == ReadUpTo(o, m, side, b) + 1 && 1 + start <= |stages|
      invariant forall k: nat | k < |stages| ::
          if k == 0 then stages[k] == -2
          else if o.header && k == 1 then stages[k] == -1
          else 0 <= stages[k] < b && Holds(m.tiles[stages[k]], side, k - 1)
      invariant forall i, j | 0 <= i < j < |stages| :: stages[i] <= stages[j]
      invariant forall i | 0 <= i < |stages| :: stages[i] < b
    {
      var t := m.tiles[b];
      var count := if side == 1 then t.le - t.l else t.re - t.r;
      NextBlock(o, m, side, b);
      ghost var earlier := stages;
      stages := stages + seq(count, k => b);
      forall k: nat | |earlier| <= k < |stages|
        ensures stages[k] == b && Holds(m.tiles[b], side, k - 1) && 2 <= k + (if o.header then 0 else 1)
      {
      }
    }
    StagesCover(o, m, side, stages);
  }

  method FirstBlock(m: Merge, alone: bool) returns (b: nat)
    ensures b <= |m.tiles|
    ensures b < |m.tiles| ==> if alone then !Merging(m, b) else Merging(m, b) && !Pair(m.tiles[b])
    ensures forall i | 0 <= i < b :: if alone then Merging(m, i) else !(Merging(m, i) && !Pair(m.tiles[i]))
  {
    b := 0;
    while b < |m.tiles| &&
      (if alone then Merging(m, b) else !(Merging(m, b) && !Pair(m.tiles[b])))
      invariant b <= |m.tiles|
      invariant forall i | 0 <= i < b :: if alone then Merging(m, i) else !(Merging(m, i) && !Pair(m.tiles[i]))
    {
      b := b + 1;
    }
  }

  // The first line of one file that join warns about, or the number of its lines.
  method FirstDisorder(o: Options, m: Merge, side: nat, stages: seq<int>) returns (line: nat)
    requires (side == 1 || side == 2) && Staged(o, m, side, stages)
    ensures WarnsAt(o, m, side, stages, line)
  {
    var lines := LinesAt(m, side);
    var lonely := FirstBlock(m, false);
    line := 0;
    while line < |lines|
      invariant line <= |lines|
      invariant forall k: nat | k < line :: !Disorder(o, m, Read(stages[k], side, k))
    {
      var stage := stages[line];
      assert IsRead(o, m, Read(stage, side, line));
      var disorder := false;
      if o.order != NoCheckOrder && 0 < line && !(o.header && line == 1) {
        var order := Compare(Key(o, side, lines[line]), Key(o, side, lines[line - 1]));
        LonelyBefore(m, lonely, stage);
        disorder := order < 0 && (o.order == CheckOrder || lonely < stage);
      }
      assert disorder == Disorder(o, m, Read(stage, side, line));
      if disorder {
        break;
      }
      line := line + 1;
    }
    FirstWarns(o, m, side, stages, line);
  }

  // Whether GNU gets to read line k of a file.
  method IsPerformed(o: Options, m: Merge, side: nat, stages: seq<int>, k: nat, warned: nat, inMerge: bool,
                     otherInMerge: bool, alone: nat) returns (performed: bool)
    requires (side == 1 || side == 2) && Staged(o, m, side, stages) && k <= |LinesAt(m, side)|
    requires WarnsAt(o, m, side, stages, warned)
    requires inMerge == WarnedInMerge(o, m, side) && otherInMerge == WarnedInMerge(o, m, 3 - side)
    requires alone <= |m.tiles| && (alone < |m.tiles| ==> !Merging(m, alone))
    requires forall i | 0 <= i < alone :: Merging(m, i)
    ensures performed == Performed(o, m, Read(stages[k], side, k))
  {
    var stage := stages[k];
    var q := Read(stage, side, k);
    assert IsRead(o, m, q);
    var unpaired := if side == 1 then o.unpaired1 else o.unpaired2;
    var merging := 0 <= stage && Merging(m, stage);
    performed := stage < 0 || merging || unpaired ||
                 (o.order != NoCheckOrder && !(inMerge && otherInMerge) && (stage <= alone || k <= warned));
    PerformedAt(o, m, side, stages, warned, k, alone);
  }

  // The first read of one file that ends the run, if there is one.
  method FirstFailure(o: Options, m: Merge, side: nat, stages: seq<int>, warned: nat, inMerge: bool,
                      otherInMerge: bool) returns (stop: seq<Read>)
    requires (side == 1 || side == 2) && Staged(o, m, side, stages)
    requires WarnsAt(o, m, side, stages, warned)
    requires inMerge == WarnedInMerge(o, m, side) && otherInMerge == WarnedInMerge(o, m, 3 - side)
    ensures SideStop(o, m, side, stop)
  {
    var count := |LinesAt(m, side)|;
    var failed := if side == 1 then m.failed1 else m.failed2;
    var alone := FirstBlock(m, true);
    stop := [];
    var k := 0;
    while k <= count && stop == []
      invariant k <= count + 1
      invariant stop == [] ==> forall i: nat | i < k :: !Fatal(o, m, Read(stages[i], side, i))
      invariant stop != [] ==>
                  0 < k && stop == [Read(stages[k - 1], side, k - 1)] && Fatal(o, m, stop[0]) &&
                  forall i: nat | i < k - 1 :: !Fatal(o, m, Read(stages[i], side, i))
      decreases count + 1 - k
    {
      var performed := IsPerformed(o, m, side, stages, k, warned, inMerge, otherInMerge, alone);
      var q := Read(stages[k], side, k);
      assert IsRead(o, m, q);
      WarnsOnly(o, m, side, stages, warned, q);
      if performed && ((k == count && failed) || (o.order == CheckOrder && k == warned && warned < count)) {
        stop := [q];
      }
      k := k + 1;
    }
    SideStopsAt(o, m, side, stages, stop, k);
  }

  // The warning for one file, if join gets to print it.
  method WarningOf(o: Options, m: Merge, side: nat, stages: seq<int>, warned: nat, inMerge: bool,
                   otherInMerge: bool, stop: seq<Read>) returns (warning: seq<Read>)
    requires (side == 1 || side == 2) && Staged(o, m, side, stages)
    requires WarnsAt(o, m, side, stages, warned)
    requires inMerge == WarnedInMerge(o, m, side) && otherInMerge == WarnedInMerge(o, m, 3 - side)
    requires StopRead(o, m, stop)
    ensures SideWarning(o, m, side, warning)
  {
    warning := [];
    if warned < |LinesAt(m, side)| {
      var alone := FirstBlock(m, true);
      var performed := IsPerformed(o, m, side, stages, warned, warned, inMerge, otherInMerge, alone);
      var q := Read(stages[warned], side, warned);
      if performed && (stop == [] || !Before(stop[0], q)) {
        warning := [q];
      }
      ReachedUnless(o, m, stop, q);
    }
    SideWarningAt(o, m, side, stages, warned, warning);
  }

  method ShownText(line: Bytes) returns (shown: Bytes)
    ensures Shown(line, shown)
  {
    var p := 0;
    while p < |line| && p < 2147483647 && line[p] != '\0'
      invariant p <= |line| && p <= 2147483647 && '\0' !in line[..p]
    {
      assert line[..p + 1] == line[..p] + [line[p]];
      p := p + 1;
    }
    shown := line[..p];
  }

  method WarningLine(m: Merge, files: seq<string>, q: Read) returns (text: Bytes)
    requires |files| == 2 && (q.side == 1 || q.side == 2) && q.line < |LinesAt(m, q.side)|
    ensures WarningText(m, files, q, text)
  {
    var shown := ShownText(LinesAt(m, q.side)[q.line].text);
    text := DisorderText(files[q.side - 1], q.line + 1, shown);
  }

  // The whole output, and where the output before each warning ends.
  method MergedOutput(o: Options, m: Merge, stop: seq<Read>, warnings: seq<Read>)
    returns (output: Bytes, cuts: seq<nat>)
    requires Tiles(o, m.left, m.right, m.tiles) && StopRead(o, m, stop)
    requires |warnings| <= 2 && forall i | 0 <= i < |warnings| :: 0 <= warnings[i].stage < |m.tiles|
    requires forall i, j | 0 <= i < j < |warnings| :: warnings[i].stage <= warnings[j].stage
    ensures output == Blocks(o, m, |m.tiles|)
    ensures |cuts| == |warnings| && forall i, j | 0 <= i < j < |cuts| :: cuts[i] <= cuts[j]
    ensures forall i | 0 <= i < |cuts| ::
              cuts[i] <= |output| &&
              output[..cuts[i]] == Blocks(o, m, warnings[i].stage) + BeforeReads(o, m, warnings[i].stage)
  {
    var header: Bytes := [];
    if stop == [] || -1 <= stop[0].stage {
      header := HeaderText(o, m.left, m.right);
    }
    StopsBound(o, m, stop, -1);
    output := header;
    BlocksStart(o, m);
    cuts := [];
    for b := 0 to |m.tiles|
      invariant output == Blocks(o, m, b)
      invariant |cuts| <= |warnings| && forall i | 0 <= i < |cuts| :: warnings[i].stage < b
      invariant forall i | |cuts| <= i < |warnings| :: b <= warnings[i].stage
      invariant forall i, j | 0 <= i < j < |cuts| :: cuts[i] <= cuts[j]
      invariant forall i | 0 <= i < |cuts| ::
          cuts[i] <= |output| &&
          output[..cuts[i]] == Blocks(o, m, warnings[i].stage) + BeforeReads(o, m, warnings[i].stage)
    {
      var before, after := BlockTexts(o, m, stop, b);
      BlocksNext(o, m, b);
      ghost var old_output := output;
      output := output + before;
      ghost var middle := output;
      while |cuts| < |warnings| && warnings[|cuts|].stage == b
        invariant |cuts| <= |warnings| && forall i | 0 <= i < |cuts| :: warnings[i].stage <= b
        invariant forall i | |cuts| <= i < |warnings| :: b <= warnings[i].stage
        invariant forall i, j | 0 <= i < j < |cuts| :: cuts[i] <= cuts[j]
        invariant forall i | 0 <= i < |cuts| ::
                    cuts[i] <= |output| &&
                    output[..cuts[i]] == Blocks(o, m, warnings[i].stage) + BeforeReads(o, m, warnings[i].stage)
        decreases |warnings| - |cuts|
      {
        assert output[..|output|] == output;
        cuts := cuts + [|output|];
      }
      output := output + after;
      forall i | 0 <= i < |cuts|
        ensures cuts[i] <= |output| && output[..cuts[i]] == middle[..cuts[i]]
      {
      }
    }
    assert |cuts| < |warnings| ==> |m.tiles| <= warnings[|cuts|].stage;
  }

  method BlockTexts(o: Options, m: Merge, stop: seq<Read>, b: nat) returns (before: Bytes, after: Bytes)
    requires Tiles(o, m.left, m.right, m.tiles) && StopRead(o, m, stop) && b < |m.tiles|
    ensures before == BeforeReads(o, m, b) && after == AfterReads(o, m, b)
  {
    var t := m.tiles[b];
    InBlock(o, m, b);
    before, after := [], [];
    StopsBound(o, m, stop, b);
    StopsBound(o, m, stop, b + 1);
    if !Pair(t) && (stop == [] || b <= stop[0].stage) {
      before := TileText(o, m.left, m.right, t);
    }
    if Pair(t) && (stop == [] || b + 1 <= stop[0].stage) {
      after := TileText(o, m.left, m.right, t);
    }
  }

  method Ended(o: Options, m: Merge, files: seq<string>, io: BenchIO.IO, first: IOResult<Bytes>,
               second: IOResult<Bytes>, stop: seq<Read>, warned: bool) returns (text: Bytes)
    requires |files| == 2 && StopRead(o, m, stop) && warned == exists q: Read :: Warned(o, m, q)
    requires m.failed1 == ReadingFails(first) && m.failed2 == ReadingFails(second)
    ensures text == Ending(o, m, files, first, second)
  {
    FailedRead(o, m, stop, 1);
    FailedRead(o, m, stop, 2);
    StopSeen(o, m, stop);
    if stop != [] && stop[0].side == 1 && stop[0].line == |m.left| && first.Err? {
      var reason := io.GetCLocaleErrnoText(C.ResultErrno(first));
      text := ReadErrorText(reason);
    } else if stop != [] && stop[0].side == 2 && stop[0].line == |m.right| && second.Err? {
      var reason := io.GetCLocaleErrnoText(C.ResultErrno(second));
      text := ReadErrorText(reason);
    } else if stop != [] {
      text := [];
    } else if first.Err? && ClosingFails(first) {
      var reason := io.GetCLocaleErrnoText(C.ResultErrno(first));
      text := FileErrorText(files[0], reason);
    } else if second.Err? && ClosingFails(second) {
      var reason := io.GetCLocaleErrnoText(C.ResultErrno(second));
      text := FileErrorText(files[1], reason);
    } else if warned {
      text := UnsortedText;
    } else {
      text := [];
    }
  }

  method MergeFiles(o: Options, m: Merge, files: seq<string>, io: BenchIO.IO, first: IOResult<Bytes>,
                    second: IOResult<Bytes>) returns (report: Report)
    requires |files| == 2 && Tiles(o, m.left, m.right, m.tiles)
    requires m.failed1 == ReadingFails(first) && m.failed2 == ReadingFails(second)
    ensures MergeReport(o, m, files, first, second, report)
  {
    var stages1 := StageList(o, m, 1);
    var stages2 := StageList(o, m, 2);
    var line1 := FirstDisorder(o, m, 1, stages1);
    var line2 := FirstDisorder(o, m, 2, stages2);
    InMerge(o, m, 1, stages1, line1);
    InMerge(o, m, 2, stages2, line2);
    var inMerge1 := line1 < |m.left| && 0 <= stages1[line1] && Merging(m, stages1[line1]);
    var inMerge2 := line2 < |m.right| && 0 <= stages2[line2] && Merging(m, stages2[line2]);
    var stop1 := FirstFailure(o, m, 1, stages1, line1, inMerge1, inMerge2);
    var stop2 := FirstFailure(o, m, 2, stages2, line2, inMerge2, inMerge1);
    var stop := if stop1 == [] || (stop2 != [] && Before(stop2[0], stop1[0])) then stop2 else stop1;
    Earlier(o, m, stop1, stop2);
    var warning1 := WarningOf(o, m, 1, stages1, line1, inMerge1, inMerge2, stop);
    var warning2 := WarningOf(o, m, 2, stages2, line2, inMerge2, inMerge1, stop);
    var warnings :=
      if warning1 != [] && warning2 != [] && Before(warning2[0], warning1[0]) then warning2 + warning1
      else warning1 + warning2;
    InOrder(o, m, warning1, warning2, warnings);
    var output, cuts := MergedOutput(o, m, stop, warnings);
    var ending := Ended(o, m, files, io, first, second, stop, warnings != []);
    var exit := if stop != [] || ClosingFails(first) || ClosingFails(second) || warnings != [] then 1 else 0;
    StopSeen(o, m, stop);
    report := Assemble(o, m, files, first, second, output, cuts, warnings, ending, exit);
  }

  // Cuts the output where the warnings come.
  method Assemble(o: Options, m: Merge, files: seq<string>, first: IOResult<Bytes>, second: IOResult<Bytes>,
                  output: Bytes, cuts: seq<nat>, warnings: seq<Read>, ending: Bytes, exit: int)
    returns (report: Report)
    requires |files| == 2 && Warnings(o, m, warnings) && |warnings| <= 2
    requires forall i | 0 <= i < |warnings| ::
               0 <= warnings[i].stage < |m.tiles| && (warnings[i].side == 1 || warnings[i].side == 2) &&
               warnings[i].line < |LinesAt(m, warnings[i].side)|
    requires output == Blocks(o, m, |m.tiles|)
    requires |cuts| == |warnings| && forall i, j | 0 <= i < j < |cuts| :: cuts[i] <= cuts[j]
    requires forall i | 0 <= i < |cuts| ::
               cuts[i] <= |output| &&
               output[..cuts[i]] == Blocks(o, m, warnings[i].stage) + BeforeReads(o, m, warnings[i].stage)
    requires ending == Ending(o, m, files, first, second)
    requires exit == if (exists q: Read :: Fatal(o, m, q)) || ClosingFails(first) || ClosingFails(second) ||
                        warnings != [] then 1 else 0
    ensures MergeReport(o, m, files, first, second, report)
  {
    hide *;
    var chunks: seq<Bytes> := [];
    var parts: seq<Part> := [];
    var start := 0;
    assert Concat(chunks) == output[..0] by { reveal Concat; }
    for i := 0 to |warnings|
      invariant start == (if i == 0 then 0 else cuts[i - 1]) && start <= |output|
      invariant |chunks| == i && |parts| == 2 * i && Concat(chunks) == output[..start]
      invariant forall k: nat | k < i ::
          Concat(chunks[..k + 1]) == output[..cuts[k]] &&
          parts[2 * k] == Out(chunks[k]) && parts[2 * k + 1].Diag? &&
          WarningText(m, files, warnings[k], parts[2 * k + 1].text)
    {
      var text := WarningLine(m, files, warnings[i]);
      var chunk := output[start..cuts[i]];
      AddChunk(chunks, chunk, output, start, cuts[i]);
      ghost var earlier := chunks;
      chunks := chunks + [chunk];
      parts := parts + [Out(chunk), Diag(text)];
      start := cuts[i];
      assert chunks[..i + 1] == chunks;
      forall k: nat | k < i
        ensures chunks[..k + 1] == earlier[..k + 1] && chunks[k] == earlier[k]
      {
      }
    }
    var last := output[start..];
    assert output[start..|output|] == last && output[..|output|] == output;
    AddChunk(chunks, last, output, start, |output|);
    ghost var closed := chunks;
    chunks := chunks + [last];
    parts := parts + [Out(last), Diag(ending)];
    report := Report(parts, exit);
    forall k: nat | k < |warnings|
      ensures 0 <= warnings[k].stage < |m.tiles|
      ensures Concat(chunks[..k + 1]) == Blocks(o, m, warnings[k].stage) + BeforeReads(o, m, warnings[k].stage)
      ensures report.parts[2 * k] == Out(chunks[k]) && report.parts[2 * k + 1].Diag?
      ensures WarningText(m, files, warnings[k], report.parts[2 * k + 1].text)
    {
      assert chunks[..k + 1] == closed[..k + 1] && chunks[k] == closed[k];
    }
    assert output[..|output|] == output;
    assert CutReport(o, m, files, first, second, warnings, chunks, report) by { reveal CutReport; }
    Reported(o, m, files, first, second, report, warnings, chunks);
  }
}
