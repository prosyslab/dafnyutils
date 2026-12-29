include "../Impl/JoinDataCore.dfy"

// What the plan of the reads finds, in the words of the specification.
module JoinPlanProof {
  import opened BenchWorld
  import opened JoinDataSpec
  import opened JoinSchema
  import opened JoinSpec
  import opened Emission
  import opened Sequences
  import opened JoinDataProof

  // ---- The stages of the reads ----

  // stages[k] is the stage of the read of line k of one file.
  ghost predicate Staged(o: Options, m: Merge, side: nat, stages: seq<int>)
  {
    |stages| == |LinesAt(m, side)| + 1 &&
    (forall k: nat | k < |stages| :: IsRead(o, m, Read(stages[k], side, k))) &&
    (forall q: Read | IsRead(o, m, q) && q.side == side :: q.stage == stages[q.line]) &&
    forall i, j | 0 <= i < j < |stages| :: stages[i] <= stages[j]
  }

  // The number of lines of one file before block b.
  function ReadUpTo(o: Options, m: Merge, side: nat, b: nat): nat
    requires b <= |m.tiles|
  {
    if b == 0 then Start(o, LinesAt(m, side))
    else if side == 1 then m.tiles[b - 1].le else m.tiles[b - 1].re
  }

  lemma InBlock(o: Options, m: Merge, b: nat)
    requires Tiles(o, m.left, m.right, m.tiles) && b < |m.tiles|
    ensures InFiles(m.tiles[b], m.left, m.right)
  {
    reveal IsTile();
  }

  lemma BlockBounds(o: Options, m: Merge, side: nat)
    requires Tiles(o, m.left, m.right, m.tiles) && (side == 1 || side == 2)
    ensures ReadUpTo(o, m, side, |m.tiles|) == |LinesAt(m, side)|
    ensures forall b: nat | b < |m.tiles| :: InFiles(m.tiles[b], m.left, m.right)
  {
    forall b: nat | b < |m.tiles|
      ensures InFiles(m.tiles[b], m.left, m.right)
    {
      InBlock(o, m, b);
    }
  }

  lemma NextBlock(o: Options, m: Merge, side: nat, b: nat)
    requires Tiles(o, m.left, m.right, m.tiles) && (side == 1 || side == 2) && b < |m.tiles|
    ensures InFiles(m.tiles[b], m.left, m.right)
    ensures ReadUpTo(o, m, side, b) == if side == 1 then m.tiles[b].l else m.tiles[b].r
    ensures ReadUpTo(o, m, side, b + 1) == if side == 1 then m.tiles[b].le else m.tiles[b].re
  {
    InBlock(o, m, b);
  }

  // Blocks are apart, so a line belongs to one block.
  lemma Apart(o: Options, m: Merge, b: nat, c: nat)
    requires Tiles(o, m.left, m.right, m.tiles) && b < c < |m.tiles|
    ensures m.tiles[b].le <= m.tiles[c].l && m.tiles[b].re <= m.tiles[c].r
    decreases c - b
  {
    if b + 1 < c {
      Apart(o, m, b + 1, c);
      InBlock(o, m, b + 1);
    }
  }

  lemma StagesCover(o: Options, m: Merge, side: nat, stages: seq<int>)
    requires Tiles(o, m.left, m.right, m.tiles) && (side == 1 || side == 2)
    requires |stages| == |LinesAt(m, side)| + 1
    requires forall k: nat | k < |stages| ::
               if k == 0 then stages[k] == -2
               else if o.header && k == 1 then stages[k] == -1
               else 0 <= stages[k] < |m.tiles| && Holds(m.tiles[stages[k]], side, k - 1)
    requires forall i, j | 0 <= i < j < |stages| :: stages[i] <= stages[j]
    ensures Staged(o, m, side, stages)
  {
    forall q: Read | IsRead(o, m, q) && q.side == side
      ensures q.stage == stages[q.line]
    {
      if q.line != 0 && !(o.header && q.line == 1) {
        var stage := stages[q.line];
        if q.stage < stage {
          Apart(o, m, q.stage, stage);
        } else if stage < q.stage {
          Apart(o, m, stage, q.stage);
        }
      }
    }
  }

  // ---- Disorder ----

  // Line `warned` of one file is the line that join warns about, if it has such a line.
  ghost predicate WarnsAt(o: Options, m: Merge, side: nat, stages: seq<int>, warned: nat)
    requires Staged(o, m, side, stages)
  {
    warned <= |LinesAt(m, side)| &&
    (warned < |LinesAt(m, side)| ==> Warns(o, m, Read(stages[warned], side, warned))) &&
    forall q: Read | Warns(o, m, q) && q.side == side ::
      warned < |LinesAt(m, side)| && q == Read(stages[warned], side, warned)
  }

  lemma LonelyBefore(m: Merge, lonely: nat, stage: int)
    requires lonely <= |m.tiles| && stage < |m.tiles|
    requires lonely < |m.tiles| ==> Merging(m, lonely) && !Pair(m.tiles[lonely])
    requires forall i | 0 <= i < lonely :: !(Merging(m, i) && !Pair(m.tiles[i]))
    ensures (exists b | 0 <= b < stage && b < |m.tiles| :: Merging(m, b) && !Pair(m.tiles[b])) <==> lonely < stage
  {
    if lonely < stage {
      assert Merging(m, lonely) && !Pair(m.tiles[lonely]);
    }
  }

  lemma FirstWarns(o: Options, m: Merge, side: nat, stages: seq<int>, line: nat)
    requires Staged(o, m, side, stages) && line <= |LinesAt(m, side)|
    requires forall k: nat | k < line :: !Disorder(o, m, Read(stages[k], side, k))
    requires line < |LinesAt(m, side)| ==> Disorder(o, m, Read(stages[line], side, line))
    ensures WarnsAt(o, m, side, stages, line)
  {
    if line < |LinesAt(m, side)| {
      var first := Read(stages[line], side, line);
      assert IsRead(o, m, first);
      forall p: Read | IsRead(o, m, p) && p.side == side && p.line < line
        ensures !Disorder(o, m, p)
      {
        assert p == Read(stages[p.line], side, p.line);
      }
    }
    forall q: Read | Warns(o, m, q) && q.side == side
      ensures line < |LinesAt(m, side)| && q == Read(stages[line], side, line)
    {
      assert q == Read(stages[q.line], side, q.line);
      assert line <= q.line;
      if line < q.line {
        assert IsRead(o, m, Read(stages[line], side, line));
      }
    }
  }

  lemma InMerge(o: Options, m: Merge, side: nat, stages: seq<int>, line: nat)
    requires (side == 1 || side == 2) && Staged(o, m, side, stages) && WarnsAt(o, m, side, stages, line)
    ensures line < |LinesAt(m, side)| ==> stages[line] < |m.tiles|
    ensures WarnedInMerge(o, m, side) <==>
            line < |LinesAt(m, side)| && 0 <= stages[line] < |m.tiles| && Merging(m, stages[line])
  {
    if line < |LinesAt(m, side)| {
      assert IsRead(o, m, Read(stages[line], side, line));
    }
  }

  lemma PerformedAt(o: Options, m: Merge, side: nat, stages: seq<int>, warned: nat, k: nat, alone: nat)
    requires (side == 1 || side == 2) && Staged(o, m, side, stages) && k <= |LinesAt(m, side)|
    requires WarnsAt(o, m, side, stages, warned)
    requires alone <= |m.tiles| && (alone < |m.tiles| ==> !Merging(m, alone))
    requires forall i | 0 <= i < alone :: Merging(m, i)
    ensures IsRead(o, m, Read(stages[k], side, k))
    ensures var stage := stages[k];
            Performed(o, m, Read(stage, side, k)) <==>
            stage < 0 || (0 <= stage < |m.tiles| && Merging(m, stage)) ||
            (if side == 1 then o.unpaired1 else o.unpaired2) ||
            (o.order != NoCheckOrder && !(WarnedInMerge(o, m, side) && WarnedInMerge(o, m, 3 - side)) &&
             (stage <= alone || k <= warned))
  {
    var stage := stages[k];
    var q := Read(stage, side, k);
    assert IsRead(o, m, q);
    assert stage < |m.tiles|;
    if 0 <= stage {
      if alone < stage {
        assert !Merging(m, alone);
      }
      assert (forall b | 0 <= b < stage :: Merging(m, b)) <==> stage <= alone;
    }
    if warned < k {
      var first := Read(stages[warned], side, warned);
      assert Warns(o, m, first) && first.side == side && first.line < k;
    }
    assert (forall p: Read | p.side == side && p.line < k :: !Warns(o, m, p)) <==> k <= warned;
    assert WarnedInMerge(o, m, 1) && WarnedInMerge(o, m, 2) <==>
           WarnedInMerge(o, m, side) && WarnedInMerge(o, m, 3 - side);
  }

  lemma WarnsOnly(o: Options, m: Merge, side: nat, stages: seq<int>, warned: nat, q: Read)
    requires Staged(o, m, side, stages) && WarnsAt(o, m, side, stages, warned)
    requires q.side == side && q.line < |stages| && q.stage == stages[q.line]
    ensures Warns(o, m, q) <==> q.line == warned && warned < |LinesAt(m, side)|
  {
  }

  // ---- The read that ends the run ----

  ghost predicate SideStop(o: Options, m: Merge, side: nat, stop: seq<Read>)
  {
    |stop| <= 1 &&
    (stop == [] ==> forall q: Read | q.side == side :: !Fatal(o, m, q)) &&
    (stop != [] ==>
       stop[0].side == side && Fatal(o, m, stop[0]) &&
       forall q: Read | q.side == side && Fatal(o, m, q) :: !Before(q, stop[0]))
  }

  ghost predicate StopRead(o: Options, m: Merge, stop: seq<Read>)
  {
    |stop| <= 1 && (stop == [] ==> forall q: Read :: !Fatal(o, m, q)) && (stop != [] ==> Stops(o, m, stop[0]))
  }

  lemma SideStopsAt(o: Options, m: Merge, side: nat, stages: seq<int>, stop: seq<Read>, k: nat)
    requires (side == 1 || side == 2) && Staged(o, m, side, stages) && k <= |stages|
    requires stop == [] ==> k == |stages| && forall i: nat | i < k :: !Fatal(o, m, Read(stages[i], side, i))
    requires stop != [] ==>
               0 < k && stop == [Read(stages[k - 1], side, k - 1)] && Fatal(o, m, stop[0]) &&
               forall i: nat | i < k - 1 :: !Fatal(o, m, Read(stages[i], side, i))
    ensures SideStop(o, m, side, stop)
  {
    forall q: Read | q.side == side && Fatal(o, m, q)
      ensures stop != [] && !Before(q, stop[0])
    {
      assert q == Read(stages[q.line], side, q.line);
      if stop != [] && Before(q, stop[0]) {
        assert q.line < k - 1;
      }
    }
  }

  lemma Earlier(o: Options, m: Merge, stop1: seq<Read>, stop2: seq<Read>)
    requires SideStop(o, m, 1, stop1) && SideStop(o, m, 2, stop2)
    ensures StopRead(o, m, if stop1 == [] || (stop2 != [] && Before(stop2[0], stop1[0])) then stop2 else stop1)
  {
    assert forall q: Read | Fatal(o, m, q) :: q.side == 1 || q.side == 2;
  }

  lemma StopSeen(o: Options, m: Merge, stop: seq<Read>)
    requires StopRead(o, m, stop)
    ensures (exists s: Read :: Stops(o, m, s)) <==> stop != []
    ensures (exists q: Read :: Fatal(o, m, q)) <==> stop != []
    ensures forall s: Read | Stops(o, m, s) :: stop != [] && s == stop[0]
  {
    if stop != [] {
      assert Stops(o, m, stop[0]);
    }
  }

  lemma StopsBound(o: Options, m: Merge, stop: seq<Read>, b: int)
    requires StopRead(o, m, stop)
    ensures StopsNotBefore(o, m, b) <==> stop == [] || b <= stop[0].stage
  {
    StopSeen(o, m, stop);
  }

  lemma ReachedUnless(o: Options, m: Merge, stop: seq<Read>, q: Read)
    requires StopRead(o, m, stop)
    ensures Reached(o, m, q) <==> stop == [] || !Before(stop[0], q)
  {
    StopSeen(o, m, stop);
  }

  lemma FailedRead(o: Options, m: Merge, stop: seq<Read>, side: nat)
    requires StopRead(o, m, stop)
    ensures FailedAt(o, m, side) <==> stop != [] && stop[0].side == side && stop[0].line == |LinesAt(m, side)|
  {
    StopSeen(o, m, stop);
  }

  // ---- The warnings ----

  ghost predicate SideWarning(o: Options, m: Merge, side: nat, warning: seq<Read>)
  {
    |warning| <= 1 && (forall q: Read | q.side == side :: Warned(o, m, q) <==> q in warning) &&
    (warning != [] ==>
       warning[0].side == side && 0 <= warning[0].stage < |m.tiles| && warning[0].line < |LinesAt(m, side)|)
  }

  lemma SideWarningAt(o: Options, m: Merge, side: nat, stages: seq<int>, warned: nat, warning: seq<Read>)
    requires (side == 1 || side == 2) && Staged(o, m, side, stages) && WarnsAt(o, m, side, stages, warned)
    requires warned == |LinesAt(m, side)| ==> warning == []
    requires warned < |LinesAt(m, side)| ==>
               var q := Read(stages[warned], side, warned);
               warning == if Performed(o, m, q) && Reached(o, m, q) then [q] else []
    ensures SideWarning(o, m, side, warning)
  {
    if warned < |LinesAt(m, side)| {
      assert IsRead(o, m, Read(stages[warned], side, warned));
    }
  }

  lemma InOrder(o: Options, m: Merge, warning1: seq<Read>, warning2: seq<Read>, warnings: seq<Read>)
    requires SideWarning(o, m, 1, warning1) && SideWarning(o, m, 2, warning2)
    requires warnings ==
             if warning1 != [] && warning2 != [] && Before(warning2[0], warning1[0]) then warning2 + warning1
             else warning1 + warning2
    ensures Warnings(o, m, warnings) && |warnings| <= 2
    ensures forall i | 0 <= i < |warnings| ::
              0 <= warnings[i].stage < |m.tiles| && (warnings[i].side == 1 || warnings[i].side == 2) &&
              warnings[i].line < |LinesAt(m, warnings[i].side)|
    ensures forall i, j | 0 <= i < j < |warnings| :: warnings[i].stage <= warnings[j].stage
    ensures (exists q: Read :: Warned(o, m, q)) <==> warnings != []
  {
    forall q: Read
      ensures q in warnings <==> Warned(o, m, q)
    {
      assert q in warnings <==> q in warning1 || q in warning2;
      if Warned(o, m, q) {
        assert q.side == 1 || q.side == 2;
      }
    }
    if warnings != [] {
      assert warnings[0] in warnings;
    }
  }

  // ---- The output ----

  lemma BlocksStart(o: Options, m: Merge)
    ensures Blocks(o, m, 0) == Header(o, m)
  {
    var texts: seq<Bytes> := seq(0, b requires 0 <= b < 0 => []);
    assert texts == [];
  }

  lemma BlocksNext(o: Options, m: Merge, b: nat)
    requires b < |m.tiles|
    ensures Blocks(o, m, b + 1) == Blocks(o, m, b) + BeforeReads(o, m, b) + AfterReads(o, m, b)
  {
    hide *;
    reveal Blocks;
    var texts: seq<Bytes> := seq(b, c requires 0 <= c < b => BeforeReads(o, m, c) + AfterReads(o, m, c));
    var block := BeforeReads(o, m, b) + AfterReads(o, m, b);
    assert seq(b + 1, c requires 0 <= c < b + 1 => BeforeReads(o, m, c) + AfterReads(o, m, c)) == texts + [block];
    ConcatSnoc(texts, block);
  }

  lemma AddChunk(chunks: seq<Bytes>, chunk: Bytes, output: Bytes, start: nat, end: nat)
    requires start <= end <= |output| && Concat(chunks) == output[..start] && chunk == output[start..end]
    ensures Concat(chunks + [chunk]) == output[..end]
  {
    ConcatSnoc(chunks, chunk);
    assert output[..end] == output[..start] + output[start..end];
  }

  lemma Reported(o: Options, m: Merge, files: seq<string>, first: IOResult<Bytes>, second: IOResult<Bytes>,
                 report: Report, warnings: seq<Read>, chunks: seq<Bytes>)
    requires |files| == 2 && CutReport(o, m, files, first, second, warnings, chunks, report)
    ensures MergeReport(o, m, files, first, second, report)
  {
  }
}
