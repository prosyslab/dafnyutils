include "../Spec/JoinSpec.dfy"

// Facts about lines, fields and blocks.
module JoinDataProof {
  import opened BenchWorld
  import opened JoinArgsSpec
  import opened JoinDataSpec
  import opened Sequences

  lemma ConcatSnoc<T>(pieces: seq<seq<T>>, piece: seq<T>)
    ensures Concat(pieces + [piece]) == Concat(pieces) + piece
  {
    assert (pieces + [piece])[..|pieces|] == pieces;
  }

  lemma JoinSnoc(fields: seq<Bytes>, field: Bytes, separator: Bytes)
    ensures Join(fields + [field], separator) ==
            if fields == [] then field else Join(fields, separator) + separator + field
  {
    var all := fields + [field];
    var earlier: seq<Bytes> := seq(|fields|, i requires 0 <= i < |fields| =>
      (if i == 0 then [] else separator) + fields[i]);
    var last := (if fields == [] then [] else separator) + field;
    assert seq(|all|, i requires 0 <= i < |all| => (if i == 0 then [] else separator) + all[i]) == earlier + [last];
    ConcatSnoc(earlier, last);
  }

  lemma TerminatedStart(delimiter: RawByte)
    ensures Concat(Terminated([], delimiter)) == []
  {
    assert Terminated([], delimiter) == [];
  }

  lemma TerminatedSnoc(texts: seq<Bytes>, text: Bytes, delimiter: RawByte)
    ensures Concat(Terminated(texts + [text], delimiter)) == Concat(Terminated(texts, delimiter)) + text + [delimiter]
  {
    assert Terminated(texts + [text], delimiter) == Terminated(texts, delimiter) + [text + [delimiter]];
    ConcatSnoc(Terminated(texts, delimiter), text + [delimiter]);
  }

  lemma BlankStart()
    ensures BlankCut([], [], [], [])
  {
    var parts: seq<Bytes> := seq(0, i requires 0 <= i < 0 => []);
    assert parts == [];
  }

  lemma BlankEnd(line: Bytes, fields: seq<Bytes>, gaps: seq<Bytes>, tail: Bytes)
    requires BlankCut(line, fields, gaps, []) && AllBlank(tail)
    ensures BlankCut(line + tail, fields, gaps, tail)
  {
  }

  lemma BlankWord(line: Bytes, fields: seq<Bytes>, gaps: seq<Bytes>, gap: Bytes, word: Bytes)
    requires BlankCut(line, fields, gaps, []) && AllBlank(gap) && IsWord(word) && (fields != [] ==> gap != [])
    ensures BlankCut(line + gap + word, fields + [word], gaps + [gap], [])
  {
    var fields', gaps' := fields + [word], gaps + [gap];
    var parts: seq<Bytes> := seq(|fields|, i requires 0 <= i < |fields| => gaps[i] + fields[i]);
    assert seq(|fields'|, i requires 0 <= i < |fields'| => gaps'[i] + fields'[i]) == parts + [gap + word];
    ConcatSnoc(parts, gap + word);
  }

  lemma CompareAt(a: Bytes, b: Bytes, i: nat)
    requires i <= |a| && i <= |b| && a[..i] == b[..i]
    requires i == |a| || i == |b| || a[i] != b[i]
    ensures a == b <==> i == |a| && i == |b|
    ensures Less(a, b) <==> (i == |a| < |b|) || (i < |a| && i < |b| && a[i] < b[i])
    ensures Less(b, a) <==> (i == |b| < |a|) || (i < |a| && i < |b| && b[i] < a[i])
  {
    if a == b {
      assert i == |a|;
    }
    if i == |a| && i == |b| {
      assert a == a[..i] == b[..i] == b;
    }
    FirstDifference(a, b, i);
    assert b[..i] == a[..i];
    FirstDifference(b, a, i);
  }

  lemma FirstDifference(a: Bytes, b: Bytes, i: nat)
    requires i <= |a| && i <= |b| && a[..i] == b[..i]
    requires i == |a| || i == |b| || a[i] != b[i]
    ensures Less(a, b) <==> (i == |a| < |b|) || (i < |a| && i < |b| && a[i] < b[i])
  {
    if Less(a, b) {
      var k: nat :| k <= |a| && k <= |b| && a[..k] == b[..k] &&
                    (k == |a| < |b| || (k < |a| && k < |b| && a[k] < b[k]));
      if k < i {
        assert a[k] == a[..i][k] == b[..i][k] == b[k];
      }
      if i < k {
        assert a[i] == a[..k][i] == b[..k][i] == b[i];
      }
      assert k == i;
    }
  }

  // The blocks so far reach line l of file 1 and line r of file 2.
  ghost predicate Covered(o: Options, left: seq<Line>, right: seq<Line>, tiles: seq<Tile>, l: nat, r: nat)
  {
    (if tiles == [] then l == Start(o, left) && r == Start(o, right)
     else tiles[0].l == Start(o, left) && tiles[0].r == Start(o, right) &&
          tiles[|tiles| - 1].le == l && tiles[|tiles| - 1].re == r) &&
    (forall b: nat | b < |tiles| :: IsTile(o, left, right, tiles[b])) &&
    (forall b: nat | b + 1 < |tiles| :: tiles[b].le == tiles[b + 1].l && tiles[b].re == tiles[b + 1].r)
  }

  lemma CoverNext(o: Options, left: seq<Line>, right: seq<Line>, tiles: seq<Tile>, l: nat, r: nat, tile: Tile)
    requires Covered(o, left, right, tiles, l, r)
    requires tile.l == l && tile.r == r && IsTile(o, left, right, tile)
    ensures Covered(o, left, right, tiles + [tile], tile.le, tile.re)
  {
  }
}
