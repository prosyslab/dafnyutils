include "../Proof/JoinDataProof.dfy"

// Takes the files apart: lines, fields and the blocks of lines with one key.
module JoinDataCore {
  import C = IOContract
  import opened BenchWorld
  import opened JoinArgsSpec
  import opened JoinDataSpec
  import opened JoinSpec
  import opened Sequences
  import opened JoinDataProof

  method SplitFields(line: Bytes, split: FieldSplit) returns (fields: seq<Bytes>)
    ensures FieldsOf(line, split, fields)
  {
    match split
    case Blanks =>
      fields := SplitAtBlanks(line);
    case At(byte) =>
      if line == [] {
        fields := [];
      } else if byte == '\n' {
        fields := [line];
      } else {
        fields := SplitAtByte(line, byte);
      }
  }

  method SplitAtBlanks(line: Bytes) returns (fields: seq<Bytes>)
    ensures BlankFields(line, fields)
  {
    fields := [];
    ghost var gaps: seq<Bytes> := [];
    var p := 0;
    BlankStart();
    while p < |line|
      invariant p <= |line| && BlankCut(line[..p], fields, gaps, [])
      invariant fields != [] && p < |line| ==> IsBlank(line[p])
    {
      var q := p;
      while q < |line| && IsBlank(line[q])
        invariant p <= q <= |line| && AllBlank(line[p..q])
      {
        assert line[p..q + 1] == line[p..q] + [line[q]];
        q := q + 1;
      }
      var gap := line[p..q];
      if q == |line| {
        BlankEnd(line[..p], fields, gaps, gap);
        assert line[..p] + gap == line;
        return;
      }
      var r := q;
      while r < |line| && !IsBlank(line[r])
        invariant q <= r <= |line| && forall i | q <= i < r :: !IsBlank(line[i])
      {
        r := r + 1;
      }
      var word := line[q..r];
      BlankWord(line[..p], fields, gaps, gap, word);
      assert line[..p] + gap + word == line[..r];
      fields := fields + [word];
      gaps := gaps + [gap];
      p := r;
    }
    assert line[..p] == line;
    assert BlankCut(line, fields, gaps, []);
  }

  method SplitAtByte(line: Bytes, byte: RawByte) returns (fields: seq<Bytes>)
    requires line != []
    ensures fields != [] && forall i | 0 <= i < |fields| :: byte !in fields[i]
    ensures line == Join(fields, [byte])
  {
    fields := [];
    var start := 0;
    JoinSnoc([], "", [byte]);
    assert line[..0] == [] && line[start..0] == [];
    for i := 0 to |line|
      invariant start <= i && byte !in line[start..i]
      invariant forall k | 0 <= k < |fields| :: byte !in fields[k]
      invariant Join(fields + [line[start..i]], [byte]) == line[..i]
    {
      JoinSnoc(fields, line[start..i], [byte]);
      if line[i] == byte {
        JoinSnoc(fields + [line[start..i]], [], [byte]);
        assert line[i + 1..i + 1] == [] && line[..i + 1] == line[..i] + [byte];
        fields := fields + [line[start..i]];
        start := i + 1;
      } else {
        JoinSnoc(fields, line[start..i + 1], [byte]);
        assert line[start..i + 1] == line[start..i] + [line[i]] && line[..i + 1] == line[..i] + [line[i]];
      }
    }
    assert line[..|line|] == line && line[start..|line|] == line[start..];
    fields := fields + [line[start..]];
  }

  // The complete lines of `data` and what follows the last delimiter.
  method SplitLines(data: Bytes, delimiter: RawByte) returns (texts: seq<Bytes>, rest: Bytes)
    ensures LineSplit(data, delimiter, texts, rest)
  {
    texts := [];
    var start := 0;
    TerminatedStart(delimiter);
    for i := 0 to |data|
      invariant start <= i && delimiter !in data[start..i]
      invariant forall k | 0 <= k < |texts| :: delimiter !in texts[k]
      invariant Concat(Terminated(texts, delimiter)) == data[..start]
    {
      if data[i] == delimiter {
        TerminatedSnoc(texts, data[start..i], delimiter);
        assert data[..i + 1] == data[..start] + data[start..i] + [delimiter];
        texts := texts + [data[start..i]];
        start := i + 1;
        assert data[start..i + 1] == [];
      } else {
        assert data[start..i + 1] == data[start..i] + [data[i]];
      }
    }
    rest := data[start..];
    assert data[start..|data|] == rest;
  }

  method ReadLines(o: Options, result: IOResult<Bytes>) returns (lines: seq<Line>)
    ensures LinesRead(o, result, lines)
  {
    var data := C.ReadResultData(result);
    var failed := result.Err? && C.ReadResultStage(result) != CloseFailed;
    var complete, rest := SplitLines(data, o.delimiter);
    var texts := complete + (if failed || rest == [] then [] else [rest]);
    assert LinesOf(data, o.delimiter, failed, texts);
    lines := [];
    for i := 0 to |texts|
      invariant |lines| == i
      invariant forall k | 0 <= k < i :: lines[k].text == texts[k] && FieldsOf(lines[k].text, o.split, lines[k].fields)
    {
      var fields := SplitFields(texts[i], o.split);
      lines := lines + [Line(texts[i], fields)];
    }
    assert seq(|lines|, i requires 0 <= i < |lines| => lines[i].text) == texts;
  }

  // -1, 0 or 1 as `a` is before, equal to or after `b`.
  method Compare(a: Bytes, b: Bytes) returns (order: int)
    ensures order == 0 <==> a == b
    ensures order < 0 <==> Less(a, b)
    ensures order > 0 <==> Less(b, a)
  {
    var i := 0;
    while i < |a| && i < |b| && a[i] == b[i]
      invariant i <= |a| && i <= |b| && a[..i] == b[..i]
    {
      assert a[..i + 1] == a[..i] + [a[i]] && b[..i + 1] == b[..i] + [b[i]];
      i := i + 1;
    }
    order := if i == |a| && i == |b| then 0 else if i == |a| || (i < |b| && a[i] < b[i]) then -1 else 1;
    CompareAt(a, b, i);
  }

  method MakeTiles(o: Options, left: seq<Line>, right: seq<Line>) returns (tiles: seq<Tile>)
    ensures Tiles(o, left, right, tiles)
  {
    tiles := [];
    var l := Start(o, left);
    var r := Start(o, right);
    while l < |left| || r < |right|
      invariant l <= |left| && r <= |right|
      invariant Covered(o, left, right, tiles, l, r)
      decreases |left| + |right| - l - r
    {
      var tile := NextTile(o, left, right, l, r);
      CoverNext(o, left, right, tiles, l, r, tile);
      tiles := tiles + [tile];
      l, r := tile.le, tile.re;
    }
  }

  method NextTile(o: Options, left: seq<Line>, right: seq<Line>, l: nat, r: nat) returns (tile: Tile)
    requires l <= |left| && r <= |right| && (l < |left| || r < |right|)
    ensures tile.l == l && tile.r == r && IsTile(o, left, right, tile) && tile.le <= |left| && tile.re <= |right|
    ensures l + r < tile.le + tile.re && l <= tile.le && r <= tile.re
  {
    var le, re := l, r;
    var order := if l == |left| then 1 else -1;
    if l < |left| && r < |right| {
      order := Compare(Key(o, 1, left[l]), Key(o, 2, right[r]));
    }
    if order < 0 {
      le := l + 1;
    } else if order > 0 {
      re := r + 1;
    } else {
      var key := Key(o, 1, left[l]);
      le := l + 1;
      while le < |left| && Key(o, 1, left[le]) == key
        invariant l < le <= |left| && forall i: nat | l <= i < le :: Key(o, 1, left[i]) == key
      {
        le := le + 1;
      }
      re := r + 1;
      while re < |right| && Key(o, 2, right[re]) == key
        invariant r < re <= |right| && forall i: nat | r <= i < re :: Key(o, 2, right[i]) == key
      {
        re := re + 1;
      }
    }
    tile := Tile(l, r, le, re);
    assert IsTile(o, left, right, tile) by { reveal IsTile(); }
  }
}
