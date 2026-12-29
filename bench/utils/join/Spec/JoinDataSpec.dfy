include "JoinArgsSpec.dfy"

// What join makes of the data: lines, fields, blocks of lines with one key, and output rows.
module JoinDataSpec {
  import opened BenchWorld
  import opened JoinSchema
  import opened JoinArgsSpec
  import opened Sequences

  // What the options choose for the data.
  datatype Options = Options(
    field1: nat, field2: nat, ignoreCase: bool, split: FieldSplit, separator: Bytes, filler: Bytes,
    delimiter: RawByte, unpaired1: bool, unpaired2: bool, paired: bool, header: bool, autoformat: bool,
    columns: seq<Column>, order: Order
  )

  datatype Line = Line(text: Bytes, fields: seq<Bytes>)

  // ---- Lines and fields ----

  function Terminated(texts: seq<Bytes>, delimiter: RawByte): seq<Bytes>
  {
    seq(|texts|, i requires 0 <= i < |texts| => texts[i] + [delimiter])
  }

  // `texts` are the complete lines at the start of `data` and `rest` is what follows the last delimiter.
  predicate LineSplit(data: Bytes, delimiter: RawByte, texts: seq<Bytes>, rest: Bytes)
  {
    (forall i | 0 <= i < |texts| :: delimiter !in texts[i]) && delimiter !in rest &&
    data == Concat(Terminated(texts, delimiter)) + rest
  }

  // A last line without a delimiter is a line, but a read that failed cuts it off.
  ghost predicate LinesOf(data: Bytes, delimiter: RawByte, failed: bool, texts: seq<Bytes>)
  {
    exists complete: seq<Bytes>, rest: Bytes ::
      LineSplit(data, delimiter, complete, rest) &&
      texts == complete + (if failed || rest == [] then [] else [rest])
  }

  predicate IsBlank(ch: char)
  {
    ch == ' ' || ch == '\t' || ch == '\n'
  }

  predicate AllBlank(text: Bytes)
  {
    forall i | 0 <= i < |text| :: IsBlank(text[i])
  }

  predicate IsWord(text: Bytes)
  {
    text != [] && forall i | 0 <= i < |text| :: !IsBlank(text[i])
  }

  function Join(fields: seq<Bytes>, separator: Bytes): Bytes
  {
    var parts: seq<Bytes> := seq(|fields|, i requires 0 <= i < |fields| => (if i == 0 then [] else separator) + fields[i]);
    Concat(parts)
  }

  // `gaps[i]` stands before `fields[i]` and `tail` after the last field.
  predicate BlankCut(line: Bytes, fields: seq<Bytes>, gaps: seq<Bytes>, tail: Bytes)
  {
    |gaps| == |fields| && AllBlank(tail) &&
    (forall i | 0 <= i < |fields| :: IsWord(fields[i]) && AllBlank(gaps[i]) && (i > 0 ==> gaps[i] != [])) &&
    var parts: seq<Bytes> := seq(|fields|, i requires 0 <= i < |fields| => gaps[i] + fields[i]);
    line == Concat(parts) + tail
  }

  // Without -t the fields are the runs of non-blanks.
  ghost predicate BlankFields(line: Bytes, fields: seq<Bytes>)
  {
    exists gaps: seq<Bytes>, tail: Bytes {:trigger BlankCut(line, fields, gaps, tail)} ::
      BlankCut(line, fields, gaps, tail)
  }

  // An empty line has no field. -t '' makes one field of the line; another -t cuts it at every such byte.
  ghost predicate FieldsOf(line: Bytes, split: FieldSplit, fields: seq<Bytes>)
  {
    match split
    case Blanks => BlankFields(line, fields)
    case At(byte) =>
      if line == [] then fields == []
      else if byte == '\n' then fields == [line]
      else fields != [] && (forall i | 0 <= i < |fields| :: byte !in fields[i]) && line == Join(fields, [byte])
  }

  // ---- Keys ----

  function FoldByte(ch: char, ignoreCase: bool): char
  {
    if ignoreCase && 'a' <= ch <= 'z' then (ch as int - 32) as char else ch
  }

  // The join field of a line, empty if the line has no such field.
  function Key(o: Options, side: nat, line: Line): Bytes
  {
    var index := if side == 1 then o.field1 else o.field2;
    var field := if index < |line.fields| then line.fields[index] else [];
    seq(|field|, i requires 0 <= i < |field| => FoldByte(field[i], o.ignoreCase))
  }

  // Byte order; a proper prefix comes first.
  predicate Less(a: Bytes, b: Bytes)
  {
    exists k: nat | k <= |a| && k <= |b| ::
      a[..k] == b[..k] && (k == |a| < |b| || (k < |a| && k < |b| && a[k] < b[k]))
  }

  // ---- Blocks ----

  // The lines l..le-1 of file 1 and r..re-1 of file 2.
  datatype Tile = Tile(l: nat, r: nat, le: nat, re: nat)

  predicate Pair(t: Tile)
  {
    t.l < t.le && t.r < t.re
  }

  predicate InFiles(t: Tile, left: seq<Line>, right: seq<Line>)
  {
    t.l <= t.le <= |left| && t.r <= t.re <= |right| && t.l + t.r < t.le + t.re
  }

  // A block pairs the whole runs of lines with one key, or holds one line that has no partner at that place.
  opaque ghost predicate IsTile(o: Options, left: seq<Line>, right: seq<Line>, t: Tile)
  {
    InFiles(t, left, right) &&
    if Pair(t) then
      var key := Key(o, 1, left[t.l]);
      (forall i: nat | t.l <= i < t.le :: Key(o, 1, left[i]) == key) &&
      (forall i: nat | t.r <= i < t.re :: Key(o, 2, right[i]) == key) &&
      (t.le < |left| ==> Key(o, 1, left[t.le]) != key) &&
      (t.re < |right| ==> Key(o, 2, right[t.re]) != key)
    else if t.l < t.le then
      t.le == t.l + 1 && t.re == t.r && (t.r == |right| || Less(Key(o, 1, left[t.l]), Key(o, 2, right[t.r])))
    else
      t.re == t.r + 1 && t.le == t.l && (t.l == |left| || Less(Key(o, 2, right[t.r]), Key(o, 1, left[t.l])))
  }

  // With --header the first line of each file is left out of the blocks.
  function Start(o: Options, lines: seq<Line>): nat
  {
    if o.header && |lines| > 0 then 1 else 0
  }

  // The blocks cover both files from their start to their end.
  ghost predicate Tiles(o: Options, left: seq<Line>, right: seq<Line>, tiles: seq<Tile>)
  {
    (if tiles == [] then Start(o, left) == |left| && Start(o, right) == |right|
     else tiles[0].l == Start(o, left) && tiles[0].r == Start(o, right) &&
          tiles[|tiles| - 1].le == |left| && tiles[|tiles| - 1].re == |right|) &&
    (forall b: nat | b < |tiles| :: IsTile(o, left, right, tiles[b])) &&
    (forall b: nat | b + 1 < |tiles| :: tiles[b].le == tiles[b + 1].l && tiles[b].re == tiles[b + 1].r)
  }

  // ---- Output ----

  // Field `index` of a line; -e replaces a missing or empty field.
  function Value(line: Line, index: nat, filler: Bytes): Bytes
  {
    if index < |line.fields| && line.fields[index] != [] then line.fields[index] else filler
  }

  // The values of the fields 0 to count - 1 without the join field.
  function Others(line: Line, joinField: nat, count: nat, filler: Bytes): seq<Bytes>
  {
    var values: seq<seq<Bytes>> := seq(count, i requires 0 <= i < count =>
                                     if i == joinField then [] else [Value(line, i, filler)]);
    Concat(values)
  }

  // The columns of one row: those of -o, or the join field and then the other fields of both lines. A line
  // without a partner has the other line empty. -o auto takes the field counts from the first lines.
  function RowColumns(o: Options, left: Line, right: Line, hasLeft: bool, auto1: nat, auto2: nat): seq<Bytes>
  {
    var key := if hasLeft then Value(left, o.field1, o.filler) else Value(right, o.field2, o.filler);
    if o.columns != [] then
      seq(|o.columns|, i requires 0 <= i < |o.columns| =>
        var column := o.columns[i];
        if column.file == 0 then key else Value(if column.file == 1 then left else right, column.index, o.filler))
    else
      [key] + Others(left, o.field1, if o.autoformat then auto1 else |left.fields|, o.filler) +
      Others(right, o.field2, if o.autoformat then auto2 else |right.fields|, o.filler)
  }

  function Row(o: Options, left: Line, right: Line, hasLeft: bool, auto1: nat, auto2: nat): Bytes
  {
    Join(RowColumns(o, left, right, hasLeft, auto1, auto2), o.separator) + [o.delimiter]
  }

  function NoLine(): Line
  {
    Line([], [])
  }

  function AutoCount(lines: seq<Line>): nat
  {
    if lines == [] then 0 else |lines[0].fields|
  }

  // --header prints the first lines as one pair, whatever their keys.
  function HeaderText(o: Options, left: seq<Line>, right: seq<Line>): Bytes
  {
    if o.header && (left != [] || right != []) then
      Row(o, if left != [] then left[0] else NoLine(), if right != [] then right[0] else NoLine(), left != [],
          AutoCount(left), AutoCount(right))
    else []
  }

  // What one block prints: every pair of its lines, the lines of file 1 first, or its single line if -a or -v
  // asks for it.
  function TileText(o: Options, left: seq<Line>, right: seq<Line>, t: Tile): Bytes
    requires InFiles(t, left, right)
  {
    var auto1, auto2 := AutoCount(left), AutoCount(right);
    if Pair(t) then
      if !o.paired then []
      else
        var rows: seq<Bytes> := seq(t.le - t.l, i requires 0 <= i < t.le - t.l =>
                                  var pairs: seq<Bytes> := seq(t.re - t.r, j requires 0 <= j < t.re - t.r =>
                                                             Row(o, left[t.l + i], right[t.r + j], true, auto1, auto2));
                                  Concat(pairs));
        Concat(rows)
    else if t.l < t.le then
      if o.unpaired1 then Row(o, left[t.l], NoLine(), true, auto1, auto2) else []
    else if o.unpaired2 then Row(o, NoLine(), right[t.r], false, auto1, auto2)
    else []
  }
}
