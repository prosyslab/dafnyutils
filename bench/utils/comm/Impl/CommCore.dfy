include "../Spec/CommSpec.dfy"

module CommCore {
  import BenchIO
  import C = IOContract
  import Decimal
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened CommSchema
  import opened Emission
  import opened InputFiles
  import opened Sequences
  import opened CommSpec

  lemma TerminatedAppend(lines: seq<Bytes>, line: Bytes, end: RawByte)
    ensures Terminated(lines + [line], end) == Terminated(lines, end) + line + [end]
  {
    var all := lines + [line];
    var pieces := seq(|all|, i requires 0 <= i < |all| => all[i] + [end]);
    assert pieces[..|lines|] == seq(|lines|, i requires 0 <= i < |lines| => lines[i] + [end]);
  }

  method SplitLines(data: Bytes, end: RawByte, failed: bool) returns (lines: seq<Bytes>)
    ensures LinesRead(data, end, failed, lines)
  {
    var ended: seq<Bytes> := [];
    var start := 0;
    for i := 0 to |data|
      invariant 0 <= start <= i
      invariant forall line | line in ended :: end !in line
      invariant data[..start] == Terminated(ended, end)
      invariant end !in data[start..i]
    {
      if data[i] == end {
        TerminatedAppend(ended, data[start..i], end);
        assert data[..i + 1] == data[..start] + data[start..i] + [end];
        ended := ended + [data[start..i]];
        start := i + 1;
      } else {
        assert data[start..i + 1] == data[start..i] + [data[i]];
      }
    }
    var rest := data[start..];
    assert rest == data[start..|data|];
    assert data == data[..start] + rest;
    lines := ended + (if rest == [] || failed then [] else [rest]);
  }

  // The order of two lines: negative if `x` comes first, positive if `y` does.
  method Order(x: Bytes, y: Bytes) returns (order: int)
    ensures order < 0 <==> Before(x, y)
    ensures order > 0 <==> Before(y, x)
    ensures order == 0 <==> x == y
  {
    var k := 0;
    while k < |x| && k < |y| && x[k] == y[k]
      invariant 0 <= k <= |x| && k <= |y|
      invariant x[..k] == y[..k]
      invariant Before(x, y) == Before(x[k..], y[k..])
      invariant Before(y, x) == Before(y[k..], x[k..])
    {
      assert x[k..][1..] == x[k + 1..] && y[k..][1..] == y[k + 1..];
      assert x[..k + 1] == x[..k] + [x[k]] && y[..k + 1] == y[..k] + [y[k]];
      k := k + 1;
    }
    assert x == x[..k] + x[k..] && y == y[..k] + y[k..];
    if k == |x| {
      order := if k == |y| then 0 else -1;
    } else if k == |y| {
      order := 1;
    } else {
      order := if x[k] < y[k] then -1 else 1;
    }
  }

  method IsDescending(lines: seq<Bytes>, k: int) returns (descending: bool)
    ensures descending == Descending(lines, k)
  {
    descending := false;
    if 0 <= k < |lines| && (k + 1 < |lines| || 0 < k) {
      var first := if k + 1 < |lines| then k else k - 1;
      var order := Order(lines[first + 1], lines[first]);
      descending := order < 0;
    }
  }

  // What Merged says of the rows so far.
  ghost predicate RowsSoFar(
    raw: CommCmdRaw, left: seq<Bytes>, right: seq<Bytes>, failed1: bool, failed2: bool,
    columns: seq<Column>, rows: seq<Bytes>
  )
  {
    |rows| == |columns| &&
    forall t: nat | t < |columns| ::
      var i, j := Used1(columns[..t]), Used2(columns[..t]);
      (failed1 ==> i < |left|) && (failed2 ==> j < |right|) && Takes(left, right, i, j, columns[t]) &&
      rows[t] == RowText(raw, columns[t], if columns[t] == First then left[i] else right[j])
  }

  lemma AddRow(
    raw: CommCmdRaw, left: seq<Bytes>, right: seq<Bytes>, failed1: bool, failed2: bool,
    columns: seq<Column>, rows: seq<Bytes>, column: Column, row: Bytes, i: int, j: int
  )
    requires RowsSoFar(raw, left, right, failed1, failed2, columns, rows)
    requires i == Used1(columns) && j == Used2(columns)
    requires (failed1 ==> i < |left|) && (failed2 ==> j < |right|) && Takes(left, right, i, j, column)
    requires row == RowText(raw, column, if column == First then left[i] else right[j])
    ensures RowsSoFar(raw, left, right, failed1, failed2, columns + [column], rows + [row])
  {
    hide RowText, Before;
    var done := columns + [column];
    assert done[..|columns|] == columns;
    assert forall t: nat | t < |columns| :: done[..t] == columns[..t];
  }

  lemma AddWarning1(left: seq<Bytes>, columns: seq<Column>, column: Column, at: nat, next: nat)
    requires Warning1At(left, columns, at)
    requires next == if at == 0 && Unsorted1(left, columns + [column]) then |columns| + 1 else at
    ensures Warning1At(left, columns + [column], next)
  {
    hide Unsorted1;
    var done := columns + [column];
    assert done[..|done|] == done;
    assert forall t: nat | t <= |columns| :: done[..t] == columns[..t];
  }

  lemma AddWarning2(
    left: seq<Bytes>, right: seq<Bytes>, failed1: bool, columns: seq<Column>, column: Column, at: nat, next: nat
  )
    requires Warning2At(left, right, failed1, columns, at)
    requires next == if at == 0 && Unsorted2(left, right, failed1, columns + [column]) then |columns| + 1 else at
    ensures Warning2At(left, right, failed1, columns + [column], next)
  {
    hide Unsorted2;
    var done := columns + [column];
    assert done[..|done|] == done;
    assert forall t: nat | t <= |columns| :: done[..t] == columns[..t];
  }

  // Whether a line that only one file has was met.
  ghost predicate Unpaired(columns: seq<Column>)
  {
    exists column | column in columns :: column != Both
  }

  lemma AddColumn(columns: seq<Column>, column: Column)
    ensures Unpaired(columns + [column]) <==> Unpaired(columns) || column != Both
    ensures multiset(columns + [column]) == multiset(columns) + multiset{column}
  {
    var done := columns + [column];
    assert column in done;
    assert forall c | c in columns :: c in done;
  }

  lemma Unsorted1Is(left: seq<Bytes>, done: seq<Column>, unpaired: bool)
    requires done != [] && unpaired == Unpaired(done)
    ensures Unsorted1(left, done) <==>
            unpaired && done[|done| - 1] != Second && Descending(left, Used1(done) - 1)
  {
    hide Descending;
  }

  lemma Unsorted2Is(left: seq<Bytes>, right: seq<Bytes>, failed1: bool, done: seq<Column>, unpaired: bool)
    requires done != [] && unpaired == Unpaired(done)
    ensures Unsorted2(left, right, failed1, done) <==>
            unpaired && done[|done| - 1] != First && !(failed1 && Used1(done) == |left|) &&
            Descending(right, Used2(done) - 1)
  {
    hide Descending;
  }

  // The rows of the merge and the places of the warnings.
  method Walk(raw: CommCmdRaw, left: seq<Bytes>, right: seq<Bytes>, failed1: bool, failed2: bool)
    returns (rows: seq<Bytes>, at1: nat, at2: nat, total: Bytes, used1: nat, used2: nat, ghost columns: seq<Column>)
    ensures Merged(raw, left, right, failed1, failed2, columns, rows)
    ensures Warning1At(left, columns, at1) && Warning2At(left, right, failed1, columns, at2)
    ensures used1 == Used1(columns) && used2 == Used2(columns) && total == TotalText(raw, columns)
  {
    hide RowText, Before, RowsSoFar, Unsorted1, Unsorted2, Warning1At, Warning2At;
    rows, at1, at2, used1, used2, columns := [], 0, 0, 0, 0, [];
    var first, second, both: nat := 0, 0, 0;
    var unpaired := false;
    assert RowsSoFar(raw, left, right, failed1, failed2, columns, rows) by { reveal RowsSoFar; }
    assert Warning1At(left, columns, at1) by { reveal Warning1At; }
    assert Warning2At(left, right, failed1, columns, at2) by { reveal Warning2At; }
    while (!failed1 || used1 < |left|) && (!failed2 || used2 < |right|) && (used1 < |left| || used2 < |right|)
      invariant |rows| == |columns|
      invariant used1 <= |left| && used2 <= |right|
      invariant used1 == Used1(columns) && used2 == Used2(columns)
      invariant first == multiset(columns)[First] && second == multiset(columns)[Second]
      invariant both == multiset(columns)[Both]
      invariant unpaired == Unpaired(columns)
      invariant RowsSoFar(raw, left, right, failed1, failed2, columns, rows)
      invariant Warning1At(left, columns, at1) && Warning2At(left, right, failed1, columns, at2)
      decreases |left| - used1 + |right| - used2
    {
      var column: Column;
      if used2 >= |right| {
        column := First;
      } else if used1 >= |left| {
        column := Second;
      } else {
        var order := Order(left[used1], right[used2]);
        column := if order < 0 then First else if order > 0 then Second else Both;
      }
      assert Takes(left, right, used1, used2, column);
      var row := RowText(raw, column, if column == First then left[used1] else right[used2]);
      AddRow(raw, left, right, failed1, failed2, columns, rows, column, row, used1, used2);
      ghost var done := columns + [column];
      assert multiset(done) == multiset(columns) + multiset{column};
      assert done[|done| - 1] == column;
      rows := rows + [row];
      if column != Second {
        used1 := used1 + 1;
      }
      if column != First {
        used2 := used2 + 1;
      }
      match column {
        case First => first := first + 1;
        case Second => second := second + 1;
        case Both => both := both + 1;
      }
      unpaired := unpaired || column != Both;
      AddColumn(columns, column);
      assert used1 == Used1(done) && used2 == Used2(done);

      var next1 := at1;
      if at1 == 0 && unpaired && column != Second {
        var descending := IsDescending(left, used1 - 1);
        if descending {
          next1 := |rows|;
        }
      }
      assert next1 == if at1 == 0 && Unsorted1(left, done) then |columns| + 1 else at1 by {
        Unsorted1Is(left, done, unpaired);
      }
      AddWarning1(left, columns, column, at1, next1);
      var next2 := at2;
      if at2 == 0 && unpaired && column != First && !(failed1 && used1 == |left|) {
        var descending := IsDescending(right, used2 - 1);
        if descending {
          next2 := |rows|;
        }
      }
      assert next2 == if at2 == 0 && Unsorted2(left, right, failed1, done) then |columns| + 1 else at2 by {
        Unsorted2Is(left, right, failed1, done, unpaired);
      }
      AddWarning2(left, right, failed1, columns, column, at2, next2);
      at1, at2 := next1, next2;
      columns := done;
    }
    assert Merged(raw, left, right, failed1, failed2, columns, rows) by {
      reveal RowsSoFar;
    }

    total := [];
    if raw.total {
      var separator := Separator(raw);
      total := Utf8.Encode(Decimal.NatText(first)) + separator + Utf8.Encode(Decimal.NatText(second)) + separator +
      Utf8.Encode(Decimal.NatText(both)) + separator + "total" + [LineEnd(raw)];
    }
  }

  // The report of the merge of the lines of the two files.
  method Merge(
    raw: CommCmdRaw, left: seq<Bytes>, right: seq<Bytes>, result1: IOResult<Bytes>, result2: IOResult<Bytes>,
    io: BenchIO.IO
  ) returns (report: Report)
    requires |raw.operands| == 2
    ensures Compared(raw, left, right, result1, result2, report)
  {
    hide Merged, Warning1At, Warning2At, TotalText;
    var rows, at1, at2, total, used1, used2, columns :=
      Walk(raw, left, right, ReadingFails(result1), ReadingFails(result2));
    assert at1 <= |rows| && at2 <= |rows| by {
      reveal Merged, Warning1At, Warning2At;
    }
    var warning1 := if at1 == 0 then [] else "comm: file 1 is not in sorted order\n";
    var warning2 := if at2 == 0 then [] else "comm: file 2 is not in sorted order\n";
    var early, late := if at1 <= at2 then at1 else at2, if at1 <= at2 then at2 else at1;
    var texts := [Concat(rows[..early]), Concat(rows[early..late]), Concat(rows[late..])];
    var broken1 := ReadingFails(result1) && used1 == |left|;
    var broken2 := ReadingFails(result2) && used2 == |right|;
    var failed := broken1 || broken2 || ClosingFails(result1) || ClosingFails(result2);
    var last: Bytes;
    if broken1 || (!broken2 && ClosingFails(result1)) {
      var reason := io.GetCLocaleErrnoText(C.IOErrorErrno(result1.e));
      assert reason == ErrorReason(result1.e);
      last := FileErrorText(raw.operands[0], reason);
    } else if failed {
      var reason := io.GetCLocaleErrnoText(C.IOErrorErrno(result2.e));
      assert reason == ErrorReason(result2.e);
      last := FileErrorText(raw.operands[1], reason);
    } else {
      last := if at1 == 0 && at2 == 0 then [] else "comm: input is not in sorted order\n";
    }
    var written := if failed then texts else WithTotal(texts, total);
    report := Report([Out(written[0]), Diag(if at1 <= at2 then warning1 else warning2),
                      Out(written[1]), Diag(if at1 <= at2 then warning2 else warning1),
                      Out(written[2]), Diag(last)],
                     if failed || at1 > 0 || at2 > 0 then 1 else 0);
  }

  method Read(input: Input, io: BenchIO.IO) returns (result: IOResult<Bytes>)
    modifies io.stdinRegion
    ensures InputRead(input, old(io.fs()), old(io.trustedStreams()), old(io.stdin()), io.stdin(), result)
  {
    match input {
      case Stdin => result := io.ReadStdin();
      case File(path) => result := io.ReadFile(path);
    }
  }

  method Run(raw: CommCmdRaw, io: BenchIO.IO) returns (report: Report)
    requires |raw.operands| == 2
    modifies io.stdinRegion
    ensures RunSpec(raw, io, report)
  {
    hide Compared, FileErrorText, LinesRead;
    var inputs := InputsOf(raw.operands);
    var end := LineEnd(raw);
    ghost var fs, streams, before := io.fs(), io.trustedStreams(), io.stdin();
    var result1 := Read(inputs[0], io);
    ghost var between := io.stdin();
    assert InputRead(inputs[0], fs, streams, before, between, result1);
    var left := SplitLines(C.ReadResultData(result1), end, ReadingFails(result1));
    ghost var after := between;
    if ReadingFails(result1) && left == [] {
      var reason := io.GetCLocaleErrnoText(C.IOErrorErrno(result1.e));
      assert reason == ErrorReason(result1.e);
      report := Rejected(FileErrorText(raw.operands[0], reason), 1);
    } else {
      var result2 := Read(inputs[1], io);
      after := io.stdin();
      assert InputRead(inputs[1], fs, streams, between, after, result2);
      var right := SplitLines(C.ReadResultData(result2), end, ReadingFails(result2));
      report := Merge(raw, left, right, result1, result2, io);
      assert io.stdin() == after;
    }
    assert SecondRead(raw, fs, streams, between, result1, left, after, report);
  }

  method Prepare(raw: CommCmdRaw, io: BenchIO.IO) returns (report: Report)
    modifies io.stdinRegion
    ensures PreparedSpec(raw, io, report)
  {
    hide RunSpec, Unread, Conflicting;
    if !Conflicting(raw.delimiters) && raw.mode.ModeRun? && |raw.operands| == 2 && raw.operands != ["-", "-"] {
      report := Run(raw, io);
    } else {
      report := Unread(raw);
    }
  }

  method Print(report: Report, io: BenchIO.IO) returns (exit: int)
    modifies io.stdoutRegion, io.stderrRegion
    ensures Emitted(io, report, OnWriteError, exit)
  {
    var output := Output(report.parts);
    var committed: nat, outErr := 0, 0;
    var reason := "";
    if output != [] {
      var result := io.WriteStdout(output);
      committed, outErr := C.WriteResultCommitted(result), C.ResultErrno(result);
      reason := io.GetCLocaleErrnoText(outErr);
    }
    var errors := ErrorOutput(report.parts, OnWriteError, committed, outErr, reason);
    var errCommitted: nat, errErr := 0, 0;
    if errors != [] {
      var result := io.WriteStderr(errors);
      errCommitted, errErr := C.WriteResultCommitted(result), C.ResultErrno(result);
    }
    exit := if outErr != 0 || errErr != 0 then OnWriteError.exit else report.exit;
    assert StdoutWritten(old(io.stdout()), io.trustedStreams(), io.stdout(), output, committed, outErr);
    assert StderrWritten(old(io.stderr()), io.trustedStreams(), io.stderr(),
                         ErrorOutput(report.parts, OnWriteError, committed, outErr, C.CLocaleErrnoTextResult(outErr)),
                         errCommitted, errErr);
  }

  method RunCore(raw: CommCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.stdinRegion, io.stdoutRegion, io.stderrRegion
    ensures PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  {
    hide PreparedSpec;
    var prepared := Prepare(raw, io);
    report := prepared;
    exit := Print(prepared, io);
    assert PreparedSpec(raw, io, report);
  }
}
