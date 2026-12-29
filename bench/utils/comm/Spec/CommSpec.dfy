include "CommSchema.dfy"
include "../../../core/CliText.dfy"
include "../../../core/Decimal.dfy"
include "../../../core/Emission.dfy"
include "../../../core/InputFiles.dfy"
include "../../../core/Sequences.dfy"
include "../../../core/StringEscaping.dfy"

// GNU comm in the C locale. It merges the lines of two files: each row of output takes the lower of the two next
// lines, or both if they are equal. Input that is not sorted is merged in the same way.
module CommSpec {
  import BenchIO
  import C = IOContract
  import CliText
  import Decimal
  import StringEscaping
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened CommSchema
  import opened Emission
  import opened InputFiles
  import opened Sequences

  function HelpText(): BenchWorld.Bytes
  {
    "Usage: comm [OPTION]... FILE1 FILE2\n"
    + "Compare sorted files FILE1 and FILE2 line by line.\n"
    + "\n"
    + "When FILE1 or FILE2 (not both) is -, read standard input.\n"
    + "\n"
    + "With no options, produce three-column output.  Column one contains\n"
    + "lines unique to FILE1, column two contains lines unique to FILE2,\n"
    + "and column three contains lines common to both files.\n"
    + "  -1     suppress column 1 (lines unique to FILE1)\n"
    + "  -2     suppress column 2 (lines unique to FILE2)\n"
    + "  -3     suppress column 3 (lines that appear in both files)\n"
    + "      --check-order\n"
    + "         check that the input is correctly sorted,\n"
    + "         even if all input lines are pairable\n"
    + "      --nocheck-order\n"
    + "         do not check that the input is correctly sorted\n"
    + "      --output-delimiter=STR\n"
    + "         separate columns with STR\n"
    + "      --total\n"
    + "         output a summary\n"
    + "  -z, --zero-terminated\n"
    + "         line delimiter is NUL, not newline\n"
    + "      --help\n"
    + "         display this help and exit\n"
    + "      --version\n"
    + "         output version information and exit\n"
    + "\n"
    + "Comparisons honor the rules specified by 'LC_COLLATE'.\n"
    + "\n"
    + "Examples:\n"
    + "  comm -12 file1 file2  Print only lines present in both file1 and file2.\n"
    + "  comm -3 file1 file2  Print lines in file1 not in file2, and vice versa.\n"
    + "\n"
    + "Report bugs to: bug-coreutils@gnu.org\n"
    + "GNU coreutils home page: <https://www.gnu.org/software/coreutils/>\n"
    + "General help using GNU software: <https://www.gnu.org/gethelp/>\n"
    + "Report any translation bugs to <https://translationproject.org/team/>\n"
    + "Full documentation <https://www.gnu.org/software/coreutils/comm>\n"
    + "or available locally via: info '(coreutils) comm invocation'\n"
  }

  function VersionText(): BenchWorld.Bytes
  {
    "comm (GNU coreutils) 9.10.13-2cf49\n"
    + "Copyright (C) 2026 Free Software Foundation, Inc.\n"
    + "License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.\n"
    + "This is free software: you are free to change and redistribute it.\n"
    + "There is NO WARRANTY, to the extent permitted by law.\n"
    + "\n"
    + "Written by Richard M. Stallman and David MacKenzie.\n"
  }

  const OnWriteError := OutputFailure("comm: write error", 1, AtNextOutput)

  function MissingOperandText(operands: seq<string>): Bytes
    requires |operands| < 2
  {
    (if operands == [] then "comm: missing operand\n"
     else "comm: missing operand after " + StringEscaping.SpecLocaleQuoteBytes(Utf8.Encode(operands[0])) + "\n") +
    CliText.TryHelpText("comm")
  }

  function ExtraOperandText(operand: string): Bytes
  {
    "comm: extra operand " + StringEscaping.SpecLocaleQuoteBytes(Utf8.Encode(operand)) + "\n" +
    CliText.TryHelpText("comm")
  }

  // The diagnostic for a file that cannot be opened, read or closed.
  function FileErrorText(operand: string, reason: string): Bytes
  {
    "comm: " + StringEscaping.SpecQuoteFBytes(Utf8.Encode(operand)) + ": " + Utf8.Encode(reason) + "\n"
  }

  // The byte that ends a line of the inputs and of the output.
  function LineEnd(raw: CommCmdRaw): RawByte
  {
    if raw.zeroTerminated then 0 as char else '\n'
  }

  // GNU refuses a value of --output-delimiter that differs from the first one.
  predicate Conflicting(delimiters: seq<string>)
  {
    exists i | 0 < i < |delimiters| :: delimiters[i] != delimiters[0]
  }

  // The text between two columns: a TAB, or the value of --output-delimiter, which is the same each time it is
  // given in a run that reads the files. An empty value gives a NUL byte.
  function Separator(raw: CommCmdRaw): Bytes
  {
    if raw.delimiters == [] then "\t"
    else if raw.delimiters[0] == "" then "\0"
    else Utf8.Encode(raw.delimiters[0])
  }

  function Terminated(lines: seq<Bytes>, end: RawByte): Bytes
  {
    Concat<RawByte>(seq(|lines|, i requires 0 <= i < |lines| => lines[i] + [end]))
  }

  // A file was not opened or a read failed, so the data ends where the failure was.
  predicate ReadingFails(result: IOResult<Bytes>)
  {
    result.Err? && C.ReadResultStage(result) != CloseFailed
  }

  // All data was read and the close failed. GNU closes both files after the merge, FILE1 first.
  predicate ClosingFails(result: IOResult<Bytes>)
  {
    result.Err? && C.ReadResultStage(result) == CloseFailed
  }

  // The lines of the data that was read. `end` ends a line, and text after the last one is a line too, unless the
  // read failed there.
  ghost predicate LinesRead(data: Bytes, end: RawByte, failed: bool, lines: seq<Bytes>)
  {
    exists ended: seq<Bytes>, rest: Bytes ::
      (forall line | line in ended :: end !in line) && end !in rest &&
      data == Terminated(ended, end) + rest &&
      lines == ended + (if rest == [] || failed then [] else [rest])
  }

  // The order of byte strings.
  predicate Before(x: Bytes, y: Bytes)
  {
    y != [] && (x == [] || x[0] < y[0] || (x[0] == y[0] && Before(x[1..], y[1..])))
  }

  // What a row takes: a line of FILE1 only, a line of FILE2 only, or one line of each that are equal.
  datatype Column = First | Second | Both

  // The number of lines of each file that the rows `columns` took.
  function Used1(columns: seq<Column>): int
  {
    |columns| - multiset(columns)[Second]
  }

  function Used2(columns: seq<Column>): int
  {
    |columns| - multiset(columns)[First]
  }

  // With `i` lines of FILE1 and `j` lines of FILE2 taken, the next row takes the lower of the two next lines,
  // or both if they are equal.
  predicate Takes(left: seq<Bytes>, right: seq<Bytes>, i: int, j: int, column: Column)
  {
    0 <= i && 0 <= j &&
    match column
    case First => i < |left| && (j >= |right| || Before(left[i], right[j]))
    case Second => j < |right| && (i >= |left| || Before(right[j], left[i]))
    case Both => i < |left| && j < |right| && left[i] == right[j]
  }

  // The text of a row. A column that is not suppressed puts a separator before each column after it.
  function RowText(raw: CommCmdRaw, column: Column, line: Bytes): Bytes
  {
    var before1 := if raw.hide1 then [] else Separator(raw);
    var before2 := if raw.hide2 then [] else Separator(raw);
    match column
    case First => if raw.hide1 then [] else line + [LineEnd(raw)]
    case Second => if raw.hide2 then [] else before1 + line + [LineEnd(raw)]
    case Both => if raw.hide3 then [] else before1 + before2 + line + [LineEnd(raw)]
  }

  // The rows take the lines of both files up to the last ones. If a read failed, the run ends where all lines of
  // that file are taken.
  ghost predicate Merged(
    raw: CommCmdRaw, left: seq<Bytes>, right: seq<Bytes>, failed1: bool, failed2: bool,
    columns: seq<Column>, rows: seq<Bytes>
  )
  {
    |rows| == |columns| &&
    (forall t: nat | t < |columns| ::
       var i, j := Used1(columns[..t]), Used2(columns[..t]);
       (failed1 ==> i < |left|) && (failed2 ==> j < |right|) && Takes(left, right, i, j, columns[t]) &&
       rows[t] == RowText(raw, columns[t], if columns[t] == First then left[i] else right[j])) &&
    var i, j := Used1(columns), Used2(columns);
    (failed1 && i == |left|) || (failed2 && j == |right|) || (i == |left| && j == |right|)
  }

  // GNU compares line `k` of a file, once it is taken, with the line after it, or, if it is the last line,
  // with the line before it.
  predicate Descending(lines: seq<Bytes>, k: int)
  {
    0 <= k < |lines| &&
    if k + 1 < |lines| then Before(lines[k + 1], lines[k]) else 0 < k && Before(lines[k], lines[k - 1])
  }

  // GNU checks the order only after it has met a line that is not common to both files. After the last row of
  // `done` it checks the files that the row took a line of, FILE1 first. A failed read of FILE1 ends the run before
  // FILE2 is checked.
  predicate Unsorted1(left: seq<Bytes>, done: seq<Column>)
    requires done != []
  {
    (exists column | column in done :: column != Both) &&
    done[|done| - 1] != Second && Descending(left, Used1(done) - 1)
  }

  predicate Unsorted2(left: seq<Bytes>, right: seq<Bytes>, failed1: bool, done: seq<Column>)
    requires done != []
  {
    (exists column | column in done :: column != Both) &&
    done[|done| - 1] != First && !(failed1 && Used1(done) == |left|) && Descending(right, Used2(done) - 1)
  }

  // GNU warns once for each file, after the row that shows the disorder. `at` is the number of rows before the
  // warning, or 0 without a warning.
  ghost predicate Warning1At(left: seq<Bytes>, columns: seq<Column>, at: nat)
  {
    at <= |columns| && (at > 0 ==> Unsorted1(left, columns[..at])) &&
    forall t: nat | 0 < t <= |columns| && (at == 0 || t < at) :: !Unsorted1(left, columns[..t])
  }

  ghost predicate Warning2At(left: seq<Bytes>, right: seq<Bytes>, failed1: bool, columns: seq<Column>, at: nat)
  {
    at <= |columns| && (at > 0 ==> Unsorted2(left, right, failed1, columns[..at])) &&
    forall t: nat | 0 < t <= |columns| && (at == 0 || t < at) :: !Unsorted2(left, right, failed1, columns[..t])
  }

  // --total counts the rows of each column, also of a suppressed one.
  function TotalText(raw: CommCmdRaw, columns: seq<Column>): Bytes
  {
    if !raw.total then []
    else
      Utf8.Encode(Decimal.NatText(multiset(columns)[First])) + Separator(raw) +
      Utf8.Encode(Decimal.NatText(multiset(columns)[Second])) + Separator(raw) +
      Utf8.Encode(Decimal.NatText(multiset(columns)[Both])) + Separator(raw) + "total" + [LineEnd(raw)]
  }

  // GNU prints the total line without checking for a failed write. So the line belongs to the last of the three
  // texts that has output, or to the first one if none has.
  function WithTotal(texts: seq<Bytes>, total: Bytes): seq<Bytes>
    requires |texts| == 3
    ensures |WithTotal(texts, total)| == 3
  {
    if texts[2] != [] then [texts[0], texts[1], texts[2] + total]
    else if texts[1] != [] then [texts[0], texts[1] + total, texts[2]]
    else [texts[0] + total, texts[1], texts[2]]
  }

  // The report of the merge of `left` and `right`: the rows, the two warnings in their places, and then the end of
  // the run. A failed read ends it with the diagnostic of that file. A failed close gives no total line and ends it
  // with the diagnostic of the first file that cannot be closed. Else the total line and the message about unsorted
  // input follow.
  ghost predicate Compared(
    raw: CommCmdRaw, left: seq<Bytes>, right: seq<Bytes>, result1: IOResult<Bytes>, result2: IOResult<Bytes>,
    report: Report
  )
    requires |raw.operands| == 2
  {
    exists columns: seq<Column>, rows: seq<Bytes>, at1: nat, at2: nat ::
      Merged(raw, left, right, ReadingFails(result1), ReadingFails(result2), columns, rows) &&
      Warning1At(left, columns, at1) && Warning2At(left, right, ReadingFails(result1), columns, at2) &&
      var warning1 := if at1 == 0 then [] else "comm: file 1 is not in sorted order\n";
      var warning2 := if at2 == 0 then [] else "comm: file 2 is not in sorted order\n";
      var early, late := if at1 <= at2 then at1 else at2, if at1 <= at2 then at2 else at1;
      var broken1 := ReadingFails(result1) && Used1(columns) == |left|;
      var broken2 := ReadingFails(result2) && Used2(columns) == |right|;
      var texts := [Concat(rows[..early]), Concat(rows[early..late]), Concat(rows[late..])];
      var failed := broken1 || broken2 || ClosingFails(result1) || ClosingFails(result2);
      var written := if failed then texts else WithTotal(texts, TotalText(raw, columns));
      var last :=
        if broken1 then FileErrorText(raw.operands[0], ErrorReason(result1.e))
        else if broken2 then FileErrorText(raw.operands[1], ErrorReason(result2.e))
        else if ClosingFails(result1) then FileErrorText(raw.operands[0], ErrorReason(result1.e))
        else if ClosingFails(result2) then FileErrorText(raw.operands[1], ErrorReason(result2.e))
        else if at1 == 0 && at2 == 0 then []
        else "comm: input is not in sorted order\n";
      report == Report([Out(written[0]), Diag(if at1 <= at2 then warning1 else warning2),
                        Out(written[1]), Diag(if at1 <= at2 then warning2 else warning1),
                        Out(written[2]), Diag(last)],
                       if failed || at1 > 0 || at2 > 0 then 1 else 0)
  }

  // What follows when FILE1 has given `result1` with the lines `left` and has left standard input as `between`.
  // If it gave no line and could not be read, FILE2 is not opened. `after` is what is left of standard input.
  ghost predicate SecondRead(
    raw: CommCmdRaw, fs: FileSystem, streams: TrustedStreamRequest -> TrustedStreamResult,
    between: InputState, result1: IOResult<Bytes>, left: seq<Bytes>, after: InputState, report: Report
  )
    requires |raw.operands| == 2
  {
    if ReadingFails(result1) && left == [] then
      after == between && report == Rejected(FileErrorText(raw.operands[0], ErrorReason(result1.e)), 1)
    else
      exists result2: IOResult<Bytes>, right: seq<Bytes> ::
        InputRead(InputsOf(raw.operands)[1], fs, streams, between, after, result2) &&
        LinesRead(C.ReadResultData(result2), LineEnd(raw), ReadingFails(result2), right) &&
        Compared(raw, left, right, result1, result2, report)
  }

  // FILE1 is read first, then FILE2.
  twostate predicate RunSpec(raw: CommCmdRaw, io: BenchIO.IO, report: Report)
    reads io.stdinRegion
    requires |raw.operands| == 2
  {
    exists result1: IOResult<Bytes>, between: InputState, left: seq<Bytes>, after: InputState ::
      InputRead(InputsOf(raw.operands)[0], old(io.fs()), old(io.trustedStreams()), old(io.stdin()), between, result1) &&
      LinesRead(C.ReadResultData(result1), LineEnd(raw), ReadingFails(result1), left) &&
      SecondRead(raw, old(io.fs()), old(io.trustedStreams()), between, result1, left, after, report) &&
      io.stdin().bytes == after.bytes
  }

  // The report of a run that reads no file. A second delimiter that differs ends the run where GNU reads it, so it
  // is looked at before the mode.
  function Unread(raw: CommCmdRaw): Report
  {
    if Conflicting(raw.delimiters) then Rejected("comm: multiple output delimiters specified\n", 1)
    else
      match raw.mode
      case ModeHelp => Printed(HelpText(), 0)
      case ModeVersion => Printed(VersionText(), 0)
      case ModeRun =>
        if |raw.operands| < 2 then Rejected(MissingOperandText(raw.operands), 1)
        else if |raw.operands| > 2 then Rejected(ExtraOperandText(raw.operands[2]), 1)
        else Rejected(CliText.NotSupportedText("comm", "reading standard input twice"), 1)
  }

  twostate predicate PreparedSpec(raw: CommCmdRaw, io: BenchIO.IO, report: Report)
    reads io.stdinRegion
  {
    if !Conflicting(raw.delimiters) && raw.mode.ModeRun? && |raw.operands| == 2 && raw.operands != ["-", "-"] then
      RunSpec(raw, io, report)
    else io.stdin().bytes == old(io.stdin()).bytes && report == Unread(raw)
  }

  twostate predicate Spec(raw: CommCmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdinRegion, io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  }
}
