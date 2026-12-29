include "JoinDataSpec.dfy"
include "../../../core/Emission.dfy"
include "../../../core/InputFiles.dfy"

module JoinSpec {
  import BenchIO
  import C = IOContract
  import CliText
  import Decimal
  import Errnos
  import Result = Results
  import StringEscaping
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened Emission
  import opened InputFiles
  import opened JoinArgsSpec
  import opened JoinDataSpec
  import opened JoinSchema
  import opened Sequences

  function HelpText(): Bytes
  {
    "Usage: join [OPTION]... FILE1 FILE2\n"
    + "For each pair of input lines with identical join fields, write a line to\n"
    + "standard output.  The default join field is the first, delimited by blanks.\n"
    + "\n"
    + "When FILE1 or FILE2 (not both) is -, read standard input.\n"
    + "  -a FILENUM\n"
    + "         also print unpairable lines from file FILENUM,\n"
    + "         where FILENUM is 1 or 2, corresponding to FILE1 or FILE2\n"
    + "  -e STRING\n"
    + "         replace missing (empty) input fields with STRING;\n"
    + "         I.e., missing fields specified with '-12jo' options\n"
    + "  -i, --ignore-case\n"
    + "         ignore differences in case when comparing fields\n"
    + "  -j FIELD\n"
    + "         equivalent to '-1 FIELD -2 FIELD'\n"
    + "  -o FORMAT\n"
    + "         obey FORMAT while constructing output line\n"
    + "  -t CHAR\n"
    + "         use CHAR as input and output field separator\n"
    + "  -v FILENUM\n"
    + "         like -a FILENUM, but suppress joined output lines\n"
    + "  -1 FIELD\n"
    + "         join on this FIELD of file 1\n"
    + "  -2 FIELD\n"
    + "         join on this FIELD of file 2\n"
    + "      --check-order\n"
    + "         check that the input is correctly sorted, even\n"
    + "         if all input lines are pairable\n"
    + "      --nocheck-order\n"
    + "         do not check that the input is correctly sorted\n"
    + "      --header\n"
    + "         treat the first line in each file as field headers,\n"
    + "         print them without trying to pair them\n"
    + "  -z, --zero-terminated\n"
    + "         line delimiter is NUL, not newline\n"
    + "      --help\n"
    + "         display this help and exit\n"
    + "      --version\n"
    + "         output version information and exit\n"
    + "\n"
    + "Unless -t CHAR is given, leading blanks separate fields and are ignored,\n"
    + "else fields are separated by CHAR.  Any FIELD is a field number counted\n"
    + "from 1.  FORMAT is one or more comma or blank separated specifications,\n"
    + "each being 'FILENUM.FIELD' or '0'.  Default FORMAT outputs the join field,\n"
    + "the remaining fields from FILE1, the remaining fields from FILE2, all\n"
    + "separated by CHAR.  If FORMAT is the keyword 'auto', then the first\n"
    + "line of each file determines the number of fields output for each line.\n"
    + "\n"
    + "Important: FILE1 and FILE2 must be sorted on the join fields.\n"
    + "E.g., use \"sort -k 1b,1\" if 'join' has no options,\n"
    + "or use \"join -t ''\" if 'sort' has no options.\n"
    + "Comparisons honor the rules specified by 'LC_COLLATE'.\n"
    + "If the input is not sorted and some lines cannot be joined, a\n"
    + "warning message will be given.\n"
    + "\n"
    + "Report bugs to: bug-coreutils@gnu.org\n"
    + "GNU coreutils home page: <https://www.gnu.org/software/coreutils/>\n"
    + "General help using GNU software: <https://www.gnu.org/gethelp/>\n"
    + "Report any translation bugs to <https://translationproject.org/team/>\n"
    + "Full documentation <https://www.gnu.org/software/coreutils/join>\n"
    + "or available locally via: info '(coreutils) join invocation'\n"
  }

  function VersionText(): Bytes
  {
    "join (GNU coreutils) 9.10.13-2cf49\n"
    + "Copyright (C) 2026 Free Software Foundation, Inc.\n"
    + "License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.\n"
    + "This is free software: you are free to change and redistribute it.\n"
    + "There is NO WARRANTY, to the extent permitted by law.\n"
    + "\n"
    + "Written by Mike Haertel.\n"
  }


  const OnWriteError := OutputFailure("join: write error", 1, AtNextOutput)

  function FileErrorText(operand: string, reason: string): Bytes
  {
    "join: " + StringEscaping.SpecQuoteFBytes(Utf8.Encode(operand)) + ": " + Utf8.Encode(reason) + "\n"
  }

  function ReadErrorText(reason: string): Bytes
  {
    "join: read error: " + Utf8.Encode(reason) + "\n"
  }

  // The message has a reason if errno still holds the range error of a number.
  function BothStdinText(rangeError: bool, reason: string): Bytes
  {
    if rangeError then "join: both files cannot be standard input: " + Utf8.Encode(reason) + "\n"
    else "join: both files cannot be standard input\n"
  }

  // The part of a line that "%.*s" shows: up to a NUL and at most INT_MAX bytes.
  predicate Shown(line: Bytes, shown: Bytes)
  {
    |shown| <= |line| && |shown| <= 2147483647 && shown == line[..|shown|] && '\0' !in shown &&
    (|shown| == |line| || |shown| == 2147483647 || line[|shown|] == '\0')
  }

  function DisorderText(operand: string, number: nat, shown: Bytes): Bytes
  {
    "join: " + Utf8.Encode(operand) + ":" + Utf8.Encode(Decimal.NatText(number)) + ": is not sorted: " + shown + "\n"
  }

  const UnsortedText: Bytes := "join: input is not in sorted order\n"

  ghost function JoinOptions(raw: JoinCmdRaw): Options
  {
    var args := raw.args;
    var split := SplitAt(args);
    var fillers := FillerTexts(args);
    Options(
      JoinIndex(args, 1), JoinIndex(args, 2), raw.ignoreCase, split, OutputSeparator(args),
      if fillers == [] then [] else Utf8.Encode(fillers[0]),
      if raw.zero then '\0' else '\n',
      exists p | 0 <= p < |args| :: args[p].Unpairable? && FileNumber(args[p].text) == 1,
      exists p | 0 <= p < |args| :: args[p].Unpairable? && FileNumber(args[p].text) == 2,
      !exists p | 0 <= p < |args| :: args[p].Unpairable? && args[p].suppress,
      raw.header, Format("auto") in args, Columns(args, |args|), raw.order)
  }

  // ---- The order of the reads ----

  // GNU reads in stages: stage -2 the first line of each file, stage -1 with --header the second ones, and stage
  // b >= 0 the lines that follow the lines of block b, those of file 1 first. Reading line |lines| finds the end.
  datatype Read = Read(stage: int, side: nat, line: nat)

  predicate Before(a: Read, b: Read)
  {
    a.stage < b.stage || (a.stage == b.stage && (a.side < b.side || (a.side == b.side && a.line < b.line)))
  }

  // The two files as join takes them apart, with their blocks and whether a read failed.
  datatype Merge = Merge(left: seq<Line>, right: seq<Line>, tiles: seq<Tile>, failed1: bool, failed2: bool)

  function LinesAt(m: Merge, side: nat): seq<Line>
  {
    if side == 1 then m.left else m.right
  }

  predicate Holds(t: Tile, side: nat, line: int)
  {
    if side == 1 then t.l <= line < t.le else t.r <= line < t.re
  }

  predicate IsRead(o: Options, m: Merge, q: Read)
  {
    (q.side == 1 || q.side == 2) && q.line <= |LinesAt(m, q.side)| &&
    if q.line == 0 then q.stage == -2
    else if o.header && q.line == 1 then q.stage == -1
    else 0 <= q.stage < |m.tiles| && Holds(m.tiles[q.stage], q.side, q.line - 1)
  }

  // Block b is in the merge: both files still had a line. After the merge one file is read alone.
  predicate Merging(m: Merge, b: int)
    requires 0 <= b < |m.tiles|
  {
    m.tiles[b].l < |m.left| && m.tiles[b].r < |m.right|
  }

  // ---- Disorder warnings ----

  // The line of read `q` sorts before the one that it follows, and GNU checks it: with --check-order always,
  // by default once a block of the merge had a line without a partner. The line after a header is not checked.
  predicate Disorder(o: Options, m: Merge, q: Read)
    requires IsRead(o, m, q)
  {
    var lines := LinesAt(m, q.side);
    o.order != NoCheckOrder && 0 < q.line < |lines| && !(o.header && q.line == 1) &&
    Less(Key(o, q.side, lines[q.line]), Key(o, q.side, lines[q.line - 1])) &&
    (o.order == CheckOrder || exists b | 0 <= b < q.stage && b < |m.tiles| :: Merging(m, b) && !Pair(m.tiles[b]))
  }

  // join warns about a file once: at its first such line.
  ghost predicate Warns(o: Options, m: Merge, q: Read)
  {
    IsRead(o, m, q) && Disorder(o, m, q) &&
    forall p: Read | IsRead(o, m, p) && p.side == q.side && p.line < q.line :: !Disorder(o, m, p)
  }

  ghost predicate WarnedInMerge(o: Options, m: Merge, side: nat)
  {
    exists q: Read :: Warns(o, m, q) && q.side == side && 0 <= q.stage < |m.tiles| && Merging(m, q.stage)
  }

  // GNU gets to read `q` unless the run stops first. After the merge it reads the rest of a file for -a or -v,
  // and else only to look for disorder that it has not reported for both files: the first of these reads always,
  // the following ones until it has warned about the file.
  ghost predicate Performed(o: Options, m: Merge, q: Read)
    requires IsRead(o, m, q)
  {
    q.stage < 0 || Merging(m, q.stage) || (if q.side == 1 then o.unpaired1 else o.unpaired2) ||
    (o.order != NoCheckOrder && !(WarnedInMerge(o, m, 1) && WarnedInMerge(o, m, 2)) &&
     ((forall b | 0 <= b < q.stage :: Merging(m, b)) ||
      forall p: Read | p.side == q.side && p.line < q.line :: !Warns(o, m, p)))
  }

  // ---- The end of the run ----

  // A read at which join ends at once: one that failed, or with --check-order the first disorder.
  ghost predicate Fatal(o: Options, m: Merge, q: Read)
  {
    IsRead(o, m, q) && Performed(o, m, q) &&
    ((q.line == |LinesAt(m, q.side)| && (if q.side == 1 then m.failed1 else m.failed2)) ||
     (o.order == CheckOrder && Warns(o, m, q)))
  }

  ghost predicate Stops(o: Options, m: Merge, stop: Read)
  {
    Fatal(o, m, stop) && forall q: Read | Fatal(o, m, q) :: !Before(q, stop)
  }

  // The run got past read `q`, or ended there.
  ghost predicate Reached(o: Options, m: Merge, q: Read)
  {
    forall stop: Read | Stops(o, m, stop) :: !Before(stop, q)
  }

  // The warning that join prints at read `q`.
  ghost predicate Warned(o: Options, m: Merge, q: Read)
  {
    Warns(o, m, q) && Performed(o, m, q) && Reached(o, m, q)
  }

  // ---- The report ----

  // ---- What a merge prints ----

  ghost predicate StopsNotBefore(o: Options, m: Merge, b: int)
  {
    forall stop: Read | Stops(o, m, stop) :: b <= stop.stage
  }

  // The header is printed once the first lines of both files are read.
  ghost function Header(o: Options, m: Merge): Bytes
  {
    if StopsNotBefore(o, m, -1) then HeaderText(o, m.left, m.right) else []
  }

  // A single line is printed before the next line is read, so also when that read ends the run.
  ghost function BeforeReads(o: Options, m: Merge, b: nat): Bytes
    requires b < |m.tiles|
  {
    var t := m.tiles[b];
    if InFiles(t, m.left, m.right) && !Pair(t) && StopsNotBefore(o, m, b) then TileText(o, m.left, m.right, t) else []
  }

  // The pairs of a block are printed after the reads of its stage.
  ghost function AfterReads(o: Options, m: Merge, b: nat): Bytes
    requires b < |m.tiles|
  {
    var t := m.tiles[b];
    if InFiles(t, m.left, m.right) && Pair(t) && StopsNotBefore(o, m, b + 1) then TileText(o, m.left, m.right, t) else []
  }

  // The output of the header and the first n blocks.
  ghost function Blocks(o: Options, m: Merge, n: nat): Bytes
    requires n <= |m.tiles|
  {
    var texts: seq<Bytes> := seq(n, b requires 0 <= b < n => BeforeReads(o, m, b) + AfterReads(o, m, b));
    Header(o, m) + Concat(texts)
  }

  // The warnings of the run in print order; there is at most one for each file.
  ghost predicate Warnings(o: Options, m: Merge, warnings: seq<Read>)
  {
    (forall q: Read :: q in warnings <==> Warned(o, m, q)) &&
    forall i, j | 0 <= i < j < |warnings| :: Before(warnings[i], warnings[j])
  }

  ghost predicate WarningText(m: Merge, files: seq<string>, q: Read, text: Bytes)
    requires |files| == 2
  {
    (q.side == 1 || q.side == 2) && q.line < |LinesAt(m, q.side)| &&
    exists shown: Bytes :: Shown(LinesAt(m, q.side)[q.line].text, shown) &&
                           text == DisorderText(files[q.side - 1], q.line + 1, shown)
  }

  // The run ended at a read of `side` that failed.
  ghost predicate FailedAt(o: Options, m: Merge, side: nat)
  {
    exists stop: Read :: Stops(o, m, stop) && stop.side == side && stop.line == |LinesAt(m, side)|
  }

  predicate ReadingFails(result: IOResult<Bytes>)
  {
    result.Err? && C.ReadResultStage(result) != CloseFailed
  }

  predicate ClosingFails(result: IOResult<Bytes>)
  {
    result.Err? && C.ReadResultStage(result) == CloseFailed
  }

  // How the run ends: after a failed read join says so, and a fatal disorder was its last word. Otherwise it
  // closes both files and then reports disorder.
  ghost function Ending(o: Options, m: Merge, files: seq<string>, first: IOResult<Bytes>, second: IOResult<Bytes>): Bytes
    requires |files| == 2
  {
    if FailedAt(o, m, 1) && first.Err? then ReadErrorText(ErrorReason(first.e))
    else if FailedAt(o, m, 2) && second.Err? then ReadErrorText(ErrorReason(second.e))
    else if exists stop: Read :: Stops(o, m, stop) then []
    else if first.Err? && ClosingFails(first) then FileErrorText(files[0], ErrorReason(first.e))
    else if second.Err? && ClosingFails(second) then FileErrorText(files[1], ErrorReason(second.e))
    else if exists q: Read :: Warned(o, m, q) then UnsortedText
    else []
  }

  // The output is cut into `chunks` where the warnings come: the warning of a read follows the output that join
  // printed before the reads of its stage. The closing line follows all output.
  ghost predicate CutReport(
    o: Options, m: Merge, files: seq<string>, first: IOResult<Bytes>, second: IOResult<Bytes>,
    warnings: seq<Read>, chunks: seq<Bytes>, report: Report
  )
    requires |files| == 2
  {
    Warnings(o, m, warnings) && |chunks| == |warnings| + 1 && Concat(chunks) == Blocks(o, m, |m.tiles|) &&
    |report.parts| == 2 * |warnings| + 2 &&
    (forall i: nat | i < |warnings| ::
       0 <= warnings[i].stage < |m.tiles| &&
       Concat(chunks[..i + 1]) == Blocks(o, m, warnings[i].stage) + BeforeReads(o, m, warnings[i].stage) &&
       report.parts[2 * i] == Out(chunks[i]) && report.parts[2 * i + 1].Diag? &&
       WarningText(m, files, warnings[i], report.parts[2 * i + 1].text)) &&
    report.parts[2 * |warnings|] == Out(chunks[|warnings|]) &&
    report.parts[2 * |warnings| + 1] == Diag(Ending(o, m, files, first, second)) &&
    report.exit ==
    if (exists q: Read :: Fatal(o, m, q)) || ClosingFails(first) || ClosingFails(second) || warnings != []
    then 1 else 0
  }

  ghost predicate MergeReport(
    o: Options, m: Merge, files: seq<string>, first: IOResult<Bytes>, second: IOResult<Bytes>, report: Report
  )
    requires |files| == 2
  {
    exists warnings: seq<Read>, chunks: seq<Bytes> :: CutReport(o, m, files, first, second, warnings, chunks, report)
  }

  // ---- The run ----

  // The lines of one file as far as they were read.
  ghost predicate LinesRead(o: Options, result: IOResult<Bytes>, lines: seq<Line>)
  {
    LinesOf(C.ReadResultData(result), o.delimiter, ReadingFails(result),
            seq(|lines|, i requires 0 <= i < |lines| => lines[i].text)) &&
    forall i: nat | i < |lines| :: FieldsOf(lines[i].text, o.split, lines[i].fields)
  }

  ghost predicate Joined(
    o: Options, files: seq<string>, first: IOResult<Bytes>, second: IOResult<Bytes>, report: Report
  )
    requires |files| == 2
  {
    exists left: seq<Line>, right: seq<Line>, tiles: seq<Tile> ::
      LinesRead(o, first, left) && LinesRead(o, second, right) && Tiles(o, left, right, tiles) &&
      MergeReport(o, Merge(left, right, tiles, ReadingFails(first), ReadingFails(second)), files, first, second, report)
  }

  // GNU opens a file with a name; standard input is open already.
  ghost function Opening(fs: FileSystem, streams: TrustedStreamRequest -> TrustedStreamResult, before: InputState,
                         operand: string): IOResult<Bytes>
  {
    if operand == "-" then Result.Ok([]) else C.ObservedOpenReadFileResultFields(fs, before, streams, operand)
  }

  function AfterOpening(before: InputState, operand: string): InputState
  {
    if operand == "-" then before else C.InputAfterFileRead(before)
  }

  predicate CannotOpen(result: IOResult<Bytes>)
  {
    result.Err? && C.ReadResultStage(result) == OpenFailed
  }

  // The file that fails its first read gives no line, so join ends before it reads the second.
  predicate FirstReadFails(delimiter: RawByte, result: IOResult<Bytes>)
  {
    ReadingFails(result) && delimiter !in C.ReadResultData(result)
  }

  // The model reads a whole file at once, the first file before the second.
  ghost predicate ReadRun(
    o: Options, files: seq<string>, fs: FileSystem, streams: TrustedStreamRequest -> TrustedStreamResult,
    before: InputState, first: IOResult<Bytes>, middle: InputState, after: InputState, report: Report
  )
    requires |files| == 2
  {
    var inputs := InputsOf(files);
    InputRead(inputs[0], fs, streams, before, middle, first) &&
    if FirstReadFails(o.delimiter, first) then
      after.bytes == middle.bytes && report == Rejected(ReadErrorText(ErrorReason(first.e)), 1)
    else
      exists second: IOResult<Bytes>, rest: InputState ::
        InputRead(inputs[1], fs, streams, middle, rest, second) && after.bytes == rest.bytes &&
        Joined(o, files, first, second, report)
  }

  // join opens both files, refuses to take standard input twice, and then reads them.
  ghost predicate FilesRun(
    raw: JoinCmdRaw, o: Options, files: seq<string>, fs: FileSystem,
    streams: TrustedStreamRequest -> TrustedStreamResult, before: InputState, after: InputState, report: Report
  )
    requires |files| == 2
  {
    var opened1 := Opening(fs, streams, before, files[0]);
    var between := AfterOpening(before, files[0]);
    var opened2 := Opening(fs, streams, between, files[1]);
    var start := AfterOpening(between, files[1]);
    if CannotOpen(opened1) then
      after.bytes == before.bytes && report == Rejected(FileErrorText(files[0], ErrorReason(opened1.e)), 1)
    else if CannotOpen(opened2) then
      after.bytes == before.bytes && report == Rejected(FileErrorText(files[1], ErrorReason(opened2.e)), 1)
    else if files[0] == "-" && files[1] == "-" then
      after.bytes == before.bytes &&
      report == Rejected(BothStdinText(RangeErrorLeft(raw.args), C.CLocaleErrnoTextResult(Errnos.ERANGE)), 1)
    else
      exists first: IOResult<Bytes>, middle: InputState :: ReadRun(o, files, fs, streams, start, first, middle, after, report)
  }

  // The files are the two operands that are not taken as values, in their order.
  ghost predicate FileOperands(args: seq<Arg>, first: nat, second: nat)
  {
    first < second && IsFile(args, first) && IsFile(args, second) && FileSet(args) == {first, second}
  }

  twostate predicate PreparedSpec(raw: JoinCmdRaw, io: BenchIO.IO, report: Report)
    reads io.stdinRegion
  {
    var args := raw.args;
    var fault := ArgumentFault(args);
    if fault != [] then
      io.stdin().bytes == old(io.stdin()).bytes && report == Rejected(fault, 1)
    else if raw.errors != [] then
      io.stdin().bytes == old(io.stdin()).bytes &&
      report == Rejected(CliText.ParseErrorText("join", raw.errors[0]), 1)
    else if !raw.mode.ModeRun? then
      io.stdin().bytes == old(io.stdin()).bytes &&
      report == Printed(if raw.mode.ModeHelp? then HelpText() else VersionText(), 0)
    else if |FileSet(args)| < 2 then
      io.stdin().bytes == old(io.stdin()).bytes && report == Rejected(MissingOperandText(raw, |FileSet(args)|), 1)
    else if LateFault(args) != [] then
      io.stdin().bytes == old(io.stdin()).bytes && report == Rejected(LateFault(args), 1)
    else
      exists first: nat, second: nat | FileOperands(args, first, second) ::
        FilesRun(raw, JoinOptions(raw), [args[first].text, args[second].text], old(io.fs()), old(io.trustedStreams()),
                 old(io.stdin()), io.stdin(), report)
  }

  twostate predicate Spec(raw: JoinCmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdinRegion, io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  }
}
