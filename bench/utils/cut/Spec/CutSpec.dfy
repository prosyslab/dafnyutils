include "CutSchema.dfy"
include "../../../core/CliText.dfy"
include "../../../core/Emission.dfy"
include "../../../core/InputFiles.dfy"
include "../../../core/Sequences.dfy"
include "../../../core/StringEscaping.dfy"

module CutSpec {
  import BenchIO
  import C = IOContract
  import CliText
  import Errnos
  import StringEscaping
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened CutSchema
  import opened CliTypes
  import opened Emission
  import opened InputFiles
  import opened Sequences

  function HelpText(): Bytes
  {
    "Usage: cut OPTION... [FILE]...\n"
    + "Print selected parts of lines from each FILE to standard output.\n"
    + "\n"
    + "With no FILE, or when FILE is -, read standard input.\n"
    + "\n"
    + "Mandatory arguments to long options are mandatory for short options too.\n"
    + "  -b, --bytes=LIST\n"
    + "         select only these bytes\n"
    + "  -c, --characters=LIST\n"
    + "         select only these characters\n"
    + "  -d, --delimiter=DELIM\n"
    + "         use DELIM instead of TAB for field delimiter\n"
    + "  -f, --fields=LIST\n"
    + "         select only these fields;  also print any line that contains\n"
    + "         no delimiter character, unless the -s option is specified\n"
    + "  -n\n"
    + "         (ignored)\n"
    + "      --complement\n"
    + "         complement the set of selected bytes, characters or fields\n"
    + "  -s, --only-delimited\n"
    + "         do not print lines not containing delimiters\n"
    + "      --output-delimiter=STRING\n"
    + "         use STRING as the output delimiter;\n"
    + "         the default is to use the input delimiter\n"
    + "  -z, --zero-terminated\n"
    + "         line delimiter is NUL, not newline\n"
    + "      --help\n"
    + "         display this help and exit\n"
    + "      --version\n"
    + "         output version information and exit\n"
    + "\n"
    + "Use one, and only one of -b, -c or -f.  Each LIST is made up of one\n"
    + "range, or many ranges separated by commas.  Selected input is written\n"
    + "in the same order that it is read, and is written exactly once.\n"
    + "Each range is one of:\n"
    + "\n"
    + "  N     N'th byte, character or field, counted from 1\n"
    + "  N-    from N'th byte, character or field, to end of line\n"
    + "  N-M   from N'th to M'th (included) byte, character or field\n"
    + "  -M    from first to M'th (included) byte, character or field\n"
    + "\n"
    + "Report bugs to: bug-coreutils@gnu.org\n"
    + "GNU coreutils home page: <https://www.gnu.org/software/coreutils/>\n"
    + "General help using GNU software: <https://www.gnu.org/gethelp/>\n"
    + "Report any translation bugs to <https://translationproject.org/team/>\n"
    + "Full documentation <https://www.gnu.org/software/coreutils/cut>\n"
    + "or available locally via: info '(coreutils) cut invocation'\n"
  }

  function VersionText(): Bytes
  {
    "cut (GNU coreutils) 9.10.13-2cf49\n"
    + "Copyright (C) 2026 Free Software Foundation, Inc.\n"
    + "License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.\n"
    + "This is free software: you are free to change and redistribute it.\n"
    + "There is NO WARRANTY, to the extent permitted by law.\n"
    + "\n"
    + "Written by David M. Ihnat, David MacKenzie, and Jim Meyering.\n"
  }

  const OnWriteError := OutputFailure("cut: write error", 1, AtExit)

  // The line and the hint that GNU prints when it refuses the command line.
  function UsageText(message: Bytes): Bytes
  {
    "cut: " + message + "\n" + CliText.TryHelpText("cut")
  }

  function Quote(text: string): Bytes
  {
    StringEscaping.SpecLocaleQuoteBytes(Utf8.Encode(text))
  }

  // The largest position, UINTMAX_MAX. It ends an open range and a written number must be smaller.
  const MaxPosition: nat := 18446744073709551615

  predicate IsSeparator(ch: char)
  {
    ch == ',' || ch == ' ' || ch == '\t'
  }

  predicate IsDigit(ch: char)
  {
    '0' <= ch <= '9'
  }

  // The number that the digits of `text` write.
  ghost function Number(text: string): nat
  {
    if text == "" then 0
    else
      var last := text[|text| - 1];
      Number(text[..|text| - 1]) * 10 + (if IsDigit(last) then last as int - '0' as int else 0)
  }

  // The position of the first '-' in `text`, or its length.
  ghost function DashIn(text: string): nat
    ensures DashIn(text) <= |text|
  {
    if text == "" || text[0] == '-' then 0 else 1 + DashIn(text[1..])
  }

  // A list consists of items with a separator between each two. An item is N, N-, -M or N-M and names the positions
  // from FirstNamed to LastNamed.
  ghost function FirstNamed(item: string): nat
  {
    if DashIn(item) == 0 && item != "" then 1 else Number(item[..DashIn(item)])
  }

  ghost function LastNamed(item: string): nat
  {
    var dash := DashIn(item);
    if dash == |item| then Number(item)
    else if dash + 1 == |item| then MaxPosition
    else Number(item[dash + 1..])
  }

  // The start of the item that holds position `p` of the list.
  ghost function ItemStart(list: string, p: nat): nat
    requires p <= |list|
    ensures ItemStart(list, p) <= p
  {
    if p == 0 || IsSeparator(list[p - 1]) then p else ItemStart(list, p - 1)
  }

  ghost predicate IsItem(list: string, start: nat, end: nat)
  {
    start <= end <= |list| && ItemStart(list, end) == start && (end == |list| || IsSeparator(list[end]))
  }

  // The start of the digits that end at position `p`.
  ghost function DigitsStart(list: string, p: nat): nat
    requires p <= |list|
    ensures DigitsStart(list, p) <= p
  {
    if p == 0 || !IsDigit(list[p - 1]) then p else DigitsStart(list, p - 1)
  }

  // The digits at the start of `text`.
  ghost function LeadingDigits(text: string): string
  {
    if text == "" || !IsDigit(text[0]) then "" else [text[0]] + LeadingDigits(text[1..])
  }

  // What is wrong with an item that has been read to its end.
  ghost function EndFault(item: string): Bytes
  {
    var dash := DashIn(item);
    if dash == |item| then
      if Number(item) == 0 then UsageText("byte/character positions are numbered from 1") else []
    else if |item| == 1 then UsageText("invalid range with no endpoint: -")
    else if dash + 1 < |item| && Number(item[dash + 1..]) < FirstNamed(item) then UsageText("invalid decreasing range")
    else []
  }

  // What GNU says when it reaches position `p` of the list, or nothing if it reads on. It reads the list from left
  // to right and checks an item where the item ends.
  ghost function Fault(list: string, p: nat): Bytes
    requires p <= |list|
  {
    var item := list[ItemStart(list, p)..p];
    if p == |list| || IsSeparator(list[p]) then EndFault(item)
    else if list[p] == '-' then
      if '-' in item then UsageText("invalid byte or character range")
      else if item != "" && Number(item) == 0 then UsageText("byte/character positions are numbered from 1")
      else []
    else if IsDigit(list[p]) then
      if Number(list[DigitsStart(list, p)..p + 1]) < MaxPosition then []
      else
        var digits := LeadingDigits(list[DigitsStart(list, p)..]);
        UsageText("byte/character offset " + Quote(digits) + " is too large")
    else UsageText("invalid byte/character position " + Quote(list[p..]))
  }

  ghost predicate FirstFault(list: string, p: nat)
  {
    p <= |list| && Fault(list, p) != [] && forall q: nat | q < p :: Fault(list, q) == []
  }

  ghost predicate Refused(list: string)
  {
    exists p: nat | p <= |list| :: Fault(list, p) != []
  }

  // The list names position `pos`: it is in the range of one of its items.
  ghost predicate Named(list: string, pos: int)
  {
    exists start: nat, end: nat | IsItem(list, start, end) ::
      FirstNamed(list[start..end]) <= pos <= LastNamed(list[start..end])
  }

  // --complement selects the positions that the list does not name.
  ghost predicate Selected(list: string, complement: bool, pos: int)
  {
    Named(list, pos) != complement
  }

  // Whether a selected position `pos` begins a range of the selection. Ranges of the list that share a position are
  // one range, but two ranges that only touch are two. With --complement the ranges are the gaps between them.
  ghost predicate BeginsRange(list: string, complement: bool, pos: int)
  {
    if complement then Named(list, pos - 1)
    else
      !exists start: nat, end: nat | IsItem(list, start, end) ::
        FirstNamed(list[start..end]) < pos <= LastNamed(list[start..end])
  }

  // --output-delimiter="" stands for a NUL byte.
  function DelimiterBytes(value: string): Bytes
  {
    if value == "" then ['\0'] else Utf8.Encode(value)
  }

  // The output for byte `i` of a line: the byte if its position is selected. The output delimiter comes before it if
  // it begins a range and an earlier byte of the line was selected.
  ghost function Piece(list: string, complement: bool, delimiter: OptionalString, line: Bytes, i: nat): Bytes
    requires i < |line|
  {
    if !Selected(list, complement, i + 1) then []
    else if delimiter.Some? && BeginsRange(list, complement, i + 1) &&
            exists pos | 1 <= pos <= i :: Selected(list, complement, pos)
    then DelimiterBytes(delimiter.value) + [line[i]]
    else [line[i]]
  }

  ghost function Pieces(list: string, complement: bool, delimiter: OptionalString, line: Bytes): seq<Bytes>
  {
    seq(|line|, i requires 0 <= i < |line| => Piece(list, complement, delimiter, line, i))
  }

  // Each line of `data` without its terminator. GNU treats an unterminated last line like the others.
  predicate LinesOf(data: Bytes, end: RawByte, lines: seq<Bytes>)
  {
    (forall line | line in lines :: end !in line) &&
    Concat(Terminated(lines, end)) == data + (if data == [] || data[|data| - 1] == end then [] else [end])
  }

  function Terminated(lines: seq<Bytes>, end: RawByte): seq<Bytes>
  {
    seq<Bytes>(|lines|, i requires 0 <= i < |lines| => lines[i] + [end])
  }

  ghost function LineOutputs(raw: CutCmdRaw, list: string, lines: seq<Bytes>): seq<Bytes>
  {
    seq(|lines|, i requires 0 <= i < |lines| => Concat(Pieces(list, raw.complement, raw.outputDelimiter, lines[i])))
  }

  // The output for the data of one input: the selected bytes of each line and a line terminator.
  ghost predicate CutOutput(raw: CutCmdRaw, list: string, data: Bytes, output: Bytes)
  {
    var end: RawByte := if raw.zero then '\0' else '\n';
    exists lines: seq<Bytes> ::
      LinesOf(data, end, lines) && output == Concat(Terminated(LineOutputs(raw, list, lines), end))
  }

  function InputErrorText(input: Input, reason: string): Bytes
  {
    "cut: " + StringEscaping.SpecQuoteFBytes(if input.Stdin? then "-" else Utf8.Encode(input.path)) + ": " +
    Utf8.Encode(reason) + "\n"
  }

  ghost function Diagnostic(input: Input, result: IOResult<Bytes>): Bytes
  {
    if result.Err? then InputErrorText(input, ErrorReason(result.e)) else []
  }

  // The standard input descriptor was closed when the program started.
  predicate Closed(stdinFile: IOResult<StandardFile>)
  {
    stdinFile.Err? && C.IOErrorErrno(stdinFile.e) == Errnos.EBADF
  }

  // GNU closes standard input at the end if it was an input. That fails if the descriptor was never open.
  ghost function ClosingText(inputs: seq<Input>, stdinFile: IOResult<StandardFile>): Bytes
  {
    if Stdin in inputs && Closed(stdinFile)
    then InputErrorText(Stdin, C.CLocaleErrnoTextResult(Errnos.EBADF))
    else []
  }

  function ExitStatus(results: seq<IOResult<Bytes>>, closing: Bytes): int
  {
    if closing != [] || exists i | 0 <= i < |results| :: results[i].Err? then 1 else 0
  }

  // Each input gives its output, also for the data before a read error, and then its diagnostic.
  ghost predicate RunReport(
    raw: CutCmdRaw, list: string, inputs: seq<Input>, results: seq<IOResult<Bytes>>, closing: Bytes, report: Report
  )
    requires |inputs| == |results|
  {
    |report.parts| == 2 * |inputs| + 1 &&
    (forall i: nat | i < |inputs| ::
       report.parts[2 * i].Out? && CutOutput(raw, list, C.ReadResultData(results[i]), report.parts[2 * i].text) &&
       report.parts[2 * i + 1] == Diag(Diagnostic(inputs[i], results[i]))) &&
    report.parts[2 * |inputs|] == Diag(closing) &&
    report.exit == ExitStatus(results, closing)
  }

  twostate predicate PreparedSpec(raw: CutCmdRaw, io: BenchIO.IO, report: Report)
    reads io.stdinRegion
  {
    if |raw.lists| > 1 then
      io.stdin().bytes == old(io.stdin()).bytes && report == Rejected(UsageText("only one list may be specified"), 1)
    else if raw.mode.ModeHelp? then
      io.stdin().bytes == old(io.stdin()).bytes && report == Printed(HelpText(), 0)
    else if raw.mode.ModeVersion? then
      io.stdin().bytes == old(io.stdin()).bytes && report == Printed(VersionText(), 0)
    else if raw.lists == [] then
      io.stdin().bytes == old(io.stdin()).bytes &&
      report == Rejected(UsageText("you must specify a list of bytes, characters, or fields"), 1)
    else
      var list := raw.lists[0];
      if Refused(list) then
        io.stdin().bytes == old(io.stdin()).bytes &&
        exists p: nat | p <= |list| :: FirstFault(list, p) && report == Rejected(Fault(list, p), 1)
      else
        var inputs := InputsOf(raw.operands);
        var stdinFile := C.ObservedStandardFileResultFields(
                           old(io.stdin()), old(io.stdout()), old(io.stderr()), old(io.trustedStreams()), StandardInput);
        exists results: seq<IOResult<Bytes>>, after: InputState ::
          InputsRead(inputs, old(io.fs()), old(io.trustedStreams()), old(io.stdin()), after, results) &&
          io.stdin().bytes == after.bytes &&
          RunReport(raw, list, inputs, results, ClosingText(inputs, stdinFile), report)
  }

  twostate predicate Spec(raw: CutCmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdinRegion, io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  }
}
