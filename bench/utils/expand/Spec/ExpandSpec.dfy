include "ExpandSchema.dfy"
include "../../../core/Emission.dfy"
include "../../../core/InputFiles.dfy"
include "../../../core/Sequences.dfy"
include "../../../core/StringEscaping.dfy"

module ExpandSpec {
  import BenchIO
  import C = IOContract
  import Errnos
  import StringEscaping
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened Emission
  import opened InputFiles
  import opened Sequences
  import opened ExpandSchema

  function HelpText(): Bytes
  {
    @"Usage: expand [OPTION]... [FILE]...
Convert tabs in each FILE to spaces, writing to standard output.

With no FILE, or when FILE is -, read standard input.

Mandatory arguments to long options are mandatory for short options too.
  -i, --initial
         do not convert tabs after non blanks
  -t, --tabs=N
         have tabs N characters apart, not 8
  -t, --tabs=LIST
         use comma separated list of tab positions.
         The last specified position can be prefixed with '/'
         to specify a tab size to use after the last
         explicitly specified tab stop.  Also a prefix of '+'
         can be used to align remaining tab stops relative to
         the last specified tab stop instead of the first column
      --help
         display this help and exit
      --version
         output version information and exit

Report bugs to: bug-coreutils@gnu.org
GNU coreutils home page: <https://www.gnu.org/software/coreutils/>
General help using GNU software: <https://www.gnu.org/gethelp/>
Report any translation bugs to <https://translationproject.org/team/>
Full documentation <https://www.gnu.org/software/coreutils/expand>
or available locally via: info '(coreutils) expand invocation'
"
  }

  function VersionText(): Bytes
  {
    @"expand (GNU coreutils) 9.10.13-2cf49
Copyright (C) 2026 Free Software Foundation, Inc.
License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.
This is free software: you are free to change and redistribute it.
There is NO WARRANTY, to the extent permitted by law.

Written by David MacKenzie.
"
  }

  const OnWriteError := OutputFailure("expand: write error", 1, AtExit)

  // A number of a tab list stands alone, after "/" or after "+".
  datatype Marker = Listed | Extend | Increment
  datatype Entry = Entry(marker: Marker, value: nat)

  // The listed tab stops and the sizes given by "/N" and "+N", 0 if there is none.
  datatype TabSpec = TabSpec(stops: seq<nat>, extend: nat, increment: nat)

  // Commas and blanks cut a tab list into words.
  predicate IsSeparator(ch: char)
  {
    ch == ',' || ch == ' ' || ch == '\t'
  }

  predicate IsMarker(ch: char)
  {
    ch == '/' || ch == '+'
  }

  predicate IsDigit(ch: char)
  {
    '0' <= ch <= '9'
  }

  predicate HasDigit(text: string)
  {
    exists i | 0 <= i < |text| :: IsDigit(text[i])
  }

  // The number that the digits of `text` spell. GNU reads past a misplaced "/" or "+".
  function Value(text: string): nat
  {
    if text == "" then 0
    else
      var last := text[|text| - 1];
      var rest := Value(text[..|text| - 1]);
      if IsDigit(last) then rest * 10 + (last as int - '0' as int) else rest
  }

  // Where the word that holds position `p` starts.
  function WordStart(text: string, p: nat): (start: nat)
    requires p <= |text|
    ensures start <= p
  {
    if p == 0 || IsSeparator(text[p - 1]) then p else WordStart(text, p - 1)
  }

  // The last "/" or "+" before position `p` holds for a number that ends there.
  function MarkerAt(text: string, p: nat): Marker
    requires p <= |text|
  {
    if p == 0 then Listed
    else if text[p - 1] == '/' then Extend
    else if text[p - 1] == '+' then Increment
    else MarkerAt(text, p - 1)
  }

  predicate EndsNumber(text: string, end: nat)
    requires end <= |text|
  {
    (end == |text| || IsSeparator(text[end])) && HasDigit(text[WordStart(text, end)..end])
  }

  function EntryAt(text: string, end: nat): Entry
    requires end <= |text|
  {
    Entry(MarkerAt(text, end), Value(text[WordStart(text, end)..end]))
  }

  // The entries of the words that end before position `p`.
  function EntriesBefore(text: string, p: nat): seq<Entry>
    requires p <= |text| + 1
  {
    if p == 0 then []
    else EntriesBefore(text, p - 1) + (if EndsNumber(text, p - 1) then [EntryAt(text, p - 1)] else [])
  }

  // Some entry gave a size other than 0 with `marker`.
  predicate Gave(entries: seq<Entry>, marker: Marker)
  {
    exists other | other in entries :: other.marker == marker && other.value != 0
  }

  // GNU refuses the number that ends at `end` if it is a second "/N" or "+N", unless every one before it was 0.
  // `earlier` are the entries of the tab lists before this one.
  predicate Repeats(text: string, end: nat, earlier: seq<Entry>)
    requires end <= |text|
  {
    EndsNumber(text, end) && !MarkerAt(text, end).Listed? &&
    Gave(earlier + EntriesBefore(text, end), MarkerAt(text, end))
  }

  // INTMAX_MAX, the largest tab stop.
  const MaxTab: nat := 9223372036854775807

  function Quote(text: string): Bytes
  {
    StringEscaping.SpecLocaleQuoteBytes(Utf8.Encode(text))
  }

  function RepeatMessage(marker: Marker): Bytes
  {
    Quote(if marker.Extend? then "/" else "+") + " specifier only allowed with the last value"
  }

  function LeadingDigits(text: string): string
  {
    if text != "" && IsDigit(text[0]) then [text[0]] + LeadingDigits(text[1..]) else ""
  }

  function FromFirstDigit(text: string): string
  {
    if text != "" && !IsDigit(text[0]) then FromFirstDigit(text[1..]) else text
  }

  // What is wrong at one position of a tab list. After a `Fatal` finding GNU reads no further.
  datatype Finding = Fine | Note(message: Bytes) | Fatal(message: Bytes)

  function FindingAt(text: string, p: nat, earlier: seq<Entry>): Finding
    requires p < |text|
  {
    var start := WordStart(text, p);
    var word := text[start..p];
    var ch := text[p];
    if IsSeparator(ch) then
      if Repeats(text, p, earlier) then Fatal(RepeatMessage(MarkerAt(text, p))) else Fine
    else if IsMarker(ch) then
      if HasDigit(word) then Note(Quote([ch]) + " specifier not at start of number: " + Quote(text[p..])) else Fine
    else if IsDigit(ch) then
      if Value(word) <= MaxTab < Value(word + [ch])
      then Note("tab stop is too large " + Quote(LeadingDigits(FromFirstDigit(text[start..]))))
      else Fine
    else Fatal("tab size contains invalid character(s): " + Quote(text[p..]))
  }

  // The messages from position `p` on.
  function Findings(text: string, p: nat, earlier: seq<Entry>): seq<Bytes>
    requires p <= |text|
    decreases |text| - p
  {
    if p == |text| then []
    else
      match FindingAt(text, p, earlier)
      case Fine => Findings(text, p + 1, earlier)
      case Note(message) => [message] + Findings(text, p + 1, earlier)
      case Fatal(message) => [message]
  }

  // Every message about one tab list. GNU adds the last number only if nothing was wrong before.
  function TabListMessages(text: string, earlier: seq<Entry>): seq<Bytes>
  {
    var found := Findings(text, 0, earlier);
    if found == [] && Repeats(text, |text|, earlier) then [RepeatMessage(MarkerAt(text, |text|))] else found
  }

  // The entries of whole tab lists, in order.
  function ListEntries(lists: seq<string>): seq<Entry>
  {
    var entries: seq<seq<Entry>> :=
      seq(|lists|, i requires 0 <= i < |lists| => EntriesBefore(lists[i], |lists[i]| + 1));
    Concat(entries)
  }

  // The messages about `lists[i]`, which GNU reads after the lists before it.
  function ListMessages(lists: seq<string>, i: nat): seq<Bytes>
    requires i < |lists|
  {
    TabListMessages(lists[i], ListEntries(lists[..i]))
  }

  // GNU reads the tab lists in order and ends at the first one that it refuses.
  predicate Refuses(lists: seq<string>)
  {
    exists i | 0 <= i < |lists| :: ListMessages(lists, i) != []
  }

  predicate FirstRefused(lists: seq<string>, i: nat)
  {
    i < |lists| && ListMessages(lists, i) != [] && forall j: nat | j < i :: ListMessages(lists, j) == []
  }

  function ListedStops(entries: seq<Entry>): seq<nat>
  {
    if entries == [] then []
    else
      var last := entries[|entries| - 1];
      ListedStops(entries[..|entries| - 1]) + (if last.marker.Listed? then [last.value] else [])
  }

  // The value of the last entry with `marker`, 0 if there is none.
  function LastValue(entries: seq<Entry>, marker: Marker): nat
  {
    if entries == [] then 0
    else if entries[|entries| - 1].marker == marker then entries[|entries| - 1].value
    else LastValue(entries[..|entries| - 1], marker)
  }

  function StopsOf(entries: seq<Entry>): TabSpec
  {
    TabSpec(ListedStops(entries), LastValue(entries, Extend), LastValue(entries, Increment))
  }

  // The first stop that is 0 or not above the one before it.
  function StopsError(stops: seq<nat>, previous: nat): Bytes
  {
    if stops == [] then []
    else if stops[0] == 0 then "tab size cannot be 0"
    else if stops[0] <= previous then "tab sizes must be ascending"
    else StopsError(stops[1..], stops[0])
  }

  // What GNU checks after the options.
  function TabsError(tabs: TabSpec): Bytes
  {
    var error := StopsError(tabs.stops, 0);
    if error != [] then error
    else if tabs.extend != 0 && tabs.increment != 0 then "'/' specifier is mutually exclusive with '+'"
    else []
  }

  function ErrorLine(message: Bytes): Bytes
  {
    "expand: " + message + "\n"
  }

  function ErrorLines(messages: seq<Bytes>): Bytes
  {
    var lines: seq<Bytes> := seq(|messages|, i requires 0 <= i < |messages| => ErrorLine(messages[i]));
    Concat(lines)
  }

  function ReadErrorText(input: Input, reason: string): Bytes
  {
    "expand: " + StringEscaping.SpecQuoteFBytes(Utf8.Encode(if input.Stdin? then "-" else input.path)) + ": " +
    Utf8.Encode(reason) + "\n"
  }

  function CloseInputText(reason: string): Bytes
  {
    "expand: -: " + Utf8.Encode(reason) + "\n"
  }

  // The first of `base + width`, `base + 2 * width`, ... after `column`.
  function AlignedAfter(column: nat, base: nat, width: nat): (next: nat)
    requires base <= column && width > 0
    ensures column < next
  {
    column + width - (column - base) % width
  }

  function ListedAfter(stops: seq<nat>, column: nat): (next: nat)
    requires stops != [] && column < stops[|stops| - 1]
    ensures column < next
  {
    if column < stops[0] then stops[0] else ListedAfter(stops[1..], column)
  }

  // The column where a tab at `column` stops. One listed value alone is the distance between the stops; so is
  // "/N" or "+N" alone, and 8 by default. Otherwise a tab stops at the first listed stop after `column`; behind
  // the last one at the next multiple of N for "/N", every N columns after the last stop for "+N", and else one
  // column on.
  function NextStop(tabs: TabSpec, column: nat): (next: nat)
    ensures column < next
  {
    var stops := tabs.stops;
    if stops == [] then
      AlignedAfter(column, 0, if tabs.extend != 0 then tabs.extend
                   else if tabs.increment != 0 then tabs.increment else 8)
    else if |stops| == 1 && tabs.extend == 0 && tabs.increment == 0 && stops[0] != 0 then
      AlignedAfter(column, 0, stops[0])
    else if column < stops[|stops| - 1] then ListedAfter(stops, column)
    else if tabs.extend != 0 then AlignedAfter(column, 0, tabs.extend)
    else if tabs.increment != 0 then AlignedAfter(column, stops[|stops| - 1], tabs.increment)
    else column + 1
  }

  // What follows the last newline of `text`.
  ghost function OpenLine(text: Bytes): Bytes
  {
    if text == [] || text[|text| - 1] == '\n' then []
    else OpenLine(text[..|text| - 1]) + [text[|text| - 1]]
  }

  // The column after `byte`, read at `column`.
  function NextColumn(tabs: TabSpec, column: nat, byte: RawByte): nat
  {
    if byte == '\t' then NextStop(tabs, column)
    else if byte == '\U{8}' then (if column == 0 then 0 else column - 1)
    else column + 1
  }

  // The column after the bytes of `line`, which holds no newline.
  ghost function Column(tabs: TabSpec, line: Bytes): nat
  {
    if line == [] then 0 else NextColumn(tabs, Column(tabs, line[..|line| - 1]), line[|line| - 1])
  }

  predicate IsBlank(byte: RawByte)
  {
    byte == ' ' || byte == '\t'
  }

  // What the options say about the conversion.
  datatype Conversion = Conversion(tabs: TabSpec, initialOnly: bool)

  // With -i only the tabs before the first other byte of a line are converted.
  predicate Converts(initialOnly: bool, line: Bytes)
  {
    !initialOnly || forall i | 0 <= i < |line| :: IsBlank(line[i])
  }

  function Spaces(count: nat): Bytes
  {
    seq(count, _ => ' ')
  }

  // What GNU writes for `byte` after the input `before`: a converted tab becomes the spaces to its stop.
  ghost function Written(conversion: Conversion, byte: RawByte, before: Bytes): Bytes
  {
    var line := OpenLine(before);
    var column := Column(conversion.tabs, line);
    if byte == '\t' && Converts(conversion.initialOnly, line)
    then Spaces(NextStop(conversion.tabs, column) - column)
    else [byte]
  }

  // The inputs are one stream: a line can start in one and end in the next.
  ghost function Expanded(conversion: Conversion, data: Bytes, before: Bytes): Bytes
  {
    if data == [] then []
    else
      var last := |data| - 1;
      Expanded(conversion, data[..last], before) + Written(conversion, data[last], before + data[..last])
  }

  // What GNU writes for one input: its converted text, then the diagnostic of a failed read.
  ghost function InputWrites(conversion: Conversion, input: Input, result: IOResult<Bytes>, before: Bytes): seq<Part>
  {
    [Out(Expanded(conversion, C.ReadResultData(result), before)),
     Diag(if result.Err? then ReadErrorText(input, ErrorReason(result.e)) else [])]
  }

  ghost predicate RunReport(
    conversion: Conversion, inputs: seq<Input>, results: seq<IOResult<Bytes>>, closing: seq<Part>, report: Report
  )
    requires |results| == |inputs|
  {
    exists writes: seq<seq<Part>> ::
      |writes| == |inputs| &&
      (forall i: nat | i < |inputs| ::
         writes[i] == InputWrites(conversion, inputs[i], results[i], Concat(Texts(results)[..i]))) &&
      report == Report(Concat(writes) + closing,
                       if closing != [] || exists i: nat | i < |results| :: results[i].Err? then 1 else 0)
  }

  // GNU closes standard input at the end of a run that read it.
  ghost function ClosingWrites(inputs: seq<Input>, stdinFile: IOResult<StandardFile>): seq<Part>
  {
    if Stdin in inputs && stdinFile.Err? && C.IOErrorErrno(stdinFile.e) == Errnos.EBADF
    then [Diag(CloseInputText(C.CLocaleErrnoTextResult(Errnos.EBADF)))]
    else []
  }

  // A bad tab list decides first, then --help or --version, then what GNU checks after the options.
  twostate predicate PreparedSpec(raw: ExpandCmdRaw, io: BenchIO.IO, report: Report)
    reads io.stdinRegion
  {
    var tabs := StopsOf(ListEntries(raw.tabLists));
    if Refuses(raw.tabLists) then
      io.stdin().bytes == old(io.stdin()).bytes &&
      exists i: nat ::
        FirstRefused(raw.tabLists, i) && report == Rejected(ErrorLines(ListMessages(raw.tabLists, i)), 1)
    else if !raw.mode.ModeRun? then
      io.stdin().bytes == old(io.stdin()).bytes &&
      report == Printed(if raw.mode.ModeHelp? then HelpText() else VersionText(), 0)
    else if TabsError(tabs) != [] then
      io.stdin().bytes == old(io.stdin()).bytes && report == Rejected(ErrorLines([TabsError(tabs)]), 1)
    else
      var inputs := InputsOf(raw.operands);
      var stdinFile := C.ObservedStandardFileResultFields(
                         old(io.stdin()), old(io.stdout()), old(io.stderr()), old(io.trustedStreams()), StandardInput);
      exists results: seq<IOResult<Bytes>>, after: InputState ::
        InputsRead(inputs, old(io.fs()), old(io.trustedStreams()), old(io.stdin()), after, results) &&
        io.stdin().bytes == after.bytes &&
        RunReport(
          Conversion(tabs, raw.initialOnly), inputs, results, ClosingWrites(inputs, stdinFile), report)
  }

  twostate predicate Spec(raw: ExpandCmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdinRegion, io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  }
}
