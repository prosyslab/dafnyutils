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
  ghost function Written(raw: ExpandCmdRaw, byte: RawByte, before: Bytes): Bytes
  {
    var line := OpenLine(before);
    var column := Column(raw.tabs, line);
    if byte == '\t' && Converts(raw.initialOnly, line)
    then Spaces(NextStop(raw.tabs, column) - column)
    else [byte]
  }

  // The inputs are one stream: a line can start in one and end in the next.
  ghost function Expanded(raw: ExpandCmdRaw, data: Bytes, before: Bytes): Bytes
  {
    if data == [] then []
    else
      var last := |data| - 1;
      Expanded(raw, data[..last], before) + Written(raw, data[last], before + data[..last])
  }

  // What GNU writes for one input: its converted text, then the diagnostic of a failed read.
  ghost function InputWrites(raw: ExpandCmdRaw, input: Input, result: IOResult<Bytes>, before: Bytes): seq<Part>
  {
    [Out(Expanded(raw, C.ReadResultData(result), before)),
     Diag(if result.Err? then ReadErrorText(input, ErrorReason(result.e)) else [])]
  }

  ghost predicate RunReport(
    raw: ExpandCmdRaw, inputs: seq<Input>, results: seq<IOResult<Bytes>>, closing: seq<Part>, report: Report
  )
    requires |results| == |inputs|
  {
    exists writes: seq<seq<Part>> ::
      |writes| == |inputs| &&
      (forall i: nat | i < |inputs| ::
         writes[i] == InputWrites(raw, inputs[i], results[i], Concat(Texts(results)[..i]))) &&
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

  twostate predicate PreparedSpec(raw: ExpandCmdRaw, io: BenchIO.IO, report: Report)
    reads io.stdinRegion
  {
    if !raw.mode.ModeRun? then
      io.stdin().bytes == old(io.stdin()).bytes &&
      report == match raw.mode
                case ModeHelp => Printed(HelpText(), 0)
                case ModeVersion => Printed(VersionText(), 0)
                case ModeBadTabs(diagnostics, _) => Rejected(diagnostics, 1)
    else
      var inputs := InputsOf(raw.operands);
      var stdinFile := C.ObservedStandardFileResultFields(
                         old(io.stdin()), old(io.stdout()), old(io.stderr()), old(io.trustedStreams()), StandardInput);
      exists results: seq<IOResult<Bytes>>, after: InputState ::
        InputsRead(inputs, old(io.fs()), old(io.trustedStreams()), old(io.stdin()), after, results) &&
        io.stdin().bytes == after.bytes &&
        RunReport(raw, inputs, results, ClosingWrites(inputs, stdinFile), report)
  }

  twostate predicate Spec(raw: ExpandCmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdinRegion, io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  }
}
