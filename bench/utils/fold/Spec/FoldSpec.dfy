include "FoldSchema.dfy"
include "../../../core/Emission.dfy"
include "../../../core/InputFiles.dfy"
include "../../../core/Sequences.dfy"
include "../../../core/StringEscaping.dfy"

module FoldSpec {
  import BenchIO
  import C = IOContract
  import Errnos
  import StringEscaping
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened Emission
  import opened InputFiles
  import opened Sequences
  import opened FoldSchema

  function HelpText(): Bytes
  {
    @"Usage: fold [OPTION]... [FILE]...
Wrap input lines in each FILE, writing to standard output.

With no FILE, or when FILE is -, read standard input.

Mandatory arguments to long options are mandatory for short options too.
  -b, --bytes
         count bytes rather than columns
  -c, --characters
         count characters rather than columns
  -s, --spaces
         break after blanks, or in words greater than WIDTH
  -w, --width=WIDTH
         use WIDTH columns instead of 80
      --help
         display this help and exit
      --version
         output version information and exit

Report bugs to: bug-coreutils@gnu.org
GNU coreutils home page: <https://www.gnu.org/software/coreutils/>
General help using GNU software: <https://www.gnu.org/gethelp/>
Report any translation bugs to <https://translationproject.org/team/>
Full documentation <https://www.gnu.org/software/coreutils/fold>
or available locally via: info '(coreutils) fold invocation'
"
  }

  function VersionText(): Bytes
  {
    @"fold (GNU coreutils) 9.10.13-2cf49
Copyright (C) 2026 Free Software Foundation, Inc.
License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.
This is free software: you are free to change and redistribute it.
There is NO WARRANTY, to the extent permitted by law.

Written by David MacKenzie.
"
  }

  const OnWriteError := OutputFailure("fold: write error", 1, AtExit)

  function BadWidthText(text: string): Bytes
  {
    "fold: invalid number of columns: " + StringEscaping.SpecLocaleQuoteBytes(Utf8.Encode(text)) +
    (if WidthValue(text).OutOfRange? then ": Numerical result out of range\n" else "\n")
  }

  function ReadErrorText(input: Input, reason: string): Bytes
  {
    "fold: " + StringEscaping.SpecQuoteFBytes(Utf8.Encode(if input.Stdin? then "-" else input.path)) + ": " +
    Utf8.Encode(reason) + "\n"
  }

  function CloseInputText(reason: string): Bytes
  {
    "fold: -: " + Utf8.Encode(reason) + "\n"
  }

  // GNU takes the byte 0xff for the end of an input: `text` is what comes before the first one.
  predicate TextOf(data: Bytes, text: Bytes)
  {
    text <= data && '\U{FF}' !in text && (text == data || data[|text|] == '\U{FF}')
  }

  predicate IsBlank(byte: RawByte)
  {
    byte == ' ' || byte == '\t'
  }

  // What a screen line takes over from the one before it: GNU measures its first `again` bytes a second time,
  // without comparing their columns with the width, and a backspace goes back `back` columns until a byte sets that
  // width anew.
  datatype Carry = Carry(again: nat, back: nat)

  // The column, and the width that a backspace goes back: that of the last byte other than a backspace, a
  // carriage return, a tab or a newline, also from an earlier line or input.
  datatype Position = Position(column: nat, back: nat)

  // NUL takes no column. Neither does a byte of 0x80 or above that GNU measures again after a fold at a blank.
  // With -b every byte takes one column.
  function Step(bytes: bool, from: Position, byte: RawByte, again: bool): Position
  {
    if bytes then from.(column := from.column + 1)
    else if byte == '\U{8}' then from.(column := if from.column <= from.back then 0 else from.column - from.back)
    else if byte == '\r' then from.(column := 0)
    else if byte == '\t' then from.(column := from.column + 8 - from.column % 8)
    else if byte == '\0' || (again && '\U{80}' <= byte) then from.(back := 0)
    else Position(from.column + 1, 1)
  }

  // The position after printing `text` from the left margin.
  ghost function Measure(bytes: bool, text: Bytes, carry: Carry): Position
  {
    if text == [] then Position(0, carry.back)
    else
      var last := |text| - 1;
      Step(bytes, Measure(bytes, text[..last], carry), text[last], last < carry.again)
  }

  // The first `count` bytes of `line` fit on one screen line. GNU keeps a first byte that is too wide by itself and
  // compares the column with the width only behind the bytes that it measures again.
  ghost predicate Fits(raw: FoldCmdRaw, line: Bytes, carry: Carry, count: nat)
    requires count <= |line|
  {
    forall j: nat | 2 <= j <= count && carry.again < j :: Measure(raw.bytes, line[..j], carry).column <= raw.width
  }

  // `fit` is the length of the longest start of `line` that fits.
  ghost predicate LongestFit(raw: FoldCmdRaw, line: Bytes, carry: Carry, fit: nat)
  {
    1 <= fit <= |line| && Fits(raw, line, carry, fit) && (fit == |line| || !Fits(raw, line, carry, fit + 1))
  }

  // The first screen line takes `count` bytes of the input line `line`. With -s, a line that has to be folded is
  // folded after the last blank that fits, if there is one, and the `again` bytes that fit behind that blank are
  // measured again.
  ghost predicate FirstCount(raw: FoldCmdRaw, line: Bytes, carry: Carry, count: nat, again: nat)
  {
    if line == [] then count == 0 && again == 0
    else
      exists fit: nat ::
        LongestFit(raw, line, carry, fit) &&
        if fit < |line| && raw.spaces && (exists i | 0 <= i < fit :: IsBlank(line[i]))
        then
          0 < count <= fit && again == fit - count && IsBlank(line[count - 1]) &&
          (forall i | count <= i < fit :: !IsBlank(line[i]))
        else count == fit && again == 0
  }

  // `screen` is the first screen line of `rest`. It holds the newline of the input line if it ends that line.
  ghost predicate ScreenLine(raw: FoldCmdRaw, rest: Bytes, carry: Carry, screen: Bytes, next: Carry)
  {
    screen != [] &&
    exists line: Bytes, count: nat ::
      line <= rest && '\n' !in line && (line == rest || rest[|line|] == '\n') &&
      FirstCount(raw, line, carry, count, next.again) && count <= |line| &&
      next.back == Measure(raw.bytes, line[..count], carry).back &&
      screen == if count == |line| && line != rest then line + "\n" else line[..count]
  }

  // `screens` cuts `text` into screen lines. `back` and `end` are the backspace widths before and after the text.
  ghost predicate ScreenLines(raw: FoldCmdRaw, text: Bytes, back: nat, screens: seq<Bytes>, end: nat)
  {
    Concat(screens) == text &&
    exists carries: seq<Carry> ::
      |carries| == |screens| + 1 && carries[0] == Carry(0, back) && carries[|screens|].back == end &&
      forall i: nat | i < |screens| :: ScreenLine(raw, Concat(screens[i..]), carries[i], screens[i], carries[i + 1])
  }

  // A screen line that does not end an input line is followed by a newline, unless the input ends there.
  function Broken(screen: Bytes): Bytes
  {
    if screen != [] && screen[|screen| - 1] == '\n' then screen else screen + "\n"
  }

  ghost function Folded(screens: seq<Bytes>): Bytes
  {
    if screens == [] then []
    else
      var last := |screens| - 1;
      Concat(seq(last, i requires 0 <= i < last => Broken(screens[i]))) + screens[last]
  }

  // What GNU writes for one input with the text `text`: the folded text, then the diagnostic of a failed read.
  ghost predicate InputWrite(
    raw: FoldCmdRaw, input: Input, result: IOResult<Bytes>, back: nat, text: Bytes, write: seq<Part>, end: nat
  )
  {
    TextOf(C.ReadResultData(result), text) &&
    exists screens: seq<Bytes> ::
      ScreenLines(raw, text, back, screens, end) &&
      write == [Out(Folded(screens)),
                Diag(if result.Err? then ReadErrorText(input, ErrorReason(result.e)) else [])]
  }

  ghost predicate RunReport(
    raw: FoldCmdRaw, inputs: seq<Input>, results: seq<IOResult<Bytes>>, closing: seq<Part>, report: Report
  )
    requires |results| == |inputs|
  {
    exists texts: seq<Bytes>, writes: seq<seq<Part>>, backs: seq<nat> ::
      |texts| == |inputs| && |writes| == |inputs| && |backs| == |inputs| + 1 && backs[0] == 0 &&
      (forall i: nat | i < |inputs| ::
         InputWrite(raw, inputs[i], results[i], backs[i], texts[i], writes[i], backs[i + 1])) &&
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

  twostate predicate PreparedSpec(raw: FoldCmdRaw, io: BenchIO.IO, report: Report)
    reads io.stdinRegion
  {
    if !raw.mode.ModeRun? then
      io.stdin().bytes == old(io.stdin()).bytes &&
      report == match raw.mode
                case ModeHelp => Printed(HelpText(), 0)
                case ModeVersion => Printed(VersionText(), 0)
                case ModeBadWidth(text) => Rejected(BadWidthText(text), 1)
    else
      var inputs := InputsOf(raw.operands);
      var stdinFile := C.ObservedStandardFileResultFields(
                         old(io.stdin()), old(io.stdout()), old(io.stderr()), old(io.trustedStreams()), StandardInput);
      exists results: seq<IOResult<Bytes>>, after: InputState ::
        InputsRead(inputs, old(io.fs()), old(io.trustedStreams()), old(io.stdin()), after, results) &&
        io.stdin().bytes == after.bytes &&
        RunReport(raw, inputs, results, ClosingWrites(inputs, stdinFile), report)
  }

  twostate predicate Spec(raw: FoldCmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdinRegion, io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  }
}
