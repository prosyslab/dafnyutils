include "CatSchema.dfy"
include "../../../core/Decimal.dfy"
include "../../../core/Emission.dfy"
include "../../../core/InputFiles.dfy"
include "../../../core/Sequences.dfy"
include "../../../core/StringEscaping.dfy"

module CatSpec {
  import BenchIO
  import C = IOContract
  import Decimal
  import StringEscaping
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened CatSchema
  import opened Emission
  import opened InputFiles
  import opened Sequences

  function HelpText(): Bytes
  {
    "Usage: cat [OPTION]... [FILE]...\n"
    + "Concatenate FILE(s) to standard output.\n"
    + "\n"
    + "With no FILE, or when FILE is -, read standard input.\n"
    + "  -A, --show-all           equivalent to -vET\n"
    + "  -b, --number-nonblank    number nonempty output lines, overrides -n\n"
    + "  -e                       equivalent to -vE\n"
    + "  -E, --show-ends          display $ or ^M$ at end of each line\n"
    + "  -n, --number             number all output lines\n"
    + "  -s, --squeeze-blank      suppress repeated empty output lines\n"
    + "  -t                       equivalent to -vT\n"
    + "  -T, --show-tabs          display TAB characters as ^I\n"
    + "  -u                       (ignored)\n"
    + "  -v, --show-nonprinting   use ^ and M- notation, except for LFD and TAB\n"
    + "      --help\n"
    + "         display this help and exit\n"
    + "      --version\n"
    + "         output version information and exit\n"
    + "\n"
    + "Examples:\n"
    + "  cat f - g  Output f's contents, then standard input, then g's contents.\n"
    + "  cat        Copy standard input to standard output.\n"
    + "\n"
    + "Report bugs to: bug-coreutils@gnu.org\n"
    + "GNU coreutils home page: <https://www.gnu.org/software/coreutils/>\n"
    + "General help using GNU software: <https://www.gnu.org/gethelp/>\n"
    + "Report any translation bugs to <https://translationproject.org/team/>\n"
    + "Full documentation <https://www.gnu.org/software/coreutils/cat>\n"
    + "or available locally via: info '(coreutils) cat invocation'\n"
  }

  function VersionText(): Bytes
  {
    "cat (GNU coreutils) 9.10.13-2cf49\n"
    + "Copyright (C) 2026 Free Software Foundation, Inc.\n"
    + "License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.\n"
    + "This is free software: you are free to change and redistribute it.\n"
    + "There is NO WARRANTY, to the extent permitted by law.\n"
    + "\n"
    + "Written by Torbjorn Granlund and Richard M. Stallman.\n"
  }

  const OnWriteError := OutputFailure("cat: write error", 1, AtOnce)

  function InputErrorText(input: Input, reason: string): Bytes
  {
    "cat: " + StringEscaping.SpecQuoteFBytes(if input.Stdin? then "-" else Utf8.Encode(input.path)) + ": " +
    Utf8.Encode(reason) + "\n"
  }

  // The byte at `p` starts a line.
  predicate LineStart(data: Bytes, p: nat)
    requires p < |data|
  {
    p == 0 || data[p - 1] == '\n'
  }

  // The byte at `p` is an empty line.
  predicate EmptyLine(data: Bytes, p: nat)
    requires p < |data|
  {
    data[p] == '\n' && LineStart(data, p)
  }

  // -s removes an empty line after another one.
  predicate Squeezed(cmd: CatCmdRaw, data: Bytes, p: nat)
    requires p < |data|
  {
    cmd.squeezeBlank && 0 < p && EmptyLine(data, p) && EmptyLine(data, p - 1)
  }

  // A line number comes before the byte at `p`.
  predicate Numbered(cmd: CatCmdRaw, data: Bytes, p: nat)
    requires p < |data|
  {
    LineStart(data, p) && !Squeezed(cmd, data, p) &&
    (cmd.number.NumberAll? || (cmd.number.NumberNonBlank? && data[p] != '\n'))
  }

  function NumberText(number: nat): Bytes
  {
    var digits := Utf8.Encode(Decimal.NatText(number));
    (if |digits| < 6 then seq(6 - |digits|, _ => ' ') else []) + digits + "\t"
  }

  // The -v notation of a byte other than TAB and newline.
  function PrintableText(ch: RawByte): Bytes
  {
    var code := ch as int;
    if code < 32 then ['^', (code + 64) as char]
    else if code < 127 then [ch]
    else if code == 127 then "^?"
    else "M-" + PrintableText((code - 128) as char)
  }

  function ByteText(cmd: CatCmdRaw, ch: RawByte, beforeNewline: bool): Bytes
  {
    if ch == '\t' then if cmd.showTabs then "^I" else "\t"
    else if cmd.showNonPrinting then PrintableText(ch)
    else if ch == '\r' && cmd.showEnds && beforeNewline then "^M"
    else [ch]
  }

  // What cat prints for the byte at `p` of the whole input `data`.
  ghost function PrintedByte(cmd: CatCmdRaw, data: Bytes, p: nat): Bytes
    requires p < |data|
  {
    if Squeezed(cmd, data, p) then []
    else
      (if Numbered(cmd, data, p) then NumberText(|set q: nat | q <= p && Numbered(cmd, data, q)|) else []) +
      (if data[p] == '\n' then (if cmd.showEnds then "$\n" else "\n")
       else ByteText(cmd, data[p], p + 1 < |data| && data[p + 1] == '\n'))
  }

  // What cat prints for `text` when the input before it is `before` and the input after it is `after`.
  ghost predicate Rendered(cmd: CatCmdRaw, before: Bytes, text: Bytes, after: Bytes, output: Bytes)
  {
    exists pieces: seq<Bytes> ::
      |pieces| == |text| && output == Concat(pieces) &&
      forall k: nat | k < |text| :: pieces[k] == PrintedByte(cmd, before + text + after, |before| + k)
  }

  // The two writes for input `i`: its data, then the diagnostic of the error that ended the reading.
  ghost predicate InputWrites(cmd: CatCmdRaw, results: seq<IOResult<Bytes>>, i: nat, output: Part, diagnostic: Part)
    requires i < |results| == |InputsOf(cmd.operands)|
  {
    var texts := Texts(results);
    output.Out? &&
    Rendered(cmd, Concat(texts[..i]), texts[i], Concat(texts[i + 1..]), output.text) &&
    diagnostic == Diag(match results[i]
                       case Ok(_) => []
                       case Err(error) => InputErrorText(InputsOf(cmd.operands)[i], ErrorReason(error)))
  }

  // The report of a run whose inputs gave `results`.
  ghost predicate RunReport(cmd: CatCmdRaw, results: seq<IOResult<Bytes>>, report: Report)
    requires |results| == |InputsOf(cmd.operands)|
  {
    |report.parts| == 2 * |results| &&
    (forall i: nat {:trigger results[i]} | i < |results| ::
       InputWrites(cmd, results, i, report.parts[2 * i], report.parts[2 * i + 1])) &&
    report.exit == if exists i: nat | i < |results| :: results[i].Err? then 1 else 0
  }

  twostate predicate PreparedSpec(raw: CatCmdRaw, io: BenchIO.IO, report: Report)
    reads io.stdinRegion
  {
    if raw.mode.ModeRun? then
      exists results: seq<IOResult<Bytes>>, after: InputState ::
        InputsRead(InputsOf(raw.operands), old(io.fs()), old(io.trustedStreams()), old(io.stdin()), after, results) &&
        io.stdin().bytes == after.bytes &&
        RunReport(raw, results, report)
    else
      io.stdin().bytes == old(io.stdin()).bytes &&
      report == Printed(if raw.mode.ModeHelp? then HelpText() else VersionText(), 0)
  }

  twostate predicate Spec(raw: CatCmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdinRegion, io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  }
}
