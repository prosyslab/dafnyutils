include "NlSchema.dfy"
include "../../../core/CliText.dfy"
include "../../../core/Decimal.dfy"
include "../../../core/Emission.dfy"
include "../../../core/InputFiles.dfy"
include "../../../core/Sequences.dfy"
include "../../../core/StringEscaping.dfy"

module NlSpec {
  import BenchIO
  import C = IOContract
  import CliText
  import Decimal
  import Errnos
  import Result = Results
  import StringEscaping
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened NlSchema
  import opened Emission
  import opened InputFiles
  import opened Sequences

  function HelpText(): Bytes
  {
    "Usage: nl [OPTION]... [FILE]...\n"
    + "Write each FILE to standard output, with line numbers added.\n"
    + "\n"
    + "With no FILE, or when FILE is -, read standard input.\n"
    + "\n"
    + "Mandatory arguments to long options are mandatory for short options too.\n"
    + "  -b, --body-numbering=STYLE      use STYLE for numbering body lines\n"
    + "  -d, --section-delimiter=CC      use CC for logical page delimiters\n"
    + "  -f, --footer-numbering=STYLE    use STYLE for numbering footer lines\n"
    + "  -h, --header-numbering=STYLE    use STYLE for numbering header lines\n"
    + "  -i, --line-increment=NUMBER     line number increment at each line\n"
    + "  -l, --join-blank-lines=NUMBER   group of NUMBER empty lines counted as one\n"
    + "  -n, --number-format=FORMAT      insert line numbers according to FORMAT\n"
    + "  -p, --no-renumber               do not reset line numbers for each section\n"
    + "  -s, --number-separator=STRING   add STRING after (possible) line number\n"
    + "  -v, --starting-line-number=NUMBER  first line number for each section\n"
    + "  -w, --number-width=NUMBER       use NUMBER columns for line numbers\n"
    + "      --help\n"
    + "         display this help and exit\n"
    + "      --version\n"
    + "         output version information and exit\n"
    + "\n"
    + "Default options are: -bt -d'\\:' -fn -hn -i1 -l1 -n'rn' -s<TAB> -v1 -w6\n"
    + "\n"
    + "CC are two delimiter characters used to construct logical page delimiters;\n"
    + "a missing second character implies ':'.  As a GNU extension one can specify\n"
    + "more than two characters, and also specifying the empty string (-d '')\n"
    + "disables section matching.\n"
    + "\n"
    + "STYLE is one of:\n"
    + "\n"
    + "  a      number all lines\n"
    + "  t      number only nonempty lines\n"
    + "  n      number no lines\n"
    + "  pBRE   number only lines that contain a match for the basic regular\n"
    + "         expression, BRE\n"
    + "\n"
    + "FORMAT is one of:\n"
    + "\n"
    + "  ln     left justified, no leading zeros\n"
    + "  rn     right justified, no leading zeros\n"
    + "  rz     right justified, leading zeros\n"
    + "\n"
    + "\n"
    + "Report bugs to: bug-coreutils@gnu.org\n"
    + "GNU coreutils home page: <https://www.gnu.org/software/coreutils/>\n"
    + "General help using GNU software: <https://www.gnu.org/gethelp/>\n"
    + "Report any translation bugs to <https://translationproject.org/team/>\n"
    + "Full documentation <https://www.gnu.org/software/coreutils/nl>\n"
    + "or available locally via: info '(coreutils) nl invocation'\n"
  }

  function VersionText(): Bytes
  {
    "nl (GNU coreutils) 9.10.13-2cf49\n"
    + "Copyright (C) 2026 Free Software Foundation, Inc.\n"
    + "License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.\n"
    + "This is free software: you are free to change and redistribute it.\n"
    + "There is NO WARRANTY, to the extent permitted by law.\n"
    + "\n"
    + "Written by Scott Bartram and David MacKenzie.\n"
  }

  const OnWriteError := OutputFailure("nl: write error", 1, AtNextOutput)

  // GNU looks only at the first character of a -b value. 'p' is followed by a regular expression.
  predicate ValidBodyStyle(value: string)
  {
    value != "" && value[0] in "atnp"
  }

  predicate ValidNumberFormat(value: string)
  {
    value in {"ln", "rn", "rz"}
  }

  // The line that GNU prints for a bad value or option, or nothing.
  function Complaint(given: Given): Bytes
  {
    match given
    case BadOption(error) => CliText.OptionErrorText("nl", error)
    case BodyStyleGiven(value) =>
      if ValidBodyStyle(value) then []
      else "nl: invalid body numbering style: " + StringEscaping.SpecLocaleQuoteBytes(Utf8.Encode(value)) + "\n"
    case NumberFormatGiven(value) =>
      if ValidNumberFormat(value) then []
      else "nl: invalid line numbering format: " + StringEscaping.SpecLocaleQuoteBytes(Utf8.Encode(value)) + "\n"
  }

  function ComplaintLines(given: seq<Given>): seq<Bytes>
  {
    seq(|given|, i requires 0 <= i < |given| => Complaint(given[i]))
  }

  // All complaints of the command line. If there is one, GNU does not read any input.
  function Complaints(raw: NlCmdRaw): Bytes
  {
    Concat(ComplaintLines(raw.given))
  }

  // The values of -b, -n and -s, or their defaults "t", "rn" and TAB.
  function BodyStyle(raw: NlCmdRaw): string
  {
    if raw.bodyStyle.Some? then raw.bodyStyle.value else "t"
  }

  function NumberFormat(raw: NlCmdRaw): string
  {
    if raw.numberFormat.Some? then raw.numberFormat.value else "rn"
  }

  function Separator(raw: NlCmdRaw): Bytes
  {
    Utf8.Encode(if raw.separator.Some? then raw.separator.value else "\t")
  }

  // -b a numbers all lines, -b t the lines that are not empty and -b n none.
  predicate NumbersLine(raw: NlCmdRaw, line: Bytes)
  {
    var style := BodyStyle(raw);
    style != "" && (style[0] == 'a' || (style[0] == 't' && line != []))
  }

  function Repeat(ch: RawByte, count: nat): Bytes
  {
    seq(count, _ => ch)
  }

  // A line number in six columns: right justified (rn), left justified (ln) or with leading zeros (rz).
  function NumberText(format: string, number: nat): Bytes
  {
    var digits := Utf8.Encode(Decimal.NatText(number));
    var fill: nat := if |digits| < 6 then 6 - |digits| else 0;
    if format == "ln" then digits + Repeat(' ', fill)
    else if format == "rz" then Repeat('0', fill) + digits
    else Repeat(' ', fill) + digits
  }

  // The number of the line that follows the lines `earlier`. The first number is 1 and each numbered line adds 1.
  ghost function NextNumber(raw: NlCmdRaw, earlier: seq<Bytes>): nat
  {
    1 + |set j: nat | j < |earlier| && NumbersLine(raw, earlier[j])|
  }

  // What nl prints for `line` after the lines `earlier`. A line without a number gets blanks in place of the
  // number and the separator.
  ghost function OutputLine(raw: NlCmdRaw, earlier: seq<Bytes>, line: Bytes): Bytes
  {
    (if NumbersLine(raw, line) then NumberText(NumberFormat(raw), NextNumber(raw, earlier)) + Separator(raw)
     else Repeat(' ', 6 + |Separator(raw)|)) +
    line + "\n"
  }

  // A line that starts a header, body or footer section.
  predicate SectionLine(line: Bytes)
  {
    line == "\\:\\:\\:" || line == "\\:\\:" || line == "\\:"
  }

  // The read stopped with an error before the end of the input. A failed close comes after the whole input.
  predicate CutShort(result: IOResult<Bytes>)
  {
    result.Err? && C.ReadResultStage(result) != FileReadStage.CloseFailed
  }

  function Terminated(lines: seq<Bytes>): seq<Bytes>
  {
    seq<Bytes>(|lines|, i requires 0 <= i < |lines| => lines[i] + ['\n'])
  }

  // Each line of `text` without its newline. GNU adds the newline to an unterminated last line.
  predicate LinesOf(text: Bytes, lines: seq<Bytes>)
  {
    (forall line | line in lines :: '\n' !in line) &&
    Concat(Terminated(lines)) == text + (if text == [] || text[|text| - 1] == '\n' then [] else ['\n'])
  }

  // The lines that nl reads from one input. After a failed read, an unterminated last line is dropped.
  ghost predicate InputLines(result: IOResult<Bytes>, lines: seq<Bytes>)
  {
    var data := C.ReadResultData(result);
    exists length: nat ::
      length <= |data| && LinesOf(data[..length], lines) &&
      if CutShort(result) then (length == 0 || data[length - 1] == '\n') && '\n' !in data[length..]
      else length == |data|
  }

  // What nl prints for each of the `lines` that follow the lines `earlier`.
  ghost function OutputLines(raw: NlCmdRaw, earlier: seq<Bytes>, lines: seq<Bytes>): seq<Bytes>
  {
    seq<Bytes>(|lines|, k requires 0 <= k < |lines| => OutputLine(raw, earlier + lines[..k], lines[k]))
  }

  // What nl prints for the lines of input `i`. The line numbers run through all inputs.
  ghost function Numbered(raw: NlCmdRaw, lines: seq<seq<Bytes>>, i: nat): Bytes
    requires i < |lines|
  {
    Concat(OutputLines(raw, Concat(lines[..i]), lines[i]))
  }

  function InputErrorText(input: Input, reason: string): Bytes
  {
    "nl: " + StringEscaping.SpecQuoteFBytes(if input.Stdin? then "-" else Utf8.Encode(input.path)) + ": " +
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

  // GNU closes standard input at the end if it was read. That fails if the descriptor was never open.
  ghost function ClosingText(inputs: seq<Input>, stdinFile: IOResult<StandardFile>): Bytes
  {
    if Stdin in inputs && Closed(stdinFile)
    then InputErrorText(Stdin, C.CLocaleErrnoTextResult(Errnos.EBADF))
    else []
  }

  // The report of a run that numbers the lines `lines[i]` of each input: the output of an input, then its error.
  ghost predicate NumberedReport(
    raw: NlCmdRaw, inputs: seq<Input>, results: seq<IOResult<Bytes>>, lines: seq<seq<Bytes>>, closing: Bytes,
    report: Report
  )
    requires |inputs| == |results| == |lines|
  {
    |report.parts| == 2 * |inputs| + 1 &&
    (forall i: nat | i < |inputs| ::
       report.parts[2 * i] == Out(Numbered(raw, lines, i)) &&
       report.parts[2 * i + 1] == Diag(Diagnostic(inputs[i], results[i]))) &&
    report.parts[2 * |inputs|] == Diag(closing) &&
    report.exit == if closing != [] || exists i | 0 <= i < |results| :: results[i].Err? then 1 else 0
  }

  // A run without complaints reads all inputs. A section line in any of them is not supported.
  ghost predicate NumberingRun(
    raw: NlCmdRaw, fs: FileSystem, streams: TrustedStreamRequest -> TrustedStreamResult, before: InputState,
    after: InputState, stdinFile: IOResult<StandardFile>, report: Report
  )
  {
    var inputs := InputsOf(raw.operands);
    exists results: seq<IOResult<Bytes>>, read: InputState, lines: seq<seq<Bytes>> ::
      InputsRead(inputs, fs, streams, before, read, results) && after.bytes == read.bytes &&
      |lines| == |inputs| &&
      (forall i: nat | i < |inputs| :: InputLines(results[i], lines[i])) &&
      if exists i, line | 0 <= i < |lines| && line in lines[i] :: SectionLine(line) then
        report == Rejected(CliText.NotSupportedText("nl", "a logical page delimiter in the input"), 1)
      else
        NumberedReport(raw, inputs, results, lines, ClosingText(inputs, stdinFile), report)
  }

  twostate predicate PreparedSpec(raw: NlCmdRaw, io: BenchIO.IO, report: Report)
    reads io.stdinRegion
  {
    var complaints := Complaints(raw);
    if !raw.mode.ModeRun? then
      io.stdin().bytes == old(io.stdin()).bytes &&
      report == Report([Diag(complaints), Out(if raw.mode.ModeHelp? then HelpText() else VersionText())], 0)
    else if complaints != [] then
      io.stdin().bytes == old(io.stdin()).bytes &&
      report == Rejected(complaints + CliText.TryHelpText("nl"), 1)
    else if BodyStyle(raw) != "" && BodyStyle(raw)[0] == 'p' then
      io.stdin().bytes == old(io.stdin()).bytes &&
      report == Rejected(CliText.NotSupportedText("nl", "body numbering style 'pBRE'"), 1)
    else
      NumberingRun(
        raw, old(io.fs()), old(io.trustedStreams()), old(io.stdin()), io.stdin(),
        C.ObservedStandardFileResultFields(
          old(io.stdin()), old(io.stdout()), old(io.stderr()), old(io.trustedStreams()), StandardInput),
        report)
  }

  twostate predicate Spec(raw: NlCmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdinRegion, io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  }
}
