include "HeadSchema.dfy"
include "../../../core/CliText.dfy"
include "../../../core/Emission.dfy"
include "../../../core/InputFiles.dfy"
include "../../../core/Sequences.dfy"
include "../../../core/StringEscaping.dfy"

module HeadSpec {
  import BenchIO
  import C = IOContract
  import CliText
  import Errnos
  import Result = Results
  import StringEscaping
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened Emission
  import opened InputFiles
  import opened Sequences
  import opened HeadSchema

  function HelpText(): Bytes
  {
    "Usage: head [OPTION]... [FILE]...\n"
    + "Print the first 10 lines of each FILE to standard output.\n"
    + "With more than one FILE, precede each with a header giving the file name.\n"
    + "\n"
    + "With no FILE, or when FILE is -, read standard input.\n"
    + "\n"
    + "Mandatory arguments to long options are mandatory for short options too.\n"
    + "  -c, --bytes=[-]NUM\n"
    + "         print the first NUM bytes of each file;\n"
    + "         with the leading '-', print all but the last NUM bytes of each file\n"
    + "  -n, --lines=[-]NUM\n"
    + "         print the first NUM lines instead of the first 10;\n"
    + "         with the leading '-', print all but the last NUM lines of each file\n"
    + "  -q, --quiet, --silent\n"
    + "         never print headers giving file names\n"
    + "  -v, --verbose\n"
    + "         always print headers giving file names\n"
    + "  -z, --zero-terminated\n"
    + "         line delimiter is NUL, not newline\n"
    + "      --help\n"
    + "         display this help and exit\n"
    + "      --version\n"
    + "         output version information and exit\n"
    + "\n"
    + "NUM may have a multiplier suffix:\n"
    + "b 512, kB 1000, K 1024, MB 1000*1000, M 1024*1024,\n"
    + "GB 1000*1000*1000, G 1024*1024*1024, and so on for T, P, E, Z, Y, R, Q.\n"
    + "Binary prefixes can be used, too: KiB=K, MiB=M, and so on.\n"
    + "\n"
    + "Report bugs to: bug-coreutils@gnu.org\n"
    + "GNU coreutils home page: <https://www.gnu.org/software/coreutils/>\n"
    + "General help using GNU software: <https://www.gnu.org/gethelp/>\n"
    + "Report any translation bugs to <https://translationproject.org/team/>\n"
    + "Full documentation <https://www.gnu.org/software/coreutils/head>\n"
    + "or available locally via: info '(coreutils) head invocation'\n"
  }

  function VersionText(): Bytes
  {
    "head (GNU coreutils) 9.10.13-2cf49\n"
    + "Copyright (C) 2026 Free Software Foundation, Inc.\n"
    + "License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.\n"
    + "This is free software: you are free to change and redistribute it.\n"
    + "There is NO WARRANTY, to the extent permitted by law.\n"
    + "\n"
    + "Written by David MacKenzie and Jim Meyering.\n"
  }

  const OnWriteError := OutputFailure("head: write error", 1, AtExit)

  // The largest count, UINTMAX_MAX. GNU reads every larger number as this one.
  const MaxCount: nat := 18446744073709551615

  predicate IsDigit(ch: char)
  {
    '0' <= ch <= '9'
  }

  // The number of digits at the start of `text`.
  ghost function DigitCount(text: string): (count: nat)
    ensures count <= |text| && (count < |text| ==> !IsDigit(text[count]))
    ensures forall i | 0 <= i < count :: IsDigit(text[i])
  {
    if text == "" || !IsDigit(text[0]) then 0 else 1 + DigitCount(text[1..])
  }

  ghost function DigitsValue(digits: string): nat
    requires forall i | 0 <= i < |digits| :: IsDigit(digits[i])
  {
    if digits == "" then 0
    else
      assert IsDigit(digits[|digits| - 1]);
      DigitsValue(digits[..|digits| - 1]) * 10 + (digits[|digits| - 1] as int - '0' as int)
  }

  // GNU takes white space and then a "+" before the digits of a count.
  predicate IsSpace(ch: char)
  {
    ch == ' ' || '\t' <= ch <= '\r'
  }

  ghost function SkipSpace(text: string): string
  {
    if text != "" && IsSpace(text[0]) then SkipSpace(text[1..]) else text
  }

  ghost function Unsigned(text: string): string
  {
    var rest := SkipSpace(text);
    if rest != "" && rest[0] == '+' then rest[1..] else rest
  }

  // A multiplier is "b" for 512, or a letter for a power of 1024 (also with "iB"), or of 1000 with "B" or "D".
  predicate IsSuffix(suffix: string)
  {
    suffix == "" || suffix == "b" ||
    (suffix != "" && suffix[0] in "kKmMGTPEZYRQ" && suffix[1..] in ["", "iB", "B", "D"])
  }

  function Exponent(letter: char): nat
  {
    match letter
    case 'k' => 1 case 'K' => 1 case 'm' => 2 case 'M' => 2 case 'G' => 3 case 'T' => 4 case 'P' => 5
    case 'E' => 6 case 'Z' => 7 case 'Y' => 8 case 'R' => 9 case 'Q' => 10 case _ => 0
  }

  function Power(base: nat, exponent: nat): nat
  {
    if exponent == 0 then 1 else base * Power(base, exponent - 1)
  }

  function Multiplier(suffix: string): nat
    requires IsSuffix(suffix)
  {
    if suffix == "" then 1
    else if suffix == "b" then 512
    else Power(if suffix[1..] in ["B", "D"] then 1000 else 1024, Exponent(suffix[0]))
  }

  function Clamp(count: nat): nat
  {
    if count <= MaxCount then count else MaxCount
  }

  // What GNU makes of the text of a count: a number, or the diagnostic "invalid number".
  datatype Count = Amount(value: nat) | NotANumber

  // A count is digits and a multiplier. A multiplier without digits counts once, but then nothing may stand
  // before it.
  ghost function CountValue(text: string): Count
  {
    var rest := Unsigned(text);
    var digits := DigitCount(rest);
    if digits > 0 then
      if IsSuffix(rest[digits..]) then Amount(Clamp(DigitsValue(rest[..digits]) * Multiplier(rest[digits..])))
      else NotANumber
    else if text != "" && IsSuffix(text) then Amount(Clamp(Multiplier(text)))
    else NotANumber
  }

  // A "-" before a count means "all but the last".
  predicate FromEnd(text: string)
  {
    text != "" && text[0] == '-'
  }

  function CountBody(text: string): string
  {
    if FromEnd(text) then text[1..] else text
  }

  ghost predicate Refused(count: CountArg)
  {
    CountValue(CountBody(count.text)).NotANumber?
  }

  // GNU reads the counts in order and ends at the first one that it refuses.
  ghost predicate Refuses(counts: seq<CountArg>)
  {
    exists i | 0 <= i < |counts| :: Refused(counts[i])
  }

  ghost predicate FirstRefused(counts: seq<CountArg>, i: nat)
  {
    i < |counts| && Refused(counts[i]) && forall j: nat | j < i :: !Refused(counts[j])
  }

  function BadCountText(count: CountArg): Bytes
  {
    "head: invalid number of " + (if count.unit.CountLines? then "lines" else "bytes") + ": " +
    StringEscaping.SpecLocaleQuoteBytes(Utf8.Encode(CountBody(count.text))) + "\n"
  }

  // The old form is "-", digits and letters. `form` is its text without the "-".
  ghost function Letters(form: string): string
  {
    form[DigitCount(form)..]
  }

  ghost predicate FirstBadLetter(letters: string, i: nat)
  {
    i < |letters| && letters[i] !in "cbkmlqvz" && forall j: nat | j < i :: letters[j] in "cbkmlqvz"
  }

  ghost predicate BadLetters(letters: string)
  {
    exists i: nat :: FirstBadLetter(letters, i)
  }

  function TrailingOptionText(letter: char): Bytes
  {
    "head: invalid trailing option -- " + Utf8.EncodeChar(letter)[..1] + "\n" + CliText.TryHelpText("head")
  }

  // The last character of `text` that is in `choices`, or ' '.
  ghost function LastOf(text: string, choices: string): char
  {
    if text == "" then ' '
    else if text[|text| - 1] in choices then text[|text| - 1]
    else LastOf(text[..|text| - 1], choices)
  }

  // The first or, from the end, all but the last `count` lines or bytes.
  datatype Selection = Selection(unit: CountUnit, fromEnd: bool, count: nat)

  // The letters b, k and m of the old form count in units of 512, 1024 and 1024 * 1024 bytes; c counts bytes
  // and l lines. The last of c, b, k and m gives the unit, and l turns it into a number of lines.
  ghost function OldSelection(form: string): Selection
  {
    var digits := DigitCount(form);
    var unit := LastOf(form[digits..], "cbkml");
    var size := LastOf(form[digits..], "cbkm");
    Selection(
      if unit == 'l' || unit == ' ' then CountLines else CountBytes, false,
      Clamp(DigitsValue(form[..digits]) *
            (if size == 'b' then 512 else if size == 'k' then 1024 else if size == 'm' then 1048576 else 1)))
  }

  // The last -c or -n counts. Without one the old form counts, and without that the first 10 lines are printed.
  ghost function SelectionOf(raw: HeadCmdRaw): Selection
    requires !Refuses(raw.counts)
  {
    if raw.counts != [] then
      var last := raw.counts[|raw.counts| - 1];
      assert !Refused(last);
      Selection(last.unit, FromEnd(last.text), CountValue(CountBody(last.text)).value)
    else if raw.oldForm != "" then OldSelection(raw.oldForm)
    else Selection(CountLines, false, 10)
  }

  // What the q and v of the old form ask for.
  ghost function OldHeaders(form: string): Headers
  {
    var last := LastOf(Letters(form), "qv");
    if last == 'q' then Never else if last == 'v' then Always else ByNumber
  }

  // -q and -v win over the old form.
  ghost function HeadersOf(raw: HeadCmdRaw): Headers
  {
    if !raw.headers.ByNumber? then raw.headers else OldHeaders(raw.oldForm)
  }

  ghost function Delimiter(raw: HeadCmdRaw): RawByte
  {
    if raw.zeroTerminated || 'z' in Letters(raw.oldForm) then '\0' else '\n'
  }

  // `records` are the records of `data`: each ends with the delimiter, except that the last one may lack it.
  ghost predicate RecordsOf(data: Bytes, delimiter: RawByte, records: seq<Bytes>)
  {
    Concat(records) == data &&
    forall i | 0 <= i < |records| ::
      records[i] != [] && delimiter !in records[i][..|records[i]| - 1] &&
      (i + 1 < |records| ==> records[i][|records[i]| - 1] == delimiter)
  }

  // How many of `total` lines or bytes are printed.
  function Kept(selection: Selection, total: nat): (kept: nat)
    ensures kept <= total
  {
    if selection.fromEnd then (if total <= selection.count then 0 else total - selection.count)
    else if selection.count <= total then selection.count else total
  }

  // `output` is what the selection keeps of `data`.
  ghost predicate Selected(selection: Selection, delimiter: RawByte, data: Bytes, output: Bytes)
  {
    match selection.unit
    case CountBytes =>
      var bytes := Kept(selection, |data|);
      output == data[..bytes]
    case CountLines =>
      exists records: seq<Bytes> ::
        RecordsOf(data, delimiter, records) && output == Concat(records[..Kept(selection, |records|)])
  }

  // GNU reads nothing for a count of zero, and nothing for "all but" the largest count.
  predicate ReadsNothing(selection: Selection)
  {
    if selection.fromEnd then selection.count == MaxCount else selection.count == 0
  }

  // What one operand gives: the result of its read, or the failure of fstat on standard input.
  datatype Outcome = Taken(result: IOResult<Bytes>) | NoStatus(error: IOError)

  // A file is read, or only opened and closed if nothing is wanted from it. For "all but the last" GNU asks for
  // the status of standard input first, which fails if it is closed.
  ghost predicate InputTaken(
    selection: Selection, fs: FileSystem, streams: TrustedStreamRequest -> TrustedStreamResult,
    stdinFile: IOResult<StandardFile>, input: Input, before: InputState, after: InputState, outcome: Outcome
  )
  {
    match input
    case Stdin =>
      if ReadsNothing(selection) then outcome == Taken(Result.Ok([])) && after == before
      else if selection.fromEnd && stdinFile.Err? then outcome == NoStatus(stdinFile.e) && after == before
      else outcome.Taken? && InputRead(input, fs, streams, before, after, outcome.result)
    case File(path) =>
      after == C.InputAfterFileRead(before) &&
      outcome == Taken(
        if ReadsNothing(selection) then C.ObservedOpenReadFileResultFields(fs, before, streams, path)
        else C.ObservedReadFileResultFields(fs, before, streams, path))
  }

  // outcomes[i] is what inputs[i] gave, in this order.
  ghost predicate InputsTaken(
    selection: Selection, fs: FileSystem, streams: TrustedStreamRequest -> TrustedStreamResult,
    stdinFile: IOResult<StandardFile>, inputs: seq<Input>, before: InputState, after: InputState,
    outcomes: seq<Outcome>
  )
  {
    |outcomes| == |inputs| &&
    exists states: seq<InputState> ::
      |states| == |inputs| + 1 && states[0] == before && states[|inputs|] == after &&
      forall i: nat | i < |inputs| ::
        InputTaken(selection, fs, streams, stdinFile, inputs[i], states[i], states[i + 1], outcomes[i])
  }

  // A file that cannot be opened gets no header.
  predicate Opened(outcome: Outcome)
  {
    !(outcome.Taken? && outcome.result.Err? && C.ReadResultStage(outcome.result) == OpenFailed)
  }

  predicate Failed(outcome: Outcome)
  {
    outcome.NoStatus? || outcome.result.Err?
  }

  // The data that a read delivered, also if it failed later.
  function DataOf(outcome: Outcome): Bytes
  {
    if outcome.Taken? then C.ReadResultData(outcome.result) else []
  }

  // The header of an operand. All but the first one start a new paragraph.
  function HeaderText(input: Input, first: bool): Bytes
  {
    (if first then "" else "\n") + "==> " +
    Utf8.Encode(if input.Stdin? then "standard input" else input.path) + " <==\n"
  }

  ghost function Diagnostic(input: Input, outcome: Outcome): Bytes
  {
    match outcome
    case NoStatus(error) => "head: cannot fstat 'standard input': " + Utf8.Encode(ErrorReason(error)) + "\n"
    case Taken(result) =>
      if result.Ok? then []
      else
        var name := if input.Stdin? then "'standard input'"
                    else StringEscaping.SpecQuoteAfBytes(Utf8.Encode(input.path));
        var reason := Utf8.Encode(ErrorReason(result.e)) + "\n";
        if input.File? && C.ReadResultStage(result) == CloseFailed then
          "head: failed to close " + name + ": " + reason
        else if input.Stdin? || C.IOErrorIsReadFailure(result.e) then "head: error reading " + name + ": " + reason
        else "head: cannot open " + name + " for reading: " + reason
  }

  // The two writes for operand `i`: its header and what is selected of its data, then its diagnostic.
  ghost predicate InputWrite(
    selection: Selection, delimiter: RawByte, headers: bool, inputs: seq<Input>, outcomes: seq<Outcome>, i: nat,
    write: seq<Part>
  )
    requires i < |inputs| == |outcomes|
  {
    exists selected: Bytes ::
      Selected(selection, delimiter, DataOf(outcomes[i]), selected) &&
      write ==
      [Out((if headers && Opened(outcomes[i]) then
              HeaderText(inputs[i], forall j: nat | j < i :: !Opened(outcomes[j]))
            else []) + selected),
       Diag(Diagnostic(inputs[i], outcomes[i]))]
  }

  // GNU closes standard input at the end if it was an operand. That fails if the descriptor was never open.
  ghost function ClosingWrites(inputs: seq<Input>, stdinFile: IOResult<StandardFile>): seq<Part>
  {
    if Stdin in inputs && stdinFile.Err? && C.IOErrorErrno(stdinFile.e) == Errnos.EBADF
    then [Diag("head: -: " + Utf8.Encode(C.CLocaleErrnoTextResult(Errnos.EBADF)) + "\n")]
    else []
  }

  // The report of a run whose operands gave `outcomes` and that ends with the writes `closing`.
  ghost predicate RunReport(
    selection: Selection, delimiter: RawByte, headers: bool, inputs: seq<Input>, outcomes: seq<Outcome>,
    closing: seq<Part>, report: Report
  )
    requires |outcomes| == |inputs|
  {
    exists writes: seq<seq<Part>> ::
      |writes| == |inputs| &&
      (forall i: nat | i < |inputs| ::
         InputWrite(selection, delimiter, headers, inputs, outcomes, i, writes[i])) &&
      report == Report(Concat(writes) + closing,
                       if closing != [] || exists i: nat | i < |outcomes| :: Failed(outcomes[i]) then 1 else 0)
  }

  // An unknown letter of the old form decides first, then a bad count, then a digit among the options, --help or
  // --version.
  twostate predicate PreparedSpec(raw: HeadCmdRaw, io: BenchIO.IO, report: Report)
    reads io.stdinRegion
  {
    if BadLetters(Letters(raw.oldForm)) then
      io.stdin().bytes == old(io.stdin()).bytes &&
      exists i: nat ::
        FirstBadLetter(Letters(raw.oldForm), i) &&
        report == Rejected(TrailingOptionText(Letters(raw.oldForm)[i]), 1)
    else if Refuses(raw.counts) then
      io.stdin().bytes == old(io.stdin()).bytes &&
      exists i: nat :: FirstRefused(raw.counts, i) && report == Rejected(BadCountText(raw.counts[i]), 1)
    else if !raw.mode.ModeRun? then
      io.stdin().bytes == old(io.stdin()).bytes &&
      report == if raw.mode.ModeDigit? then Rejected(TrailingOptionText(raw.mode.digit), 1)
      else Printed(if raw.mode.ModeHelp? then HelpText() else VersionText(), 0)
    else
      var selection := SelectionOf(raw);
      var inputs := InputsOf(raw.operands);
      var headers := HeadersOf(raw).Always? || (HeadersOf(raw).ByNumber? && |inputs| > 1);
      var stdinFile := C.ObservedStandardFileResultFields(
                         old(io.stdin()), old(io.stdout()), old(io.stderr()), old(io.trustedStreams()), StandardInput);
      exists outcomes: seq<Outcome>, after: InputState ::
        InputsTaken(selection, old(io.fs()), old(io.trustedStreams()), stdinFile, inputs, old(io.stdin()), after,
                    outcomes) &&
        io.stdin().bytes == after.bytes &&
        RunReport(selection, Delimiter(raw), headers, inputs, outcomes, ClosingWrites(inputs, stdinFile), report)
  }

  twostate predicate Spec(raw: HeadCmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdinRegion, io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  }
}
