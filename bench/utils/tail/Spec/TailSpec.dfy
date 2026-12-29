include "TailSchema.dfy"
include "../../../core/CliText.dfy"
include "../../../core/Emission.dfy"
include "../../../core/InputFiles.dfy"
include "../../../core/Sequences.dfy"
include "../../../core/StringEscaping.dfy"

module TailSpec {
  import BenchIO
  import C = IOContract
  import CliText
  import Errnos
  import StringEscaping
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened Emission
  import opened InputFiles
  import opened Sequences
  import opened TailSchema

  function HelpText(): Bytes
  {
    "Usage: tail [OPTION]... [FILE]...\n"
    + "Print the last 10 lines of each FILE to standard output.\n"
    + "With more than one FILE, precede each with a header giving the file name.\n"
    + "\n"
    + "With no FILE, or when FILE is -, read standard input.\n"
    + "\n"
    + "Mandatory arguments to long options are mandatory for short options too.\n"
    + "  -c, --bytes=[+]NUM\n"
    + "         output the last NUM bytes;\n"
    + "         or use -c +NUM to output starting with byte NUM of each file\n"
    + "      --debug\n"
    + "         indicate which --follow implementation is used\n"
    + "  -f, --follow[={name|descriptor}]\n"
    + "         output appended data as the file grows;\n"
    + "         an absent option argument means 'descriptor'\n"
    + "  -F\n"
    + "         same as --follow=name --retry\n"
    + "  -n, --lines=[+]NUM\n"
    + "         output the last NUM lines, instead of the last 10;\n"
    + "         or use -n +NUM to skip NUM-1 lines at the start\n"
    + "      --max-unchanged-stats=N\n"
    + "         with --follow=name, reopen a FILE which has not\n"
    + "         changed size after N (default 5) iterations\n"
    + "         to see if it has been unlinked or renamed\n"
    + "         (this is the usual case of rotated log files);\n"
    + "         with inotify, this option is rarely useful\n"
    + "      --pid=PID\n"
    + "         with -f, exit after PID no longer exists;\n"
    + "         can be repeated to watch multiple processes\n"
    + "  -q, --quiet, --silent\n"
    + "         never output headers giving file names\n"
    + "      --retry\n"
    + "         keep trying to open a file if it is inaccessible\n"
    + "  -s, --sleep-interval=N\n"
    + "         with -f, sleep for approximately N seconds\n"
    + "         (default 1.0) between iterations;\n"
    + "         with inotify and --pid=P,\n"
    + "         check process P at least once every N seconds\n"
    + "  -v, --verbose\n"
    + "         always output headers giving file names\n"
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
    + "With --follow (-f), tail defaults to following the file descriptor, which\n"
    + "means that even if a tail'ed file is renamed, tail will continue to track\n"
    + "its end.  This default behavior is not desirable when you really want to\n"
    + "track the actual name of the file, not the file descriptor (e.g., log\n"
    + "rotation).  Use --follow=name in that case.  That causes tail to track the\n"
    + "named file in a way that accommodates renaming, removal and creation.\n"
    + "\n"
    + "Report bugs to: bug-coreutils@gnu.org\n"
    + "GNU coreutils home page: <https://www.gnu.org/software/coreutils/>\n"
    + "General help using GNU software: <https://www.gnu.org/gethelp/>\n"
    + "Report any translation bugs to <https://translationproject.org/team/>\n"
    + "Full documentation <https://www.gnu.org/software/coreutils/tail>\n"
    + "or available locally via: info '(coreutils) tail invocation'\n"
  }

  function VersionText(): Bytes
  {
    "tail (GNU coreutils) 9.10.13-2cf49\n"
    + "Copyright (C) 2026 Free Software Foundation, Inc.\n"
    + "License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.\n"
    + "This is free software: you are free to change and redistribute it.\n"
    + "There is NO WARRANTY, to the extent permitted by law.\n"
    + "\n"
    + "Written by Paul Rubin, David MacKenzie, Ian Lance Taylor,\n"
    + "and Jim Meyering.\n"
  }

  const OnWriteError := OutputFailure("tail: write error", 1, AtExit)

  // The largest count, INTMAX_MAX. GNU reads every larger number as this one.
  const MaxCount: nat := 9223372036854775807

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

  // GNU takes white space and then a sign before the digits of a count.
  predicate IsSpace(ch: char)
  {
    ch == ' ' || '\t' <= ch <= '\r'
  }

  ghost function SkipSpace(text: string): string
  {
    if text != "" && IsSpace(text[0]) then SkipSpace(text[1..]) else text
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

  // What GNU makes of the text of a count: a number, or one of its two diagnostics.
  datatype Count = Amount(value: nat) | NotANumber | BelowZero

  // A count is digits and a multiplier. A multiplier without digits counts once, but then nothing may stand
  // before it. A negative number other than -0 is out of range.
  ghost function CountValue(text: string): Count
  {
    var signed := SkipSpace(text);
    var rest := if signed != "" && signed[0] in "+-" then signed[1..] else signed;
    var digits := DigitCount(rest);
    if digits > 0 then
      if !IsSuffix(rest[digits..]) then NotANumber
      else if signed[0] == '-' && DigitsValue(rest[..digits]) > 0 then BelowZero
      else Amount(Clamp(DigitsValue(rest[..digits]) * Multiplier(rest[digits..])))
    else if text != "" && IsSuffix(text) then Amount(Clamp(Multiplier(text)))
    else NotANumber
  }

  // A first "-" of a value is dropped; "-n -5" asks for the same as "-n 5". A first "+" stays.
  function CountBody(text: string): string
  {
    if text != "" && text[0] == '-' then text[1..] else text
  }

  ghost predicate Refused(count: CountArg)
  {
    !CountValue(CountBody(count.text)).Amount?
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

  ghost function BadCountText(count: CountArg): Bytes
  {
    "tail: invalid number of " + (if count.unit.CountLines? then "lines" else "bytes") + ": " +
    StringEscaping.SpecLocaleQuoteBytes(Utf8.Encode(CountBody(count.text))) +
    (if CountValue(CountBody(count.text)).BelowZero? then ": Value too large for defined data type" else "") + "\n"
  }

  // With `fromStart` the first `count` lines or bytes are left out; otherwise the last `count` are printed.
  datatype Selection = Selection(unit: CountUnit, fromStart: bool, count: nat)

  // A "+" before any count, or an old form with "+", counts from the start for the whole run.
  predicate FromStart(raw: TailCmdRaw)
  {
    (raw.oldForm != "" && raw.oldForm[0] == '+') ||
    exists i | 0 <= i < |raw.counts| :: raw.counts[i].text != "" && raw.counts[i].text[0] == '+'
  }

  // The number of an old form, 10 without digits; b counts blocks of 512 bytes.
  ghost function OldNumber(form: string): nat
    requires form != ""
  {
    var digits := DigitCount(form[1..]);
    var number := if digits == 0 then 10 else Clamp(DigitsValue(form[1..][..digits]));
    if form[|form| - 1] == 'b' then Clamp(number * 512) else number
  }

  function OldUnit(form: string): CountUnit
  {
    if form != "" && form[|form| - 1] in "bc" then CountBytes else CountLines
  }

  // The last -c or -n counts. Without one the old form counts, and without that the last 10 lines are printed.
  // "+NUM" starts with line or byte NUM, so it leaves out one less.
  ghost function SelectionOf(raw: TailCmdRaw): Selection
    requires !Refuses(raw.counts)
  {
    var unit := if raw.counts != [] then raw.counts[|raw.counts| - 1].unit else OldUnit(raw.oldForm);
    var number :=
      if raw.counts != [] then
        var last := raw.counts[|raw.counts| - 1];
        assert !Refused(last);
        CountValue(CountBody(last.text)).value
      else if raw.oldForm != "" then OldNumber(raw.oldForm)
      else 10;
    var fromStart := FromStart(raw);
    Selection(unit, fromStart, if fromStart && 0 < number < MaxCount then number - 1 else number)
  }

  // GNU opens nothing if nothing can be printed.
  predicate PrintsNothing(selection: Selection)
  {
    selection.count == (if selection.fromStart then MaxCount else 0)
  }

  function Delimiter(raw: TailCmdRaw): RawByte
  {
    if raw.zeroTerminated then '\0' else '\n'
  }

  // `records` are the records of `data`: each ends with the delimiter, except that the last one may lack it.
  ghost predicate RecordsOf(data: Bytes, delimiter: RawByte, records: seq<Bytes>)
  {
    Concat(records) == data &&
    forall i | 0 <= i < |records| ::
      records[i] != [] && delimiter !in records[i][..|records[i]| - 1] &&
      (i + 1 < |records| ==> records[i][|records[i]| - 1] == delimiter)
  }

  // How many of `total` lines or bytes are left out at the start.
  function Skipped(selection: Selection, total: nat): (skipped: nat)
    ensures skipped <= total
  {
    if selection.fromStart then (if selection.count <= total then selection.count else total)
    else if total <= selection.count then 0 else total - selection.count
  }

  // `output` is what the selection keeps of `data`.
  ghost predicate Selected(selection: Selection, delimiter: RawByte, data: Bytes, output: Bytes)
  {
    match selection.unit
    case CountBytes =>
      var skipped := Skipped(selection, |data|);
      output == data[skipped..]
    case CountLines =>
      exists records: seq<Bytes> ::
        RecordsOf(data, delimiter, records) && output == Concat(records[(Skipped(selection, |records|))..])
  }

  // What one operand gives: the result of its read, or the failure of fstat on standard input.
  datatype Outcome = Taken(result: IOResult<Bytes>) | NoStatus(error: IOError)

  // Every file is read. For standard input GNU asks for the status first, which fails if it is closed.
  ghost predicate InputTaken(
    fs: FileSystem, streams: TrustedStreamRequest -> TrustedStreamResult, stdinFile: IOResult<StandardFile>,
    input: Input, before: InputState, after: InputState, outcome: Outcome
  )
  {
    if input.Stdin? && stdinFile.Err? then outcome == NoStatus(stdinFile.e) && after == before
    else outcome.Taken? && InputRead(input, fs, streams, before, after, outcome.result)
  }

  // outcomes[i] is what inputs[i] gave, in this order.
  ghost predicate InputsTaken(
    fs: FileSystem, streams: TrustedStreamRequest -> TrustedStreamResult, stdinFile: IOResult<StandardFile>,
    inputs: seq<Input>, before: InputState, after: InputState, outcomes: seq<Outcome>
  )
  {
    |outcomes| == |inputs| &&
    exists states: seq<InputState> ::
      |states| == |inputs| + 1 && states[0] == before && states[|inputs|] == after &&
      forall i: nat | i < |inputs| ::
        InputTaken(fs, streams, stdinFile, inputs[i], states[i], states[i + 1], outcomes[i])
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

  // The read failed, not the open or the close.
  predicate ReadBroke(outcome: Outcome)
  {
    outcome.Taken? && outcome.result.Err? && C.ReadResultStage(outcome.result) !in {OpenFailed, CloseFailed}
  }

  // GNU ends the run at a read that fails while it copies the rest of an input. That is so when it counts bytes from
  // the start; when it counts bytes from the end, at a directory whose end it can seek to, as one of ext4; and with
  // lines from the start once the lines to leave out are read. tail.md names the inputs for which GNU does otherwise.
  predicate EndsRun(selection: Selection, delimiter: RawByte, outcome: Outcome)
  {
    ReadBroke(outcome) &&
    if selection.unit.CountBytes? then
      selection.fromStart || C.IOErrorErrno(outcome.result.e) == Errnos.EISDIR
    else
      selection.fromStart && multiset(C.ReadResultData(outcome.result))[delimiter] >= selection.count
  }

  // The data from which the printed part is selected. After a failed read GNU prints nothing from the end.
  function DataOf(selection: Selection, outcome: Outcome): Bytes
  {
    if outcome.NoStatus? || (ReadBroke(outcome) && !selection.fromStart) then []
    else C.ReadResultData(outcome.result)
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
    case NoStatus(error) => "tail: cannot fstat 'standard input': " + Utf8.Encode(ErrorReason(error)) + "\n"
    case Taken(result) =>
      if result.Ok? then []
      else
        var name := if input.Stdin? then "'standard input'"
                    else StringEscaping.SpecQuoteAfBytes(Utf8.Encode(input.path));
        var reason := Utf8.Encode(ErrorReason(result.e)) + "\n";
        if input.Stdin? || C.IOErrorIsReadFailure(result.e) then "tail: error reading " + name + ": " + reason
        else "tail: cannot open " + name + " for reading: " + reason
  }

  // The two writes for operand `i`: its header and what is selected of its data, then its diagnostic.
  ghost predicate InputWrite(
    selection: Selection, delimiter: RawByte, headers: bool, inputs: seq<Input>, outcomes: seq<Outcome>, i: nat,
    write: seq<Part>
  )
    requires i < |outcomes| <= |inputs|
  {
    exists selected: Bytes ::
      Selected(selection, delimiter, DataOf(selection, outcomes[i]), selected) &&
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
    then [Diag("tail: -: " + Utf8.Encode(C.CLocaleErrnoTextResult(Errnos.EBADF)) + "\n")]
    else []
  }

  // The report of a run that took `outcomes` from the first inputs and that ends with the writes `closing`.
  ghost predicate RunReport(
    selection: Selection, delimiter: RawByte, headers: bool, inputs: seq<Input>, outcomes: seq<Outcome>,
    closing: seq<Part>, report: Report
  )
    requires |outcomes| <= |inputs|
  {
    exists writes: seq<seq<Part>> ::
      |writes| == |outcomes| &&
      (forall i: nat | i < |outcomes| ::
         InputWrite(selection, delimiter, headers, inputs, outcomes, i, writes[i])) &&
      report == Report(Concat(writes) + closing,
                       if closing != [] || exists i: nat | i < |outcomes| :: Failed(outcomes[i]) then 1 else 0)
  }

  // A bad count decides first, then a digit among the options, --help or --version.
  twostate predicate PreparedSpec(raw: TailCmdRaw, io: BenchIO.IO, report: Report)
    reads io.stdinRegion
  {
    if Refuses(raw.counts) then
      io.stdin().bytes == old(io.stdin()).bytes &&
      exists i: nat :: FirstRefused(raw.counts, i) && report == Rejected(BadCountText(raw.counts[i]), 1)
    else if !raw.mode.ModeRun? then
      io.stdin().bytes == old(io.stdin()).bytes &&
      report == if raw.mode.ModeDigit? then
        Rejected("tail: option used in invalid context -- " + Utf8.EncodeChar(raw.mode.digit) + "\n", 1)
      else Printed(if raw.mode.ModeHelp? then HelpText() else VersionText(), 0)
    else if PrintsNothing(SelectionOf(raw)) then
      io.stdin().bytes == old(io.stdin()).bytes && report == Report([], 0)
    else
      var selection := SelectionOf(raw);
      var inputs := InputsOf(raw.operands);
      var headers := raw.headers.Always? || (raw.headers.ByNumber? && |inputs| > 1);
      var stdinFile := C.ObservedStandardFileResultFields(
                         old(io.stdin()), old(io.stdout()), old(io.stderr()), old(io.trustedStreams()), StandardInput);
      exists count: nat, outcomes: seq<Outcome>, after: InputState ::
        count <= |inputs| &&
        InputsTaken(old(io.fs()), old(io.trustedStreams()), stdinFile, inputs[..count], old(io.stdin()), after,
                    outcomes) &&
        io.stdin().bytes == after.bytes &&
        // The inputs are taken up to the first one that ends the run.
        (forall i: nat | i + 1 < count :: !EndsRun(selection, Delimiter(raw), outcomes[i])) &&
        var ended := count > 0 && EndsRun(selection, Delimiter(raw), outcomes[count - 1]);
        (count < |inputs| ==> ended) &&
        RunReport(selection, Delimiter(raw), headers, inputs, outcomes,
                  if ended then [] else ClosingWrites(inputs, stdinFile), report)
  }

  twostate predicate Spec(raw: TailCmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdinRegion, io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  }
}
