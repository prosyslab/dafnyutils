include "WcSchema.dfy"
include "../../../core/Decimal.dfy"
include "../../../core/Emission.dfy"
include "../../../core/InputFiles.dfy"
include "../../../core/Sequences.dfy"
include "../../../core/StringEscaping.dfy"

module WcSpec {
  import BenchIO
  import C = IOContract
  import Decimal
  import Errnos
  import StringEscaping
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened Emission
  import opened InputFiles
  import opened Sequences
  import opened WcSchema

  function HelpText(): Bytes
  {
    @"Usage: wc [OPTION]... [FILE]...
  or:  wc [OPTION]... --files0-from=F
Print newline, word, and byte counts for each FILE, and a total line if
more than one FILE is specified.  A word is a nonempty sequence of non white
space delimited by white space characters or by start or end of input.

With no FILE, or when FILE is -, read standard input.

The options below may be used to select which counts are printed, always in
the following order: newline, word, character, byte, maximum line length.
  -c, --bytes
         print the byte counts
  -m, --chars
         print the character counts
  -l, --lines
         print the newline counts
      --debug
         indicate what line count acceleration is used
      --files0-from=F
         read input from the files specified by
         NUL-terminated names in file F;
         If F is -, read names from standard input
  -L, --max-line-length
         print the maximum display width
  -w, --words
         print the word counts
      --total=WHEN
         when to print a line with total counts;
         WHEN can be: auto, always, only, never
      --help
         display this help and exit
      --version
         output version information and exit

Report bugs to: bug-coreutils@gnu.org
GNU coreutils home page: <https://www.gnu.org/software/coreutils/>
General help using GNU software: <https://www.gnu.org/gethelp/>
Report any translation bugs to <https://translationproject.org/team/>
Full documentation <https://www.gnu.org/software/coreutils/wc>
or available locally via: info '(coreutils) wc invocation'
"
  }

  function VersionText(): Bytes
  {
    @"wc (GNU coreutils) 9.10.13-2cf49
Copyright (C) 2026 Free Software Foundation, Inc.
License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.
This is free software: you are free to change and redistribute it.
There is NO WARRANTY, to the extent permitted by law.

Written by Paul Rubin and David MacKenzie.
"
  }

  // wc writes line by line. It ends at the first line of counts that it cannot write; --help and --version are
  // written to the end and reported without a reason.
  function OnWriteError(cmd: WcCmdRaw): OutputFailure
  {
    OutputFailure("wc: write error", 1, if cmd.mode.ModeRun? then AtOnce else ByLine)
  }

  // The name after the counts. Without operands there is none.
  function OutputName(operands: seq<string>, input: Input): string
  {
    if operands == [] then "" else if input.Stdin? then "-" else input.path
  }

  function ErrorName(operands: seq<string>, input: Input): string
  {
    if input.File? then input.path else if operands == [] then "standard input" else "-"
  }

  function InputErrorText(name: string, reason: string): Bytes
  {
    "wc: " + StringEscaping.SpecQuoteFBytes(Utf8.Encode(name)) + ": " + Utf8.Encode(reason) + "\n"
  }

  const EmptyNameText: Bytes := "wc: invalid zero-length file name\n"

  function CloseInputText(reason: string): Bytes
  {
    "wc: -: " + Utf8.Encode(reason) + "\n"
  }

  // The bytes that separate words in the C locale. GNU adds the non-breaking space unless POSIXLY_CORRECT is set.
  predicate Separator(byte: RawByte, posix: bool)
  {
    byte == ' ' || '\t' <= byte <= '\r' || (!posix && byte == 160 as char)
  }

  // A word starts at the byte at `p`.
  predicate WordStart(data: Bytes, posix: bool, p: nat)
    requires p < |data|
  {
    !Separator(data[p], posix) && (p == 0 || Separator(data[p - 1], posix))
  }

  // The display column after `byte`, which stands at column `column`.
  function NextColumn(byte: RawByte, column: nat): nat
  {
    if byte == '\n' || byte == '\r' || byte == 12 as char then 0
    else if byte == '\t' then column + 8 - column % 8
    else if ' ' <= byte <= '~' then column + 1
    else column
  }

  datatype Counts = Counts(lines: nat, words: nat, chars: nat, bytes: nat, width: nat)

  ghost predicate Largest(values: seq<nat>, largest: nat)
  {
    largest in values && forall value | value in values :: value <= largest
  }

  // The counts of `data`. In the C locale a character is a byte. The width is that of the widest line.
  ghost predicate Counted(data: Bytes, posix: bool, counts: Counts)
  {
    counts.lines == |set p: nat | p < |data| && data[p] == '\n'| &&
    counts.words == |set p: nat | p < |data| && WordStart(data, posix, p)| &&
    counts.chars == |data| &&
    counts.bytes == |data| &&
    exists columns: seq<nat> ::
      |columns| == |data| + 1 && columns[0] == 0 &&
      (forall p: nat | p < |data| :: columns[p + 1] == NextColumn(data[p], columns[p])) &&
      Largest(columns, counts.width)
  }

  ghost function Sum(values: seq<nat>): nat
  {
    if values == [] then 0 else Sum(values[..|values| - 1]) + values[|values| - 1]
  }

  // The counts of the total line: the sum of every count and the largest width.
  ghost predicate Totals(counts: seq<Counts>, total: Counts)
  {
    total.lines == Sum(seq(|counts|, i requires 0 <= i < |counts| => counts[i].lines)) &&
    total.words == Sum(seq(|counts|, i requires 0 <= i < |counts| => counts[i].words)) &&
    total.chars == Sum(seq(|counts|, i requires 0 <= i < |counts| => counts[i].chars)) &&
    total.bytes == Sum(seq(|counts|, i requires 0 <= i < |counts| => counts[i].bytes)) &&
    Largest(seq(|counts|, i requires 0 <= i < |counts| => counts[i].width), total.width)
  }

  // Without a selected count, wc shows lines, words and bytes.
  function CountsSelected(raw: WcCmdRaw): WcCmdRaw
  {
    if raw.lines || raw.words || raw.chars || raw.bytes || raw.maxLine then raw
    else raw.(lines := true, words := true, bytes := true)
  }

  // The selected counts in the order in which they are printed.
  function Shown(cmd: WcCmdRaw, counts: Counts): seq<nat>
  {
    (if cmd.lines then [counts.lines] else []) +
    (if cmd.words then [counts.words] else []) +
    (if cmd.chars then [counts.chars] else []) +
    (if cmd.bytes then [counts.bytes] else []) +
    (if cmd.maxLine then [counts.width] else [])
  }

  // What the number width depends on for one input: the size of a regular file, that it is a file of another
  // kind, or nothing if stat fails.
  datatype Status = SizedFile(size: nat) | OtherFile | NoFile

  function Size(status: Status): nat
  {
    if status.SizedFile? then status.size else 0
  }

  // The status that GNU gets for `input`. The size of a regular standard input is the offset at the start plus
  // the `delivered` bytes that were read from it.
  ghost predicate StatusOf(
    input: Input, fs: FileSystem, times: StatusTimeObservations, failures: NativeFailureRequest -> int,
    stdinFile: IOResult<StandardFile>, delivered: nat, status: Status
  )
  {
    match input
    case Stdin =>
      status ==
      (match stdinFile
       case Err(_) => NoFile
       case Ok(file) =>
         if !file.kind.RegularKind? then OtherFile
         else SizedFile((if file.position.AtOffset? then file.position.offset else 0) + delivered))
    case File(path) =>
      exists ordinal: nat, ok: bool, found: FileStatus, err: int ::
        C.ObservedNativeFileStatusContractFields(times, failures, ordinal, fs, path, true, ok, found, err) &&
        status == (if !ok then NoFile else if found.kind.RegularKind? then SizedFile(found.storage.size) else OtherFile)
  }

  // The width of every number: the digits of the size of all regular inputs together, and at least 7 if an input
  // is a file of another kind. One count of one input is not padded.
  ghost predicate NumberWidth(
    cmd: WcCmdRaw, fs: FileSystem, times: StatusTimeObservations, failures: NativeFailureRequest -> int,
    stdinFile: IOResult<StandardFile>, delivered: nat, width: nat
  )
  {
    var inputs := InputsOf(cmd.operands);
    if |inputs| == 1 && |Shown(cmd, Counts(0, 0, 0, 0, 0))| == 1 then width == 1
    else
      exists statuses: seq<Status> ::
        |statuses| == |inputs| &&
        (forall i: nat | i < |inputs| :: StatusOf(inputs[i], fs, times, failures, stdinFile, delivered, statuses[i])) &&
        var digits := |Decimal.NatText(Sum(seq(|statuses|, i requires 0 <= i < |statuses| => Size(statuses[i]))))|;
        width == if OtherFile in statuses && digits < 7 then 7 else digits
  }

  function Padded(text: Bytes, width: nat): Bytes
  {
    seq(if |text| < width then width - |text| else 0, _ => ' ') + text
  }

  // The numbers, each right-aligned in `width` columns, then the name. A name with a newline is quoted.
  function Line(numbers: seq<nat>, width: nat, name: string): Bytes
  {
    Concat(seq(|numbers|, i requires 0 <= i < |numbers| =>
             (if i == 0 then "" else " ") + Padded(Utf8.Encode(Decimal.NatText(numbers[i])), width))) +
    (if name == "" then ""
     else " " + (if '\n' in name then StringEscaping.SpecQuoteFBytes(Utf8.Encode(name)) else Utf8.Encode(name))) +
    "\n"
  }

  // The bytes that wc counts for an input. It does not open an empty name.
  function Data(input: Input, result: IOResult<Bytes>): Bytes
  {
    if input == File("") then [] else C.ReadResultData(result)
  }

  predicate Failed(input: Input, result: IOResult<Bytes>)
  {
    input == File("") || result.Err?
  }

  // The line and the diagnostic of one input. There is a line for every input that could be opened, also if
  // reading or closing it failed later.
  ghost function InputWrites(
    cmd: WcCmdRaw, input: Input, result: IOResult<Bytes>, counts: Counts, width: nat
  ): seq<Part>
  {
    var counted := input != File("") && C.ReadResultStage(result) != OpenFailed;
    [ Out(if counted then Line(Shown(cmd, counts), width, OutputName(cmd.operands, input)) else []),
      Diag(if input == File("") then EmptyNameText
           else if result.Err? then InputErrorText(ErrorName(cmd.operands, input), ErrorReason(result.e))
           else []) ]
  }

  // GNU closes standard input at the end if it was an operand. That fails if the descriptor was never open.
  ghost function ClosingWrites(inputs: seq<Input>, stdinFile: IOResult<StandardFile>): seq<Part>
  {
    if Stdin in inputs && stdinFile.Err? && C.IOErrorErrno(stdinFile.e) == Errnos.EBADF
    then [Diag(CloseInputText(C.CLocaleErrnoTextResult(Errnos.EBADF)))]
    else []
  }

  // The writes of a run whose inputs gave `results`: those of each input, the total line if there are several
  // operands, and the closing writes.
  ghost predicate RunReport(
    cmd: WcCmdRaw, posix: bool, results: seq<IOResult<Bytes>>, width: nat, closing: seq<Part>, report: Report
  )
    requires |results| == |InputsOf(cmd.operands)|
  {
    var inputs := InputsOf(cmd.operands);
    exists counts: seq<Counts>, writes: seq<seq<Part>>, total: Counts ::
      |counts| == |inputs| && |writes| == |inputs| &&
      (forall i: nat | i < |inputs| ::
         Counted(Data(inputs[i], results[i]), posix, counts[i]) &&
         writes[i] == InputWrites(cmd, inputs[i], results[i], counts[i], width)) &&
      Totals(counts, total) &&
      report.parts ==
      Concat(writes) +
      (if |cmd.operands| > 1 then [Out(Line(Shown(cmd, total), width, "total"))] else []) +
      closing &&
      report.exit == if closing != [] || exists i: nat | i < |inputs| :: Failed(inputs[i], results[i]) then 1 else 0
  }

  twostate predicate PreparedSpec(raw: WcCmdRaw, io: BenchIO.IO, report: Report)
    reads io.stdinRegion
  {
    if raw.mode.ModeRun? then
      var cmd := CountsSelected(raw);
      var inputs := InputsOf(raw.operands);
      var stdinFile := C.ObservedStandardFileResultFields(
                         old(io.stdin()), old(io.stdout()), old(io.stderr()), old(io.trustedStreams()), StandardInput);
      exists results: seq<IOResult<Bytes>>, after: InputState, width: nat ::
        InputsRead(inputs, old(io.fs()), old(io.trustedStreams()), old(io.stdin()), after, results) &&
        io.stdin().bytes == after.bytes &&
        NumberWidth(
          cmd, old(io.fs()), io.statusObservations(), old(io.trustedNativeFailures()), stdinFile,
          |Concat(seq(|results|, i requires 0 <= i < |results| =>
                    if i < |inputs| && inputs[i].Stdin? then C.ReadResultData(results[i]) else []))|,
          width) &&
        RunReport(cmd, "POSIXLY_CORRECT" in old(io.env()), results, width, ClosingWrites(inputs, stdinFile), report)
    else
      io.stdin().bytes == old(io.stdin()).bytes &&
      report == Printed(if raw.mode.ModeHelp? then HelpText() else VersionText(), 0)
  }

  twostate predicate Spec(raw: WcCmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdinRegion, io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError(raw), exit)
  }
}
