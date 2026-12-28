include "../../../core/CliText.dfy"
include "../../../core/StringEscaping.dfy"
include "../../../core/World.dfy"
include "../../../core/Utf8.dfy"
include "../../../core/IO.dfy"
include "../../../core/IOContract.dfy"
include "UniqSchema.dfy"

module UniqSpec {

  const StdinReadErrorMessageText0: BenchWorld.Bytes := "uniq: error reading 'standard input': "

  const StdinReadErrorMessageText1: BenchWorld.Bytes := "\n"

  const ReadErrorMessageSpecText0: BenchWorld.Bytes := "uniq: error reading "

  const ReadErrorMessageSpecText1: BenchWorld.Bytes := ": "

  const ReadErrorMessageSpecText2: BenchWorld.Bytes := "\n"

  const ReadErrorMessageSpecText3: BenchWorld.Bytes := "uniq: "

  const ReadErrorMessageSpecText4: BenchWorld.Bytes := ": "

  const ReadErrorMessageSpecText5: BenchWorld.Bytes := "\n"

  const StreamWriteErrorMessageText0: BenchWorld.Bytes := "uniq: write error: "

  const StreamWriteErrorMessageText1: BenchWorld.Bytes := "\n"

  import StreamContract = IOContract
  import StreamUtf8 = Utf8Semantics

  import Result = Results
  import BenchIO
  import BenchWorld
  import IOContract
  import Utf8 = Utf8Semantics
  import CliText
  import UniqSchema
  import SE = StringEscaping

  datatype Group = Group(line: BenchWorld.Bytes, count: nat)

  function HelpTextSpec(): BenchWorld.Bytes
  {
    "Usage: uniq [OPTION]... [INPUT [OUTPUT]]\n"
    + "Filter adjacent matching lines from INPUT (or standard input),\n"
    + "writing to OUTPUT (or standard output).\n"
    + "\n"
    + "With no options, matching lines are merged to the first occurrence.\n"
    + "\n"
    + "Mandatory arguments to long options are mandatory for short options too.\n"
    + "  -c, --count\n"
    + "         prefix lines by the number of occurrences\n"
    + "  -d, --repeated\n"
    + "         only print duplicate lines, one for each group\n"
    + "  -D\n"
    + "         print all duplicate lines\n"
    + "      --all-repeated[=METHOD]\n"
    + "         like -D, but allow separating groups with an empty line;\n"
    + "         METHOD={none(default),prepend,separate}\n"
    + "  -f, --skip-fields=N\n"
    + "         avoid comparing the first N fields\n"
    + "      --group[=METHOD]\n"
    + "         show all items, separating groups with an empty line;\n"
    + "         METHOD={separate(default),prepend,append,both}\n"
    + "  -i, --ignore-case\n"
    + "         ignore differences in case when comparing\n"
    + "  -s, --skip-chars=N\n"
    + "         avoid comparing the first N characters\n"
    + "  -u, --unique\n"
    + "         only print unique lines\n"
    + "  -z, --zero-terminated\n"
    + "         line delimiter is NUL, not newline\n"
    + "  -w, --check-chars=N\n"
    + "         compare no more than N characters in lines\n"
    + "      --help\n"
    + "         display this help and exit\n"
    + "      --version\n"
    + "         output version information and exit\n"
    + "\n"
    + "A field is a run of blanks (usually spaces and/or TABs), then non-blank\n"
    + "characters.  Fields are skipped before chars.\n"
    + "\n"
    + "'uniq' does not detect repeated lines unless they are adjacent.\n"
    + "You may want to sort the input first, or use 'sort -u' without 'uniq'.\n"
    + "\n"
    + "Report bugs to: bug-coreutils@gnu.org\n"
    + "GNU coreutils home page: <https://www.gnu.org/software/coreutils/>\n"
    + "General help using GNU software: <https://www.gnu.org/gethelp/>\n"
    + "Report any translation bugs to <https://translationproject.org/team/>\n"
    + "Full documentation <https://www.gnu.org/software/coreutils/uniq>\n"
    + "or available locally via: info '(coreutils) uniq invocation'\n"
  }

  function VersionTextSpec(): BenchWorld.Bytes
  {
    "uniq (GNU coreutils) 9.10.13-2cf49\n"
    + "Copyright (C) 2026 Free Software Foundation, Inc.\n"
    + "License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.\n"
    + "This is free software: you are free to change and redistribute it.\n"
    + "There is NO WARRANTY, to the extent permitted by law.\n"
    + "\n"
    + "Written by Richard M. Stallman and David MacKenzie.\n"
  }

  function ErrnoText(err: BenchWorld.IOError): string
  {
    match err
    case NoSuchFile => "No such file or directory"
    case IsDirectory => "Is a directory"
    case NotDirectory => "Not a directory"
    case PermissionDenied => "Permission denied"
    case InvalidPath => "Too many levels of symbolic links"
    case Other(msg) => msg
    case ReadFailure(_, message, _, _) => message
    case NativeFailure(_, message) => message
    case WriteFailure(_, message, _, _) => message
    case StreamFailure(_, message, _, _) => message
    case TimeParseFailure(message, _, _) => message
  }

  function QuoteIfNeeded(path: string): BenchWorld.Bytes
  {
    SE.SpecQuoteFBytes(Utf8.Encode(path))
  }

  function StdinReadErrorMessage(error: BenchWorld.IOError): BenchWorld.Bytes
  {
    StdinReadErrorMessageText0 + Utf8.Encode(ErrnoText(error)) + StdinReadErrorMessageText1
  }

  function ReadErrorMessageSpec(path: BenchWorld.Path, err: BenchWorld.IOError): BenchWorld.Bytes
  {
    if IOContract.IOErrorIsDirectory(err) then
      ReadErrorMessageSpecText0 + SE.SpecQuoteAfBytes(Utf8.Encode(path)) +
      ReadErrorMessageSpecText1 + Utf8.Encode(ErrnoText(err)) + ReadErrorMessageSpecText2
    else
      ReadErrorMessageSpecText3 + QuoteIfNeeded(path) + ReadErrorMessageSpecText4 + Utf8.Encode(ErrnoText(err)) + ReadErrorMessageSpecText5
  }

  // Formal specification gap: non-"-" OUTPUT operands are intentionally
  // rejected in this benchmark relation until World/IO can model file-content
  // writes and truncation.
  function UnsupportedOutputMessageSpec(path: BenchWorld.Path): BenchWorld.Bytes
  {
    CliText.NotSupportedText("uniq", "output file " + SE.SpecLocaleQuoteBytes(Utf8.Encode(path)))
  }

  function UnsupportedSkipCharsMessageSpec(operand: string): BenchWorld.Bytes
  {
    CliText.NotSupportedText("uniq", "operand " + SE.SpecLocaleQuoteBytes(Utf8.Encode(operand)))
  }

  function ExtraOperandMessageSpec(operand: string): BenchWorld.Bytes
  {
    "uniq: extra operand " + SE.SpecLocaleQuoteBytes(Utf8.Encode(operand)) + "\n" + CliText.TryHelpText("uniq")
  }

  function InputFromOperands(operands: seq<string>): UniqSchema.Input
  {
    if |operands| > 0 && operands[0] != "-" then
      UniqSchema.File(operands[0])
    else
      UniqSchema.Stdin
  }

  function Command(raw: UniqSchema.UniqCmdRaw): UniqSchema.UniqCmd
  {
    var operandMode := UniqSchema.OperandMode(raw.operands, raw.operandsAmongOptions, 0);
    var mode :=
      if operandMode.ModeExtraOperand? then operandMode
      else if raw.seenHelp then UniqSchema.ModeHelp
      else if raw.seenVersion then UniqSchema.ModeVersion
      else if operandMode != UniqSchema.ModeRun then operandMode
      else if |raw.operands| == 2 && raw.operands[1] != "-" then UniqSchema.ModeUnsupportedOutput(raw.operands[1])
      else UniqSchema.ModeRun;
    UniqSchema.UniqCmd(
      mode,
      raw.seenCount,
      !raw.seenRepeated,
      !raw.seenUnique,
      raw.seenIgnoreCase,
      raw.skipFields,
      InputFromOperands(raw.operands)
    )
  }

  function LowerAscii(ch: BenchWorld.RawByte): BenchWorld.RawByte
  {
    var code := ch as int;
    if ('A' as int) <= code <= ('Z' as int) then
      (code + (('a' as int) - ('A' as int))) as char
    else
      ch
  }

  function EqualFoldAscii(a: BenchWorld.Bytes, b: BenchWorld.Bytes): bool
    decreases |a|
  {
    if |a| != |b| then
      false
    else if |a| == 0 then
      true
    else
      LowerAscii(a[0]) == LowerAscii(b[0]) && EqualFoldAscii(a[1..], b[1..])
  }

  function IsFieldBlank(ch: BenchWorld.RawByte): bool
  {
    ch == ' ' || ch == '\t'
  }

  ghost predicate FieldStepWitness(
    line: BenchWorld.Bytes, lo: nat, hi: nat, middle: nat
  )
  {
    lo < hi <= |line| &&
    lo <= middle <= hi &&
    (forall i: nat :: lo <= i < middle ==> IsFieldBlank(line[i])) &&
    (forall i: nat :: middle <= i < hi ==> !IsFieldBlank(line[i])) &&
    (middle == hi ==> hi == |line|) &&
    (hi < |line| ==> IsFieldBlank(line[hi]))
  }

  ghost predicate FieldStep(line: BenchWorld.Bytes, lo: nat, hi: nat)
  {
    exists middle: nat :: FieldStepWitness(line, lo, hi, middle)
  }

  ghost predicate FieldSkipFromRelation(
    line: BenchWorld.Bytes, start: nat, count: nat, cut: nat
  )
  {
    exists cuts: seq<nat> ::
      1 <= |cuts| <= count + 1 &&
      cuts[0] == start &&
      (forall i: nat :: i + 1 < |cuts| ==> FieldStep(line, cuts[i], cuts[i + 1])) &&
      (|cuts| - 1 == count || cuts[|cuts| - 1] == |line|) &&
      cut == cuts[|cuts| - 1]
  }

  ghost predicate FieldSkipRelation(
    line: BenchWorld.Bytes, count: nat, suffix: BenchWorld.Bytes
  )
  {
    exists cut: nat ::
      FieldSkipFromRelation(line, 0, count, cut) &&
      cut <= |line| &&
      suffix == line[cut..]
  }

  ghost predicate LinesEqual(
    cmd: UniqSchema.UniqCmd, a: BenchWorld.Bytes, b: BenchWorld.Bytes
  )
  {
    exists left: BenchWorld.Bytes, right: BenchWorld.Bytes ::
      FieldSkipRelation(a, cmd.skipFields, left) &&
      FieldSkipRelation(b, cmd.skipFields, right) &&
      (if cmd.ignoreCase then EqualFoldAscii(left, right) else left == right)
  }

  ghost predicate FragmentsConcatenate(
    fragments: seq<BenchWorld.Bytes>,
    combined: BenchWorld.Bytes,
    cuts: seq<nat>
  )
  {
    |cuts| == |fragments| + 1 &&
    cuts[0] == 0 &&
    cuts[|cuts| - 1] == |combined| &&
    forall i {:trigger cuts[i]} :: 0 <= i < |fragments| ==>
                                     cuts[i] <= cuts[i + 1] &&
                                     cuts[i + 1] <= |combined| &&
                                     cuts[i + 1] == cuts[i] + |fragments[i]| &&
                                     combined[cuts[i]..cuts[i + 1]] == fragments[i]
  }

  ghost predicate RecordPartitionWitnessRelation(
    data: BenchWorld.Bytes,
    records: seq<BenchWorld.Bytes>,
    terminated: seq<bool>,
    fragments: seq<BenchWorld.Bytes>,
    cuts: seq<nat>
  )
  {
    |records| == |terminated| == |fragments| &&
    (|data| == 0) == (|records| == 0) &&
    (forall i :: 0 <= i < |records| ==>
                   |fragments[i]| > 0 &&
                   fragments[i] ==
                   records[i] + (if terminated[i] then ['\n'] else []) &&
                   '\n' !in records[i] &&
                   (i + 1 < |records| ==> terminated[i])) &&
    FragmentsConcatenate(fragments, data, cuts)
  }

  ghost predicate RecordsConcatenate(
    runs: seq<seq<BenchWorld.Bytes>>,
    records: seq<BenchWorld.Bytes>,
    cuts: seq<nat>
  )
  {
    |cuts| == |runs| + 1 &&
    cuts[0] == 0 &&
    cuts[|cuts| - 1] == |records| &&
    forall i {:trigger cuts[i]} :: 0 <= i < |runs| ==>
                                     cuts[i] <= cuts[i + 1] &&
                                     cuts[i + 1] <= |records| &&
                                     cuts[i + 1] == cuts[i] + |runs[i]| &&
                                     records[cuts[i]..cuts[i + 1]] == runs[i]
  }

  ghost predicate RecordPartitionRelation(
    data: BenchWorld.Bytes,
    records: seq<BenchWorld.Bytes>,
    terminated: seq<bool>
  )
  {
    exists fragments: seq<BenchWorld.Bytes>, cuts: seq<nat> ::
      RecordPartitionWitnessRelation(
        data, records, terminated, fragments, cuts
      )
  }

  ghost predicate RunPartitionWitnessRelation(
    command: UniqSchema.UniqCmd,
    records: seq<BenchWorld.Bytes>,
    groups: seq<Group>,
    runs: seq<seq<BenchWorld.Bytes>>,
    cuts: seq<nat>
  )
  {
    |groups| == |runs| &&
    (|records| == 0) == (|groups| == 0) &&
    (forall i :: 0 <= i < |groups| ==>
                   |runs[i]| > 0 &&
                   groups[i].count == |runs[i]| &&
                   groups[i].line == runs[i][0] &&
                   (forall j :: 0 <= j < |runs[i]| ==>
                                  LinesEqual(command, groups[i].line, runs[i][j])) &&
                   (i + 1 < |groups| ==>
                      !LinesEqual(command, groups[i].line, groups[i + 1].line))) &&
    RecordsConcatenate(runs, records, cuts)
  }

  ghost predicate RunPartitionRelation(
    command: UniqSchema.UniqCmd,
    records: seq<BenchWorld.Bytes>,
    groups: seq<Group>
  )
  {
    exists runs: seq<seq<BenchWorld.Bytes>>, cuts: seq<nat> ::
      RunPartitionWitnessRelation(
        command, records, groups, runs, cuts
      )
  }

  function DigitChar(d: int): BenchWorld.RawByte
  {
    if 0 <= d < 10 then
      (d + ('0' as int)) as char
    else
      '0'
  }

  function Digits(n: nat): BenchWorld.Bytes
    decreases n
  {
    if n < 10 then
      [DigitChar(n as int)]
    else
      Digits(n / 10) + [DigitChar((n % 10) as int)]
  }

  function PadLeft(text: BenchWorld.Bytes, width: int): BenchWorld.Bytes
    decreases width - |text|
  {
    if |text| >= width then
      text
    else
      PadLeft([' '] + text, width)
  }

  function CountPrefix(count: nat): BenchWorld.Bytes
  {
    PadLeft(Digits(count), 7) + [' ']
  }

  function ShouldOutputGroup(cmd: UniqSchema.UniqCmd, group: Group): bool
  {
    (group.count == 1 && cmd.outputUnique) ||
    (group.count > 1 && cmd.outputRepeated)
  }

  ghost predicate GroupRenderRelation(
    command: UniqSchema.UniqCmd,
    group: Group,
    outputRecord: BenchWorld.Bytes
  )
  {
    outputRecord ==
    if ShouldOutputGroup(command, group) then
      (if command.countOccurrences then CountPrefix(group.count) else []) +
      group.line + ['\n']
    else
      []
  }

  ghost predicate OutputWitnessRelation(
    command: UniqSchema.UniqCmd,
    data: BenchWorld.Bytes,
    output: BenchWorld.Bytes,
    records: seq<BenchWorld.Bytes>,
    terminated: seq<bool>,
    groups: seq<Group>,
    outputFragments: seq<BenchWorld.Bytes>,
    outputCuts: seq<nat>
  )
  {
    RecordPartitionRelation(data, records, terminated) &&
    RunPartitionRelation(command, records, groups) &&
    |outputFragments| == |groups| &&
    (forall i :: 0 <= i < |groups| ==>
                   GroupRenderRelation(command, groups[i], outputFragments[i])) &&
    FragmentsConcatenate(outputFragments, output, outputCuts)
  }

  ghost predicate OutputRelation(
    command: UniqSchema.UniqCmd,
    data: BenchWorld.Bytes,
    output: BenchWorld.Bytes
  )
  {
    exists records: seq<BenchWorld.Bytes>,
      terminated: seq<bool>,
      groups: seq<Group>,
      outputFragments: seq<BenchWorld.Bytes>,
      outputCuts: seq<nat> ::
      OutputWitnessRelation(
        command, data, output, records, terminated, groups,
        outputFragments, outputCuts
      )
  }

  twostate predicate InputTraceRelation(
    command: UniqSchema.UniqCmd,
    io: BenchIO.IO,
    new readResults: seq<BenchWorld.IOResult<BenchWorld.Bytes>>,
    new stdoutPart: BenchWorld.Bytes,
    new stderrPart: BenchWorld.Bytes,
    hadError: bool
  )
    reads io.stdinRegion
  {
    |readResults| == 1 &&
    match command.input
    case Stdin =>
      readResults[0] == IOContract.ObservedReadStdinResultFields(old(io.stdin()), old(io.trustedStreams())) &&
      OutputRelation(command, IOContract.ReadResultData(readResults[0]), stdoutPart) &&
      stderrPart == (if readResults[0].Err? then StdinReadErrorMessage(readResults[0].e) else []) &&
      hadError == readResults[0].Err?
    case File(path) =>
      readResults[0] == IOContract.ObservedReadFileResultFields(
        old(io.fs()), old(io.stdin()), old(io.trustedStreams()), path
      ) &&
      match readResults[0]
      case Ok(data) =>
        OutputRelation(command, data, stdoutPart) &&
        stderrPart == [] &&
        !hadError
      case Err(err) =>
        stdoutPart == [] &&
        stderrPart == ReadErrorMessageSpec(path, err) &&
        hadError
  }

  twostate predicate PreparedSpec(raw: UniqSchema.UniqCmdRaw, io: BenchIO.IO, exit: int, plannedStdout: BenchWorld.Bytes, plannedStderr: BenchWorld.Bytes)
    reads io.stdinRegion
  {
    var cmd := Command(raw);
    match cmd.mode
    case ModeHelp =>
      io.stdin().bytes == old(io.stdin()).bytes &&
      plannedStdout == HelpTextSpec() &&
      plannedStderr == [] &&
      exit == 0
    case ModeVersion =>
      io.stdin().bytes == old(io.stdin()).bytes &&
      plannedStdout == VersionTextSpec() &&
      plannedStderr == [] &&
      exit == 0
    case ModeUnsupportedOutput(path) =>
      io.stdin().bytes == old(io.stdin()).bytes &&
      plannedStdout == [] &&
      plannedStderr == UnsupportedOutputMessageSpec(path) &&
      exit == 1
    case ModeUnsupportedSkipChars(operand) =>
      io.stdin().bytes == old(io.stdin()).bytes &&
      plannedStdout == [] &&
      plannedStderr == UnsupportedSkipCharsMessageSpec(operand) &&
      exit == 1
    case ModeExtraOperand(operand) =>
      io.stdin().bytes == old(io.stdin()).bytes &&
      plannedStdout == [] &&
      plannedStderr == ExtraOperandMessageSpec(operand) &&
      exit == 1
    case ModeRun =>
      exists readResults: seq<BenchWorld.IOResult<BenchWorld.Bytes>>,
        stdoutPart: BenchWorld.Bytes,
        stderrPart: BenchWorld.Bytes,
        hadError: bool ::
        InputTraceRelation(
          cmd, io, readResults, stdoutPart, stderrPart, hadError
        ) &&
        io.stdin().bytes ==
        (match cmd.input
         case Stdin => IOContract.ObservedReadStdinRemainingFields(old(io.stdin()), old(io.trustedStreams())).bytes
         case File(_) => old(io.stdin()).bytes) &&
        plannedStdout == stdoutPart &&
        plannedStderr == stderrPart &&
        exit == (if hadError then 1 else 0)
  }

  function Emits(raw: UniqSchema.UniqCmdRaw): bool
  {
    true
  }

  function StreamWriteErrorMessage(message: string): BenchWorld.Bytes
  {
    StreamUtf8.Encode(StreamWriteErrorMessageText0 + message + StreamWriteErrorMessageText1)
  }

  ghost predicate EmitFields(
    observations: (BenchWorld.TrustedStreamRequest) -> BenchWorld.TrustedStreamResult,
    beforeStdout: BenchWorld.Bytes, beforeStderr: BenchWorld.Bytes,
    afterStdout: BenchWorld.Bytes, afterStderr: BenchWorld.Bytes,
    out: BenchWorld.Bytes, diagnostics: BenchWorld.Bytes,
    normalExit: int, exit: int
  )
  {
    var stdoutResult := if out == [] then BenchWorld.StreamWriteResult(0, beforeStdout, 0)
                        else observations(BenchWorld.StreamWriteStdout(beforeStdout, out));
    stdoutResult.StreamWriteResult? &&
    var errors := diagnostics + (if stdoutResult.err == 0 then [] else
                                 StreamWriteErrorMessage(StreamContract.CLocaleErrnoTextResult(stdoutResult.err)));
    var stderrResult := if errors == [] then BenchWorld.StreamWriteResult(0, beforeStderr, 0)
                        else observations(BenchWorld.StreamWriteStderr(beforeStderr, errors));
    stderrResult.StreamWriteResult? &&
    (if out == [] then afterStdout == beforeStdout else StreamContract.WriteStdoutSpec(
       beforeStdout, observations, afterStdout, out, stdoutResult.committed, stdoutResult.err)) &&
    (if errors == [] then afterStderr == beforeStderr else StreamContract.WriteStderrSpec(
       beforeStderr, observations, afterStderr, errors, stderrResult.committed, stderrResult.err)) &&
    exit == (if stdoutResult.err != 0 || stderrResult.err != 0 then 1 else normalExit)
  }

  twostate predicate Emission(raw: UniqSchema.UniqCmdRaw, io: BenchIO.IO,
                              out: BenchWorld.Bytes, diagnostics: BenchWorld.Bytes,
                              normalExit: int, exit: int)
    reads io.stdoutRegion, io.stderrRegion
  {
    if Emits(raw) then
      EmitFields(old(io.trustedStreams()), old(io.stdout()), old(io.stderr()),
                 io.stdout(), io.stderr(), out, diagnostics, normalExit, exit)
    else
      io.stdout() == old(io.stdout()) && io.stderr() == old(io.stderr()) &&
      exit == normalExit
  }

  twostate predicate Spec(raw: UniqSchema.UniqCmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdinRegion, io.stdoutRegion, io.stderrRegion
  {
    exists out: BenchWorld.Bytes, diagnostics: BenchWorld.Bytes, normalExit: int ::
      PreparedSpec(raw, io, normalExit,
                   out, diagnostics) &&
      Emission(raw, io, out, diagnostics, normalExit, exit)
  }
}
