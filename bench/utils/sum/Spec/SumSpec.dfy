include "../Spec/SumSchema.dfy"
include "../../../core/Utf8.dfy"
include "../../../core/IO.dfy"
include "../../../core/IOContract.dfy"
include "../../../core/StringEscaping.dfy"
include "../Impl/CliSupport.dfy"

module SumSpec {
  import BenchIO
  import BenchWorld
  import CliTypes
  import Schema = SumSchema
  import C = IOContract
  import Utf8 = Utf8Semantics
  import SE = StringEscaping
  import CliModel

  function InputsFromOperands(operands: seq<string>): seq<Schema.Input>
  {
    seq(|operands|, i requires 0 <= i < |operands| =>
      if operands[i] == "-" then Schema.Stdin else Schema.File(operands[i]))
  }

  // The earlier of --help and --version wins; the later of -r and -s wins.
  // If there's no operands, it doesn't print name with it.
  function Command(raw: Schema.SumCmdRaw): Schema.SumCmd
  {
    var mode :=
      if raw.seenHelp && (!raw.seenVersion || raw.helpTokenIndex < raw.versionTokenIndex) then
        Schema.ModeHelp
      else if raw.seenVersion then
        Schema.ModeVersion
      else
      if raw.seenS && (!raw.seenR || raw.rTokenIndex < raw.sTokenIndex) then
        Schema.ModeRunSysv
      else
        Schema.ModeRunBSD;
    var printNames := |raw.operands| > 0;
    var inputs := if printNames then InputsFromOperands(raw.operands) else [Schema.Stdin];
    Schema.SumCmd(mode, printNames, inputs)
  }

  function InputName(input: Schema.Input): string
  {
    match input
    case Stdin => "-"
    case File(path) => path
  }

  // GNU: error (0, errno, "%s", quotef (filename)) with program name "sum".
  ghost function ReadErrorMessage(input: Schema.Input, err: BenchWorld.IOError): BenchWorld.Bytes
  {
    Utf8.Encode("sum: ")
    + SE.SpecQuoteFBytes(Utf8.Encode(InputName(input)))
    + Utf8.Encode(": " + C.CLocaleErrnoTextResult(C.IOErrorErrno(err)) + "\n")
  }

  const TryHelpText: string := "Try 'sum --help' for more information.\n"

  // Find the first token that is not in option.
  function FirstUnknownShort(token: string, i: nat): char
    decreases |token| - i
  {
    if i >= |token| then
      '?'
    else if token[i] !in "rs" then
      token[i]
    else
      FirstUnknownShort(token, i + 1)
  }

  // The option name of a "--name" or "--name=value" token, without the dashes.
  function LongName(token: string): string
  {
    var body := if |token| >= 2 then token[2..] else "";
    var eq := CliModel.FindChar(body, '=');
    if eq >= 0 then body[..eq] else body
  }

  // The long option a (possibly abbreviated) name selects; GNU reports its full name.
  function LongOptionFullName(name: string): string
  {
    if CliModel.HasPrefix("sysv", name) then
      "--sysv"
    else if CliModel.HasPrefix("help", name) then
      "--help"
    else
      "--version"
  }

  function ParseErrorText(err: CliTypes.ParseError): BenchWorld.Bytes
  {
    var token := err.rawToken;
    match err.kind
    case UnknownOption =>
      if CliModel.HasPrefix(token, "--") then
        Utf8.Encode("sum: unrecognized option '" + token + "'\n" + TryHelpText)
      else
        // Find invalid character and print its first byte. Taking encodeChar and [0] is due to non-ascii character.
        Utf8.Encode("sum: invalid option -- '") + [Utf8.EncodeChar(FirstUnknownShort(token, 1))[0]]
        + Utf8.Encode("'\n" + TryHelpText)
    case UnexpectedValue =>
      Utf8.Encode("sum: option '" + LongOptionFullName(LongName(token)) + "' doesn't allow an argument\n" + TryHelpText)
    // Only the empty name ("--=x") prefixes more than one of sum's long options.
    case Ambiguous =>
      Utf8.Encode("sum: option '" + token + "' is ambiguous; possibilities: '--sysv' '--help' '--version'\n"
                  + TryHelpText)
    // Unreachable
    case MissingValue =>
      Utf8.Encode("sum: option '" + token + "' requires an argument\n" + TryHelpText)
  }

  function HelpText(): BenchWorld.Bytes
  {
    "Usage: sum [OPTION]... [FILE]...\n"
    + "Print or check BSD (16-bit) checksums.\n"
    + "Legacy interface to the cksum utility.\n"
    + "\n"
    + "With no FILE, or when FILE is -, read standard input.\n"
    + "  -r\n"
    + "         use BSD sum algorithm (the default), use 1K blocks\n"
    + "  -s, --sysv\n"
    + "         use System V sum algorithm, use 512 bytes blocks\n"
    + "      --help\n"
    + "         display this help and exit\n"
    + "      --version\n"
    + "         output version information and exit\n"
    + "\n"
    + "Report bugs to: bug-coreutils@gnu.org\n"
    + "GNU coreutils home page: <https://www.gnu.org/software/coreutils/>\n"
    + "General help using GNU software: <https://www.gnu.org/gethelp/>\n"
    + "Report any translation bugs to <https://translationproject.org/team/>\n"
    + "Full documentation <https://www.gnu.org/software/coreutils/sum>\n"
    + "or available locally via: info '(coreutils) sum invocation'\n"
  }

  function VersionText(): BenchWorld.Bytes
  {
    "sum (GNU coreutils) 9.10.13-2cf49\n"
    + "Copyright (C) 2026 Free Software Foundation, Inc.\n"
    + "License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.\n"
    + "This is free software: you are free to change and redistribute it.\n"
    + "There is NO WARRANTY, to the extent permitted by law.\n"
    + "\n"
    + "Written by Kayvan Aghaiepour and David MacKenzie.\n"
  }

  function DigitChar(d: nat): BenchWorld.RawByte
    requires d < 10
  {
    (('0' as int) + d) as char
  }

  // The shortest base-10 spelling of n.
  function DecimalText(n: nat): BenchWorld.Bytes
    decreases n
  {
    if n < 10 then [DigitChar(n)] else DecimalText(n / 10) + [DigitChar(n % 10)]
  }

  // printf minimum field width: text right-aligned in at least width bytes, filled with pad.
  function PadLeft(text: BenchWorld.Bytes, width: nat, pad: BenchWorld.RawByte): BenchWorld.Bytes
  {
    seq(if |text| >= width then 0 else width - |text|, _ => pad) + text
  }

  // The checksum and block-count fields of one output line.
  //   BSD:      printf ("%05d %5s", checksum, blocks)
  //   System V: printf ("%d %s", checksum, blocks)
  function ChecksumBlocksText(sysv: bool, checksum: nat, blocks: nat): BenchWorld.Bytes
  {
    if sysv then
      DecimalText(checksum) + " " + DecimalText(blocks)
    else
      PadLeft(DecimalText(checksum), 5, '0') + " " + PadLeft(DecimalText(blocks), 5, ' ')
  }

  // One stdout line for an input that was read successfully.
  // The name follows only when operands were given; it is printed as given, without quoting.
  function OutputLine(sysv: bool, checksum: nat, blocks: nat, printNames: bool, input: Schema.Input): BenchWorld.Bytes
  {
    ChecksumBlocksText(sysv, checksum, blocks)
    + (if printNames then " " + Utf8.Encode(InputName(input)) else [])
    + "\n"
  }

  // Sum of all byte values.
  function ByteTotal(data: BenchWorld.Bytes): nat
  {
    if |data| == 0 then 0 else data[0] as nat + ByteTotal(data[1..])
  }

  // System V: the byte total modulo 2^32, folded twice into 16 bits:
  //   r = (s & 0xffff) + (s >> 16);  checksum = (r & 0xffff) + (r >> 16)
  function SysvChecksum(data: BenchWorld.Bytes): nat
  {
    var s := ByteTotal(data) % 0x1_0000_0000;
    var r := s % 0x10000 + s / 0x10000;
    r % 0x10000 + r / 0x10000
  }

  // A 16-bit value rotated right by one bit.
  function RotateRight16(x: nat): nat
    requires x < 0x10000
    ensures RotateRight16(x) < 0x10000
  {
    x / 2 + (x % 2) * 0x8000
  }

  ghost predicate BsdChecksumWitness(data: BenchWorld.Bytes, checksum: nat, states: seq<nat>)
  {
    |states| == |data| + 1
    && states[0] == 0
    && states[|data|] == checksum
    && forall i: nat | i < |data| ::
      states[i] < 0x10000
      && states[i + 1] == (RotateRight16(states[i]) + data[i] as nat) % 0x10000
  }

  ghost predicate BsdChecksum(data: BenchWorld.Bytes, checksum: nat)
  {
    exists states: seq<nat> :: BsdChecksumWitness(data, checksum, states)
  }

  ghost predicate Checksum(sysv: bool, data: BenchWorld.Bytes, checksum: nat)
  {
    if sysv then checksum == SysvChecksum(data) else BsdChecksum(data, checksum)
  }

  // Size in blocks, rounded up: 512-byte blocks for System V, 1024 for BSD.
  function Blocks(sysv: bool, size: nat): nat
  {
    if sysv then (size + 511) / 512 else (size + 1023) / 1024
  }

  datatype InputObservation = InputObservation(
    result: BenchWorld.IOResult<BenchWorld.Bytes>,
    line: BenchWorld.Bytes,
    errorOutput: BenchWorld.Bytes,
    failed: bool
  )

  // A file is read from the initial filesystem; standard input from what the
  // earlier standard-input operands left unread.
  ghost predicate ReadResultRelation(
    input: Schema.Input,
    preFs: BenchWorld.FileSystem,
    stdinBefore: BenchWorld.Bytes,
    result: BenchWorld.IOResult<BenchWorld.Bytes>,
                                preStreams: (BenchWorld.TrustedStreamRequest) -> BenchWorld.TrustedStreamResult
  )
  {
    match input
    case File(path) => result == C.ObservedReadFileResultFields(preFs, preStreams, path)
    case Stdin => result == C.ObservedReadStdinResultFields(stdinBefore, preStreams)
  }

  ghost predicate InputStepRelation(
    sysv: bool,
    printNames: bool,
    input: Schema.Input,
    result: BenchWorld.IOResult<BenchWorld.Bytes>,
                                line: BenchWorld.Bytes,
                                errorOutput: BenchWorld.Bytes,
                                failed: bool
  )
  {
    match result
    case Ok(data) =>
      (exists checksum: nat ::
         Checksum(sysv, data, checksum)
         && line == OutputLine(sysv, checksum, Blocks(sysv, |data|), printNames, input))
      && errorOutput == []
      && !failed
    case Err(err) =>
      line == []
      && errorOutput == ReadErrorMessage(input, err)
      && failed
  }

  ghost predicate StdinTraceRelation(
    inputs: seq<Schema.Input>,
    before: BenchWorld.Bytes,
    after: BenchWorld.Bytes,
    observations: (BenchWorld.TrustedStreamRequest) -> BenchWorld.TrustedStreamResult,
    states: seq<BenchWorld.Bytes>
  )
  {
    |states| == |inputs| + 1
    && states[0] == before
    && states[|inputs|] == after
    && forall i: nat | i < |inputs| ::
      states[i + 1] == (if inputs[i].Stdin? then C.ObservedReadStdinRemainingFields(states[i], observations)
                        else states[i])
  }

  function Concat(fragments: seq<BenchWorld.Bytes>): BenchWorld.Bytes
  {
    if |fragments| == 0 then [] else fragments[0] + Concat(fragments[1..])
  }

  ghost function LineFragments(observations: seq<InputObservation>): seq<BenchWorld.Bytes>
  {
    seq(|observations|, i requires 0 <= i < |observations| => observations[i].line)
  }

  ghost function ErrorFragments(observations: seq<InputObservation>): seq<BenchWorld.Bytes>
  {
    seq(|observations|, i requires 0 <= i < |observations| => observations[i].errorOutput)
  }

  ghost predicate HasFailedObservation(observations: seq<InputObservation>)
  {
    exists i: nat :: i < |observations| && observations[i].failed
  }

  ghost predicate InputTraceWitness(
    cmd: Schema.SumCmd,
    preFs: BenchWorld.FileSystem,
    preStdin: BenchWorld.Bytes,
    postStdin: BenchWorld.Bytes,
    output: BenchWorld.Bytes,
    errorOutput: BenchWorld.Bytes,
    hadError: bool,
    preStreams: (BenchWorld.TrustedStreamRequest) -> BenchWorld.TrustedStreamResult,
    observations: seq<InputObservation>,
    stdinStates: seq<BenchWorld.Bytes>
  )
  {
    var sysv := cmd.mode == Schema.ModeRunSysv;
    StdinTraceRelation(cmd.inputs, preStdin, postStdin, preStreams, stdinStates)
    && |observations| == |cmd.inputs|
    && (forall i: nat | i < |observations| ::
          ReadResultRelation(cmd.inputs[i], preFs, stdinStates[i], observations[i].result, preStreams)
          && InputStepRelation(sysv, cmd.printNames, cmd.inputs[i], observations[i].result,
                               observations[i].line, observations[i].errorOutput, observations[i].failed))
    && output == Concat(LineFragments(observations))
    && errorOutput == Concat(ErrorFragments(observations))
    && hadError == HasFailedObservation(observations)
  }

  ghost predicate InputTraceRelation(
    cmd: Schema.SumCmd,
    preFs: BenchWorld.FileSystem,
    preStdin: BenchWorld.Bytes,
    postStdin: BenchWorld.Bytes,
    output: BenchWorld.Bytes,
    errorOutput: BenchWorld.Bytes,
    hadError: bool,
    preStreams: (BenchWorld.TrustedStreamRequest) -> BenchWorld.TrustedStreamResult
  )
  {
    exists observations: seq<InputObservation>, stdinStates: seq<BenchWorld.Bytes> ::
      InputTraceWitness(cmd, preFs, preStdin, postStdin, output, errorOutput, hadError, preStreams,
                        observations, stdinStates)
  }

  twostate predicate PreparedSpec(
    raw: Schema.SumCmdRaw, io: BenchIO.IO, exit: int,
    plannedStdout: BenchWorld.Bytes, plannedStderr: BenchWorld.Bytes)
    reads io.stdinRegion
  {
    var cmd := Command(raw);
    if cmd.mode == Schema.ModeHelp then
      io.stdin() == old(io.stdin())
      && plannedStdout == old(io.stdout()) + HelpText()
      && plannedStderr == old(io.stderr())
      && exit == 0
    else if cmd.mode == Schema.ModeVersion then
      io.stdin() == old(io.stdin())
      && plannedStdout == old(io.stdout()) + VersionText()
      && plannedStderr == old(io.stderr())
      && exit == 0
    else
      exists output: BenchWorld.Bytes, errorOutput: BenchWorld.Bytes, hadError: bool ::
        InputTraceRelation(cmd, old(io.fs()), old(io.stdin()), io.stdin(),
                           output, errorOutput, hadError, old(io.trustedStreams()))
        && plannedStdout == old(io.stdout()) + output
        && plannedStderr == old(io.stderr()) + errorOutput
        && exit == (if hadError then 1 else 0)
  }

  function Emits(raw: Schema.SumCmdRaw): bool
  {
    true
  }

  const StreamWriteErrorMessage: BenchWorld.Bytes := "sum: write error\n"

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
    stdoutResult.StreamWriteResult?
    && var errors := diagnostics + (if stdoutResult.err == 0 then [] else StreamWriteErrorMessage);
    var stderrResult := if errors == [] then BenchWorld.StreamWriteResult(0, beforeStderr, 0)
                        else observations(BenchWorld.StreamWriteStderr(beforeStderr, errors));
    stderrResult.StreamWriteResult?
    && (if out == [] then afterStdout == beforeStdout
        else C.WriteStdoutSpec(beforeStdout, observations, afterStdout, out,
                               stdoutResult.committed, stdoutResult.err))
    && (if errors == [] then afterStderr == beforeStderr
        else C.WriteStderrSpec(beforeStderr, observations, afterStderr, errors,
                               stderrResult.committed, stderrResult.err))
    && exit == (if stdoutResult.err != 0 || stderrResult.err != 0 then 1 else normalExit)
  }

  twostate predicate Emission(
    raw: Schema.SumCmdRaw, io: BenchIO.IO,
    out: BenchWorld.Bytes, diagnostics: BenchWorld.Bytes,
    normalExit: int, exit: int)
    reads io.stdoutRegion, io.stderrRegion
  {
    if Emits(raw) then
      EmitFields(old(io.trustedStreams()), old(io.stdout()), old(io.stderr()),
                 io.stdout(), io.stderr(), out, diagnostics, normalExit, exit)
    else
      io.stdout() == old(io.stdout()) && io.stderr() == old(io.stderr()) && exit == normalExit
  }

  twostate predicate Spec(raw: Schema.SumCmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdinRegion, io.stdoutRegion, io.stderrRegion
  {
    exists out: BenchWorld.Bytes, diagnostics: BenchWorld.Bytes, normalExit: int ::
      PreparedSpec(raw, io, normalExit, old(io.stdout()) + out, old(io.stderr()) + diagnostics)
      && Emission(raw, io, out, diagnostics, normalExit, exit)
  }
}
