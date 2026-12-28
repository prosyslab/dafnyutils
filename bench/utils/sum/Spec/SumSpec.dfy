include "SumSchema.dfy"
include "../../../core/Decimal.dfy"
include "../../../core/Emission.dfy"
include "../../../core/InputFiles.dfy"
include "../../../core/StringEscaping.dfy"

module SumSpec {
  import BenchIO
  import C = IOContract
  import Decimal
  import Errnos
  import StringEscaping
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened Emission
  import opened InputFiles
  import opened SumSchema

  function HelpText(): Bytes
  {
    @"Usage: sum [OPTION]... [FILE]...
Print or check BSD (16-bit) checksums.
Legacy interface to the cksum utility.

With no FILE, or when FILE is -, read standard input.
  -r
         use BSD sum algorithm (the default), use 1K blocks
  -s, --sysv
         use System V sum algorithm, use 512 bytes blocks
      --help
         display this help and exit
      --version
         output version information and exit

Report bugs to: bug-coreutils@gnu.org
GNU coreutils home page: <https://www.gnu.org/software/coreutils/>
General help using GNU software: <https://www.gnu.org/gethelp/>
Report any translation bugs to <https://translationproject.org/team/>
Full documentation <https://www.gnu.org/software/coreutils/sum>
or available locally via: info '(coreutils) sum invocation'
"
  }

  function VersionText(): Bytes
  {
    @"sum (GNU coreutils) 9.10.13-2cf49
Copyright (C) 2026 Free Software Foundation, Inc.
License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.
This is free software: you are free to change and redistribute it.
There is NO WARRANTY, to the extent permitted by law.

Written by Kayvan Aghaiepour and David MacKenzie.
"
  }

  // GNU sum writes line by line.
  const OnWriteError := OutputFailure("sum: write error", 1, ByLine)

  // The name as it was given. Standard input is "-".
  function NameOf(input: Input): Bytes
  {
    Utf8.Encode(if input.Stdin? then "-" else input.path)
  }

  function InputErrorText(input: Input, reason: string): Bytes
  {
    "sum: " + StringEscaping.SpecQuoteFBytes(NameOf(input)) + ": " + Utf8.Encode(reason) + "\n"
  }

  function CloseInputText(reason: string): Bytes
  {
    "sum: standard input: " + Utf8.Encode(reason) + "\n"
  }

  ghost function ByteTotal(data: Bytes): nat
  {
    if data == [] then 0 else ByteTotal(data[..|data| - 1]) + data[|data| - 1] as nat
  }

  // System V: the byte total modulo 2^32, folded twice into 16 bits.
  ghost function SysvChecksum(data: Bytes): nat
  {
    var total := ByteTotal(data) % 0x1_0000_0000;
    var folded := total % 0x10000 + total / 0x10000;
    folded % 0x10000 + folded / 0x10000
  }

  // BSD: a 16-bit sum that is rotated right by one bit before each byte is added.
  ghost predicate BsdChecksum(data: Bytes, checksum: nat)
  {
    exists sums: seq<nat> ::
      |sums| == |data| + 1 && sums[0] == 0 && sums[|data|] == checksum &&
      forall i: nat | i < |data| :: sums[i + 1] == (sums[i] / 2 + sums[i] % 2 * 0x8000 + data[i] as nat) % 0x10000
  }

  ghost predicate Checksum(algorithm: Algorithm, data: Bytes, checksum: nat)
  {
    if algorithm.Sysv? then checksum == SysvChecksum(data) else BsdChecksum(data, checksum)
  }

  // The number of blocks of `unit` bytes that hold `size` bytes.
  function Blocks(size: nat, unit: nat): nat
    requires unit > 0
  {
    (size + unit - 1) / unit
  }

  function Number(value: nat): Bytes
  {
    Utf8.Encode(Decimal.NatText(value))
  }

  // printf's minimum field width.
  function Padded(text: Bytes, width: nat, pad: RawByte): Bytes
  {
    seq(if |text| < width then width - |text| else 0, _ => pad) + text
  }

  // The line for an input of `size` bytes: the checksum, the block count and, if there were operands, the name.
  function Line(cmd: SumCmdRaw, input: Input, checksum: nat, size: nat): Bytes
  {
    (if cmd.algorithm.Sysv? then Number(checksum) + " " + Number(Blocks(size, 512))
     else Padded(Number(checksum), 5, '0') + " " + Padded(Number(Blocks(size, 1024)), 5, ' ')) +
    (if cmd.operands == [] then [] else " " + NameOf(input)) + "\n"
  }

  // The one write for an input that gave `result`: its line, or its diagnostic.
  ghost predicate InputWrite(cmd: SumCmdRaw, input: Input, result: IOResult<Bytes>, write: Part)
  {
    match result
    case Ok(data) =>
      exists checksum: nat ::
        Checksum(cmd.algorithm, data, checksum) && write == Out(Line(cmd, input, checksum, |data|))
    case Err(error) => write == Diag(InputErrorText(input, ErrorReason(error)))
  }

  // GNU closes standard input at the end if it was an operand. That fails if the descriptor was never open.
  ghost function ClosingWrites(inputs: seq<Input>, stdinFile: IOResult<StandardFile>): seq<Part>
  {
    if Stdin in inputs && stdinFile.Err? && C.IOErrorErrno(stdinFile.e) == Errnos.EBADF
    then [Diag(CloseInputText(C.CLocaleErrnoTextResult(Errnos.EBADF)))]
    else []
  }

  // One write for each input, in order, then the closing writes.
  ghost predicate RunReport(
    cmd: SumCmdRaw, inputs: seq<Input>, results: seq<IOResult<Bytes>>, closing: seq<Part>, report: Report
  )
    requires |results| == |inputs|
  {
    (exists writes: seq<Part> ::
       |writes| == |inputs| && report.parts == writes + closing &&
       forall i: nat | i < |inputs| :: InputWrite(cmd, inputs[i], results[i], writes[i])) &&
    report.exit == if closing != [] || exists i: nat | i < |results| :: results[i].Err? then 1 else 0
  }

  twostate predicate PreparedSpec(raw: SumCmdRaw, io: BenchIO.IO, report: Report)
    reads io.stdinRegion
  {
    if raw.mode.ModeRun? then
      var inputs := InputsOf(raw.operands);
      var stdinFile := C.ObservedStandardFileResultFields(
                         old(io.stdin()), old(io.stdout()), old(io.stderr()), old(io.trustedStreams()), StandardInput);
      exists results: seq<IOResult<Bytes>>, after: InputState ::
        InputsRead(inputs, old(io.fs()), old(io.trustedStreams()), old(io.stdin()), after, results) &&
        io.stdin().bytes == after.bytes &&
        RunReport(raw, inputs, results, ClosingWrites(inputs, stdinFile), report)
    else
      io.stdin().bytes == old(io.stdin()).bytes &&
      report == Printed(if raw.mode.ModeHelp? then HelpText() else VersionText(), 0)
  }

  twostate predicate Spec(raw: SumCmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdinRegion, io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  }
}
