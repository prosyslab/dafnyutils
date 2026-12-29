include "TruncateSchema.dfy"
include "../../../core/CliText.dfy"
include "../../../core/Decimal.dfy"
include "../../../core/Emission.dfy"

module TruncateSpec {
  import BenchIO
  import C = IOContract
  import CliText
  import Decimal
  import Errnos
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened CliTypes
  import opened Emission
  import opened TruncateSchema

  function HelpText(): Bytes
  {
    @"Usage: truncate OPTION... FILE...
Shrink or extend the size of each FILE to the specified size

A FILE argument that does not exist is created.

If a FILE is larger than the specified size, the extra data is lost.
If a FILE is shorter, it is extended and the sparse extended part (hole)
reads as zero bytes.

Mandatory arguments to long options are mandatory for short options too.
  -c, --no-create        do not create any files
  -o, --io-blocks        treat SIZE as number of IO blocks instead of bytes
  -r, --reference=RFILE  base size on RFILE
  -s, --size=SIZE        set or adjust the file size by SIZE bytes
      --help
         display this help and exit
      --version
         output version information and exit

The SIZE argument is an integer and optional unit (example: 10K is 10*1024).
Units are K,M,G,T,P,E,Z,Y,R,Q (powers of 1024) or KB,MB,... (powers of 1000).
Binary prefixes can be used, too: KiB=K, MiB=M, and so on.

SIZE may also be prefixed by one of the following modifying characters:
'+' extend by, '-' reduce by, '<' at most, '>' at least,
'/' round down to multiple of, '%' round up to multiple of.

Report bugs to: bug-coreutils@gnu.org
GNU coreutils home page: <https://www.gnu.org/software/coreutils/>
General help using GNU software: <https://www.gnu.org/gethelp/>
Report any translation bugs to <https://translationproject.org/team/>
Full documentation <https://www.gnu.org/software/coreutils/truncate>
or available locally via: info '(coreutils) truncate invocation'
"
  }

  function VersionText(): Bytes
  {
    @"truncate (GNU coreutils) 9.10.13-2cf49
Copyright (C) 2026 Free Software Foundation, Inc.
License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.
This is free software: you are free to change and redistribute it.
There is NO WARRANTY, to the extent permitted by law.

Written by Padraig Brady.
"
  }

  const OnWriteError := OutputFailure("truncate: write error", 1, AtExit)

  // The range of off_t. Every size stays within it.
  const MinSize: int := -9223372036854775808
  const MaxSize: int := 9223372036854775807

  // What a size does with the current size of a file. "+" and "-" make it Relative; the other modifiers are the
  // characters "<", ">", "/" and "%" before the number.
  datatype Modifier = Absolute | Relative | AtMost | AtLeast | RoundDown | RoundUp

  // The number of a size, with its unit applied.
  datatype SizeValue = Number(count: int) | NotANumber | OutOfRange

  // One -s argument. `number` is what stands behind the white space and the prefix modifier.
  datatype Size = Size(modifier: Modifier, signed: bool, number: string, value: SizeValue)

  predicate IsSpace(c: char)
  {
    c == ' ' || '\t' <= c <= '\r'
  }

  function SkipSpaces(text: string): string
  {
    if text != "" && IsSpace(text[0]) then SkipSpaces(text[1..]) else text
  }

  function PrefixModifier(c: char): Modifier
  {
    match c
    case '<' => AtMost
    case '>' => AtLeast
    case '/' => RoundDown
    case '%' => RoundUp
    case _ => Absolute
  }

  predicate IsDigit(c: char)
  {
    '0' <= c <= '9'
  }

  // The longest run of digits at the start of `text`.
  function LeadingDigits(text: string): (digits: string)
    ensures digits <= text && forall i | 0 <= i < |digits| :: IsDigit(digits[i])
  {
    if text != "" && IsDigit(text[0]) then [text[0]] + LeadingDigits(text[1..]) else ""
  }

  function DigitsValue(digits: string): int
    requires forall i | 0 <= i < |digits| :: IsDigit(digits[i])
  {
    if digits == "" then 0
    else DigitsValue(digits[..|digits| - 1]) * 10 + (digits[|digits| - 1] as int - '0' as int)
  }

  function Power(base: nat, exponent: nat): nat
  {
    if exponent == 0 then 1 else base * Power(base, exponent - 1)
  }

  // The power of the unit letter, 0 for a character that is no unit.
  function UnitExponent(c: char): nat
  {
    match c
    case 'k' | 'K' => 1
    case 'm' | 'M' => 2
    case 'g' | 'G' => 3
    case 't' | 'T' => 4
    case 'P' => 5
    case 'E' => 6
    case 'Z' => 7
    case 'Y' => 8
    case 'R' => 9
    case 'Q' => 10
    case _ => 0
  }

  // "K" and "KiB" count in 1024, "KB" and "KD" in 1000, and so for the other letters. 0 marks a bad unit.
  function Multiplier(unit: string): nat
  {
    if unit == "" then 1
    else if UnitExponent(unit[0]) == 0 then 0
    else if unit[1..] == "" || unit[1..] == "iB" then Power(1024, UnitExponent(unit[0]))
    else if unit[1..] == "B" || unit[1..] == "D" then Power(1000, UnitExponent(unit[0]))
    else 0
  }

  // White space, an optional prefix modifier, white space, an optional sign, digits and a unit. A unit without
  // digits stands for one of it, unless there is a sign.
  function ReadSize(text: string): Size
  {
    var start := SkipSpaces(text);
    var prefix := if start == "" then Absolute else PrefixModifier(start[0]);
    var number := if prefix.Absolute? then start else SkipSpaces(start[1..]);
    var signed := number != "" && (number[0] == '+' || number[0] == '-');
    var unsigned := if signed then number[1..] else number;
    var digits := LeadingDigits(unsigned);
    var multiplier := Multiplier(unsigned[|digits|..]);
    var magnitude := (if digits == "" then 1 else DigitsValue(digits)) * multiplier;
    var count := if signed && number[0] == '-' then -magnitude else magnitude;
    Size(
      if !prefix.Absolute? then prefix else if signed then Relative else Absolute,
      signed,
      number,
      if multiplier == 0 || (digits == "" && (signed || unsigned == "")) then NotANumber
      else if MinSize <= count <= MaxSize then Number(count)
      else OutOfRange)
  }

  function Sizes(texts: seq<string>): seq<Size>
  {
    seq(|texts|, i requires 0 <= i < |texts| => ReadSize(texts[i]))
  }

  // A later size without a modifier keeps the modifier of an earlier one.
  function ModifierAfter(sizes: seq<Size>): Modifier
  {
    if sizes == [] then Absolute
    else if !sizes[|sizes| - 1].modifier.Absolute? then sizes[|sizes| - 1].modifier
    else ModifierAfter(sizes[..|sizes| - 1])
  }

  // GNU judges each size when it reads it.
  datatype Verdict = Accepted | ModifierTwice | Invalid | TooLarge | ZeroDivisor

  function VerdictAt(sizes: seq<Size>, i: nat): Verdict
    requires i < |sizes|
  {
    var size := sizes[i];
    if size.signed && (!size.modifier.Relative? || !ModifierAfter(sizes[..i]).Absolute?) then ModifierTwice
    else
      match size.value
      case NotANumber => Invalid
      case OutOfRange => TooLarge
      case Number(count) =>
        var modifier := ModifierAfter(sizes[..i + 1]);
        if (modifier.RoundDown? || modifier.RoundUp?) && count == 0 then ZeroDivisor else Accepted
  }

  predicate Refuses(sizes: seq<Size>)
  {
    exists i: nat | i < |sizes| :: VerdictAt(sizes, i) != Accepted
  }

  predicate FirstRefused(sizes: seq<Size>, i: nat)
  {
    i < |sizes| && VerdictAt(sizes, i) != Accepted && forall j: nat | j < i :: VerdictAt(sizes, j) == Accepted
  }

  function UsageText(line: Bytes): Bytes
  {
    "truncate: " + line + "\n" + CliText.TryHelpText("truncate")
  }

  function RefusalText(verdict: Verdict, quoted: Bytes): Bytes
    requires verdict != Accepted
  {
    match verdict
    case ModifierTwice => UsageText("multiple relative modifiers specified")
    case Invalid => "truncate: Invalid number: " + quoted + "\n"
    case TooLarge => "truncate: Invalid number: " + quoted + ": Value too large for defined data type\n"
    case ZeroDivisor => "truncate: division by zero\n"
  }

  // What GNU checks behind the options, in its order. Empty if the command line is complete.
  function Incomplete(raw: TruncateCmdRaw, modifier: Modifier): Bytes
  {
    if raw.reference.None? && raw.sizes == [] then UsageText("you must specify either '--size' or '--reference'")
    else if raw.reference.Some? && raw.sizes != [] && modifier.Absolute? then
      UsageText("you must specify a relative '--size' with '--reference'")
    else if raw.blocks && raw.sizes == [] then UsageText("'--io-blocks' was specified but '--size' was not")
    else if raw.files == [] then UsageText("missing file operand")
    else []
  }

  function CannotText(action: Bytes, quoted: Bytes, reason: string): Bytes
  {
    "truncate: cannot " + action + " " + quoted + ": " + Utf8.Encode(reason) + "\n"
  }

  function CannotOpenText(quoted: Bytes, reason: string): Bytes
  {
    "truncate: cannot open " + quoted + " for writing: " + Utf8.Encode(reason) + "\n"
  }

  function BlockOverflowText(count: int, block: nat, quoted: Bytes): Bytes
  {
    "truncate: overflow in " + Utf8.Encode(Decimal.IntText(count)) + " * " + Utf8.Encode(Decimal.NatText(block)) +
    " byte blocks for file " + quoted + "\n"
  }

  function ExtendOverflowText(quoted: Bytes): Bytes
  {
    "truncate: overflow extending size of file " + quoted + "\n"
  }

  function CannotTruncateText(quoted: Bytes, length: nat, reason: string): Bytes
  {
    "truncate: failed to truncate " + quoted + " at " + Utf8.Encode(Decimal.NatText(length)) + " bytes: " +
    Utf8.Encode(reason) + "\n"
  }

  function UnsupportedReferenceText(quoted: Bytes): Bytes
  {
    CliText.NotSupportedText("truncate", "reference file " + quoted)
  }

  // The unit of --io-blocks: st_blksize, or 512 if it is not a plausible block size.
  function BlockSize(status: FileStatus): nat
  {
    var block := status.storage.preferredIoBlockBytes;
    if 0 < block <= 2305843009213693952 then block else 512
  }

  // The size for a file of `current` bytes. A negative result is raised to 0 later.
  function WantedSize(modifier: Modifier, current: int, count: int): int
  {
    match modifier
    case Absolute => count
    case Relative => current + count
    case AtMost => if current < count then current else count
    case AtLeast => if current > count then current else count
    case RoundDown => if count > 0 then current - current % count else current
    case RoundUp => if count > 0 then current + (count - current % count) % count else current
  }

  // The size that a modifier starts from: that of the file itself, or that of RFILE.
  datatype Base = OwnSize | ReferenceSize(size: nat)

  // What the run does with every FILE.
  datatype Job = Job(noCreate: bool, blocks: bool, modifier: Modifier, count: int, base: Base)

  // What the system answers during the run.
  datatype Calls = Calls(
    files: TrustedFilesystemRequest -> TrustedFilesystemResult,
    statusTimes: StatusTimeObservations,
    failures: NativeFailureRequest -> int,
    now: int
  )

  // A file is opened for writing and created if it is not there. With --no-create a missing file is left out
  // without a diagnostic: `err` is then 0.
  ghost predicate Opened(
    calls: Calls, before: FileSystem, after: FileSystem, path: string, noCreate: bool, ok: bool, err: int)
  {
    if !noCreate then C.CreateFileSpec(before, calls.now, calls.files, after, path, ok, err)
    else
      exists found: bool, lookup: int ::
        C.PathExistsSpec(before, calls.files, path, true, found, lookup) &&
        if found then C.CreateFileSpec(before, calls.now, calls.files, after, path, ok, err)
        else after == before && !ok && err == (if lookup == Errnos.ENOENT then 0 else lookup)
  }

  // The open file is truncated or extended to `length` bytes.
  ghost predicate Truncated(
    calls: Calls, fs: FileSystem, after: FileSystem, path: string, length: nat, diagnostic: Bytes)
  {
    exists ok: bool, err: int ::
      C.TruncateFileSpec(fs, calls.now, calls.files, after, path, length, ok, err) &&
      diagnostic ==
      if ok then []
      else CannotTruncateText(C.QuoteafPathResult(path), length, C.CLocaleErrnoTextResult(err))
  }

  // What happens to an open file once its status is known, or was not needed.
  ghost predicate Resized(
    job: Job, path: string, calls: Calls, fs: FileSystem, after: FileSystem,
    found: bool, status: FileStatus, statusErr: int, diagnostic: Bytes)
  {
    var quoted := C.QuoteafPathResult(path);
    if !found then
      after == fs && diagnostic == CannotText("fstat", quoted, C.CLocaleErrnoTextResult(statusErr))
    else
      var block := if job.blocks then BlockSize(status) else 1;
      var count := job.count * block;
      var current := if job.base.OwnSize? then status.storage.size else job.base.size;
      var wanted := WantedSize(job.modifier, current, count);
      if count < MinSize || MaxSize < count then
        after == fs && diagnostic == BlockOverflowText(job.count, block, quoted)
      else if MaxSize < wanted then after == fs && diagnostic == ExtendOverflowText(quoted)
      else Truncated(calls, fs, after, path, if wanted < 0 then 0 else wanted, diagnostic)
  }

  // The status of the open file is read only for a size in blocks or relative to its own size.
  ghost predicate SizeSet(
    job: Job, path: string, calls: Calls,
    fs: FileSystem, cursor: nat, after: FileSystem, next: nat, diagnostic: Bytes)
  {
    exists found: bool, status: FileStatus, statusErr: int ::
      (if job.blocks || (!job.modifier.Absolute? && job.base.OwnSize?) then
         C.GetFileStatusSpec(
           calls.statusTimes, calls.failures, cursor, next, fs, path, true, found, status, statusErr)
       else next == cursor && found && status == DEFAULT_FILE_STATUS) &&
      Resized(job, path, calls, fs, after, found, status, statusErr, diagnostic)
  }

  // One FILE: it is opened and its size is set. `diagnostic` is empty if nothing failed.
  ghost predicate FileDone(
    job: Job, path: string, calls: Calls,
    before: FileSystem, cursor: nat, after: FileSystem, next: nat, diagnostic: Bytes)
  {
    exists afterOpen: FileSystem, ok: bool, err: int ::
      Opened(calls, before, afterOpen, path, job.noCreate, ok, err) &&
      if !ok then
        after == afterOpen && next == cursor &&
        diagnostic ==
        if err == 0 then []
        else CannotOpenText(C.QuoteafPathResult(path), C.CLocaleErrnoTextResult(err))
      else SizeSet(job, path, calls, afterOpen, cursor, after, next, diagnostic)
  }

  // The files are handled in the order of the command line. A failure does not stop the run.
  ghost predicate FilesDone(
    job: Job, files: seq<string>, calls: Calls,
    before: FileSystem, cursor: nat, after: FileSystem, next: nat, diagnostics: seq<Bytes>)
  {
    |diagnostics| == |files| &&
    exists states: seq<FileSystem>, cursors: seq<nat> ::
      |states| == |files| + 1 && |cursors| == |files| + 1 &&
      states[0] == before && cursors[0] == cursor && states[|files|] == after && cursors[|files|] == next &&
      forall i: nat | i < |files| ::
        FileDone(job, files[i], calls, states[i], cursors[i], states[i + 1], cursors[i + 1], diagnostics[i])
  }

  ghost function FilesReport(diagnostics: seq<Bytes>): Report
  {
    Report(seq(|diagnostics|, i requires 0 <= i < |diagnostics| => Diag(diagnostics[i])),
           if forall i | 0 <= i < |diagnostics| :: diagnostics[i] == [] then 0 else 1)
  }

  // The memory devices of Linux: null (1:3), zero (1:5), full (1:7), random (1:8) and urandom (1:9). GNU opens
  // one and seeks to its end, which gives 0 under whatever name it is opened.
  predicate IsMemoryDevice(status: FileStatus)
  {
    status.kind.CharacterDeviceKind? && status.deviceNumber in {259, 261, 263, 264, 265}
  }

  // Every FILE gets the size of RFILE, or with --size a size relative to it.
  ghost predicate SizedByReference(
    raw: TruncateCmdRaw, modifier: Modifier, count: int, size: nat, calls: Calls,
    before: FileSystem, cursor: nat, after: FileSystem, next: nat, report: Report)
  {
    var job :=
      if raw.sizes == [] then Job(raw.noCreate, raw.blocks, Absolute, size, OwnSize)
      else Job(raw.noCreate, raw.blocks, modifier, count, ReferenceSize(size));
    exists diagnostics: seq<Bytes> ::
      FilesDone(job, raw.files, calls, before, cursor, after, next, diagnostics) &&
      report == FilesReport(diagnostics)
  }

  // RFILE is read before the first FILE. A regular file has the size of its status. A memory device is opened.
  ghost predicate ReferenceDone(
    raw: TruncateCmdRaw, modifier: Modifier, count: int, calls: Calls,
    input: InputState, streams: (TrustedStreamRequest) -> TrustedStreamResult,
    before: FileSystem, cursor: nat, after: FileSystem, next: nat, report: Report)
    requires raw.reference.Some?
  {
    var path := raw.reference.value;
    var quoted := C.QuoteafPathResult(path);
    exists found: bool, status: FileStatus, err: int, read: nat ::
      C.GetFileStatusSpec(
        calls.statusTimes, calls.failures, cursor, read, before, path, true, found, status, err) &&
      if !found then
        after == before && next == read &&
        report == Rejected(CannotText("stat", quoted, C.CLocaleErrnoTextResult(err)), 1)
      else if status.kind.RegularKind? then
        SizedByReference(raw, modifier, count, status.storage.size, calls, before, read, after, next, report)
      else if IsMemoryDevice(status) then
        var probe := C.ObservedOpenReadFileResultFields(before, input, streams, path);
        if C.ReadResultStage(probe).OpenFailed? then
          after == before && next == read &&
          report ==
          Rejected(CannotText("get the size of", quoted, C.CLocaleErrnoTextResult(C.ResultErrno(probe))), 1)
        else SizedByReference(raw, modifier, count, 0, calls, before, read, after, next, report)
      else
        after == before && next == read &&
        report == Rejected(UnsupportedReferenceText(quoted), 1)
  }

  // A refused size decides first, then --help or --version, then the checks of the whole command line.
  twostate predicate PreparedSpec(raw: TruncateCmdRaw, io: BenchIO.IO, report: Report)
    reads io.fsRegion, io.statusObservationsRegion, io.stdinRegion
  {
    var sizes := Sizes(raw.sizes);
    var modifier := ModifierAfter(sizes);
    // Every accepted size is a number; the last one counts.
    var count := if sizes != [] && sizes[|sizes| - 1].value.Number? then sizes[|sizes| - 1].value.count else 0;
    var calls := Calls(old(io.trustedFilesystem()), io.statusObservations(), old(io.trustedNativeFailures()),
                       old(io.now()));
    var untouched := io.fs() == old(io.fs()) && io.statusCursor() == old(io.statusCursor());
    // Opening RFILE leaves standard input alone.
    io.stdin().bytes == old(io.stdin()).bytes &&
    if Refuses(sizes) then
      untouched &&
      exists i: nat ::
        FirstRefused(sizes, i) &&
        report == Rejected(
          RefusalText(VerdictAt(sizes, i), C.QuoteArgumentResult(Utf8.Encode(sizes[i].number))), 1)
    else if !raw.mode.ModeRun? then
      untouched && report == Printed(if raw.mode.ModeHelp? then HelpText() else VersionText(), 0)
    else if Incomplete(raw, modifier) != [] then untouched && report == Rejected(Incomplete(raw, modifier), 1)
    else if raw.reference.Some? then
      ReferenceDone(raw, modifier, count, calls, old(io.stdin()), old(io.trustedStreams()), old(io.fs()),
                    old(io.statusCursor()), io.fs(), io.statusCursor(), report)
    else
      var job := Job(raw.noCreate, raw.blocks, modifier, count, OwnSize);
      exists diagnostics: seq<Bytes> ::
        FilesDone(job, raw.files, calls, old(io.fs()), old(io.statusCursor()), io.fs(), io.statusCursor(),
                  diagnostics) &&
        report == FilesReport(diagnostics)
  }

  twostate predicate Spec(raw: TruncateCmdRaw, io: BenchIO.IO, exit: int)
    reads io.fsRegion, io.statusObservationsRegion, io.stdinRegion, io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  }
}
