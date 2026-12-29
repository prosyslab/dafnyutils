include "PathchkSchema.dfy"
include "../../../core/CliText.dfy"
include "../../../core/Decimal.dfy"
include "../../../core/Emission.dfy"
include "../../../core/StringEscaping.dfy"

module PathchkSpec {
  import BenchIO
  import C = IOContract
  import Errno = Errnos
  import CliText
  import Decimal
  import Quote = StringEscaping
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened Emission
  import opened PathchkSchema

  // The smallest limits that POSIX allows a system to have, _POSIX_PATH_MAX and _POSIX_NAME_MAX. -p holds a
  // name to them. Without -p, GNU asks pathconf for the real limits only when a missing name reaches one.
  const PathMinimum: nat := 256
  const NameMinimum: nat := 14

  function HelpText(): Bytes
  {
    "Usage: pathchk [OPTION]... NAME...\n"
    + "Diagnose invalid or non-portable file names.\n"
    + "\n"
    + "  -p     check for most POSIX systems\n"
    + "  -P     check for empty names and leading \"-\"\n"
    + "      --portability\n"
    + "         check for all POSIX systems (equivalent to -p -P)\n"
    + "      --help\n"
    + "         display this help and exit\n"
    + "      --version\n"
    + "         output version information and exit\n"
    + "\n"
    + "Report bugs to: bug-coreutils@gnu.org\n"
    + "GNU coreutils home page: <https://www.gnu.org/software/coreutils/>\n"
    + "General help using GNU software: <https://www.gnu.org/gethelp/>\n"
    + "Report any translation bugs to <https://translationproject.org/team/>\n"
    + "Full documentation <https://www.gnu.org/software/coreutils/pathchk>\n"
    + "or available locally via: info '(coreutils) pathchk invocation'\n"
  }

  function VersionText(): Bytes
  {
    "pathchk (GNU coreutils) 9.10.13-2cf49\n"
    + "Copyright (C) 2026 Free Software Foundation, Inc.\n"
    + "License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.\n"
    + "This is free software: you are free to change and redistribute it.\n"
    + "There is NO WARRANTY, to the extent permitted by law.\n"
    + "\n"
    + "Written by Paul Eggert, David MacKenzie, and Jim Meyering.\n"
  }

  const OnWriteError := OutputFailure("pathchk: write error", 1, AtExit)

  function MissingOperandText(): Bytes
  {
    "pathchk: missing operand\n" + CliText.TryHelpText("pathchk")
  }

  // Most diagnostics write the name as quoteaf does.
  function Quoted(path: string): Bytes
  {
    Quote.SpecQuoteAfBytes(Utf8.Encode(path))
  }

  function LeadingHyphenText(quoted: Bytes): Bytes
  {
    "pathchk: leading '-' in a component of file name " + quoted + "\n"
  }

  function EmptyNameText(): Bytes
  {
    "pathchk: empty file name\n"
  }

  function NonPortableText(byte: RawByte, quoted: Bytes): Bytes
  {
    "pathchk: non-portable character " + Quote.SpecLocaleQuoteBytes([byte]) + " in file name " + quoted + "\n"
  }

  // `subject` names what is too long: a file name or one of its components.
  function LengthText(limit: nat, length: nat, subject: Bytes): Bytes
  {
    "pathchk: limit " + Utf8.Encode(Decimal.NatText(limit)) + " exceeded by length " +
    Utf8.Encode(Decimal.NatText(length)) + " of " + subject + "\n"
  }

  function PathSubject(quoted: Bytes): Bytes
  {
    "file name " + quoted
  }

  function ComponentSubject(component: Bytes): Bytes
  {
    "file name component " + Quote.SpecLocaleQuoteBytes(component)
  }

  // The line for a failed lstat; `name` is written as quotef does.
  function FileErrorText(name: Bytes, reason: string): Bytes
  {
    "pathchk: " + name + ": " + Utf8.Encode(reason) + "\n"
  }

  // The line for a name whose check needs pathconf, which the benchmark leaves out.
  function UnsupportedNameText(quoted: Bytes): Bytes
  {
    CliText.NotSupportedText("pathchk", "checking the file system limits for " + quoted)
  }

  predicate PortableByte(byte: RawByte)
  {
    byte in "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789._-/"
  }

  ghost predicate LeadingHyphen(data: Bytes)
  {
    exists i | 0 <= i < |data| :: data[i] == '-' && (i == 0 || data[i - 1] == '/')
  }

  // data[start..end] is a component: a longest part without a slash.
  predicate Component(data: Bytes, start: int, end: int)
  {
    0 <= start < end <= |data| && '/' !in data[start..end] &&
    (start == 0 || data[start - 1] == '/') && (end == |data| || data[end] == '/')
  }

  ghost predicate LongComponent(data: Bytes, start: int, end: int)
  {
    Component(data, start, end) && end - start > NameMinimum
  }

  ghost predicate HasLongComponent(data: Bytes)
  {
    exists start: int, end: int :: LongComponent(data, start, end)
  }

  // What -p prints for a nonempty name: the first byte that is not portable, else the length of the name, else
  // the first component that is too long. A name that passes prints nothing.
  ghost predicate PortableLine(path: string, line: Bytes)
  {
    var data := Utf8.Encode(path);
    if exists i | 0 <= i < |data| :: !PortableByte(data[i]) then
      exists i | 0 <= i < |data| ::
        !PortableByte(data[i]) && (forall j | 0 <= j < i :: PortableByte(data[j])) &&
        line == NonPortableText(data[i], Quoted(path))
    else if |data| >= PathMinimum then line == LengthText(PathMinimum - 1, |data|, PathSubject(Quoted(path)))
    else if HasLongComponent(data) then
      exists start: int, end: int ::
        LongComponent(data, start, end) && (forall a: int, b: int :: LongComponent(data, a, b) ==> start <= a) &&
        line == LengthText(NameMinimum, end - start, ComponentSubject(data[start..end]))
    else line == []
  }

  // What the run prints without -p, given the errno of lstat (0 for success). Only a missing name can reach
  // pathconf, and only if it is as long as PathMinimum or has a component longer than NameMinimum.
  ghost predicate HostLine(path: string, err: int, line: Bytes)
  {
    var data := Utf8.Encode(path);
    if err == 0 then line == []
    else if err != Errno.ENOENT || data == [] then
      line == FileErrorText(Quote.SpecQuoteFBytes(data), C.CLocaleErrnoTextResult(err))
    else if |data| >= PathMinimum || HasLongComponent(data) then line == UnsupportedNameText(Quoted(path))
    else line == []
  }

  // The lstat call numbered `call` gave `status` for `path`, with `err` (0 for success).
  ghost predicate LstatCall(
    fs: FileSystem, times: StatusTimeObservations, failures: NativeFailureRequest -> int,
    call: nat, path: Path, status: FileStatus, err: int)
  {
    C.ObservedNativeFileStatusContractFields(times, failures, call, fs, path, false, err == 0, status, err) &&
    C.FileStatusStructureContractFields(fs, path, false, err == 0, status, err)
  }

  // One of the lstat calls numbered from `first` up to `last` gave `err` for `path`.
  ghost predicate Lstat(
    fs: FileSystem, times: StatusTimeObservations, failures: NativeFailureRequest -> int,
    first: nat, last: nat, path: Path, err: int)
  {
    exists call: nat, status: FileStatus | first <= call < last ::
      LstatCall(fs, times, failures, call, path, status, err)
  }

  // The diagnostic for one name, empty if the name passes. -P looks for a leading '-' first, and -p and -P
  // refuse an empty name. Then -p looks only at the name and the other modes ask lstat.
  ghost predicate NameLine(
    raw: PathchkCmdRaw, path: string, fs: FileSystem, times: StatusTimeObservations,
    failures: NativeFailureRequest -> int, first: nat, last: nat, line: Bytes)
  {
    var data := Utf8.Encode(path);
    if raw.extra && LeadingHyphen(data) then line == LeadingHyphenText(Quoted(path))
    else if (raw.basic || raw.extra) && data == [] then line == EmptyNameText()
    else if raw.basic then PortableLine(path, line)
    else exists err: int :: Lstat(fs, times, failures, first, last, path, err) && HostLine(path, err, line)
  }

  // Each name gives one diagnostic, in operand order; the status says whether one of them is not empty.
  twostate predicate PreparedSpec(raw: PathchkCmdRaw, io: BenchIO.IO, report: Report)
    reads io.statusObservationsRegion
  {
    match raw.mode
    case ModeHelp => report == Printed(HelpText(), 0)
    case ModeVersion => report == Printed(VersionText(), 0)
    case ModeRun =>
      if raw.operands == [] then report == Rejected(MissingOperandText(), 1)
      else
        |report.parts| == |raw.operands| &&
        (forall i | 0 <= i < |raw.operands| ::
           report.parts[i].Diag? &&
           NameLine(raw, raw.operands[i], old(io.fs()), io.statusObservations(), old(io.trustedNativeFailures()),
                    old(io.statusCursor()), io.statusCursor(), report.parts[i].text)) &&
        report.exit == if forall i | 0 <= i < |report.parts| :: DiagnosticsOf(report.parts[i]) == [] then 0 else 1
  }

  twostate predicate Spec(raw: PathchkCmdRaw, io: BenchIO.IO, exit: int)
    reads io.statusObservationsRegion, io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  }
}
