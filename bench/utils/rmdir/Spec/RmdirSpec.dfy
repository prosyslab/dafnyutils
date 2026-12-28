include "RmdirSchema.dfy"
include "../../../core/CliText.dfy"
include "../../../core/Emission.dfy"
include "../../../core/PathNames.dfy"
include "../../../core/Sequences.dfy"

module RmdirSpec {
  import BenchIO
  import C = IOContract
  import Errno = Errnos
  import CliText
  import Utf8 = Utf8Semantics
  import PathNames
  import Sequences
  import opened BenchWorld
  import opened Emission
  import opened RmdirSchema

  function HelpText(): Bytes
  {
    "Usage: rmdir [OPTION]... DIRECTORY...\n"
    + "Remove the DIRECTORY(ies), if they are empty.\n"
    + "\n"
    + "      --ignore-fail-on-non-empty\n"
    + "         ignore each failure to remove a non-empty directory\n"
    + "  -p, --parents\n"
    + "         remove DIRECTORY and its ancestors;\n"
    + "         e.g., 'rmdir -p a/b' is similar to 'rmdir a/b a'\n"
    + "  -v, --verbose\n"
    + "         output a diagnostic for every directory processed\n"
    + "      --help\n"
    + "         display this help and exit\n"
    + "      --version\n"
    + "         output version information and exit\n"
    + "\n"
    + "Report bugs to: bug-coreutils@gnu.org\n"
    + "GNU coreutils home page: <https://www.gnu.org/software/coreutils/>\n"
    + "General help using GNU software: <https://www.gnu.org/gethelp/>\n"
    + "Report any translation bugs to <https://translationproject.org/team/>\n"
    + "Full documentation <https://www.gnu.org/software/coreutils/rmdir>\n"
    + "or available locally via: info '(coreutils) rmdir invocation'\n"
  }

  function VersionText(): Bytes
  {
    "rmdir (GNU coreutils) 9.10.13-2cf49\n"
    + "Copyright (C) 2026 Free Software Foundation, Inc.\n"
    + "License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.\n"
    + "This is free software: you are free to change and redistribute it.\n"
    + "There is NO WARRANTY, to the extent permitted by law.\n"
    + "\n"
    + "Written by David MacKenzie.\n"
  }

  function MissingOperandText(): Bytes
  {
    "rmdir: missing operand\n" + CliText.TryHelpText("rmdir")
  }

  // The line that --verbose prints before each removal.
  function VerboseText(quoted: Bytes): Bytes
  {
    "rmdir: removing directory, " + quoted + "\n"
  }

  // `what` is "directory " for a parent that -p expects to be a directory, and empty otherwise.
  function CannotRemoveText(what: string, quoted: Bytes, reason: string): Bytes
  {
    "rmdir: failed to remove " + Utf8.Encode(what) + quoted + ": " + Utf8.Encode(reason) + "\n"
  }

  function NotFollowedText(quoted: Bytes): Bytes
  {
    "rmdir: failed to remove " + quoted + ": Symbolic link not followed\n"
  }

  const OnWriteError := OutputFailure("rmdir: write error", 1, AtExit)

  // Some component follows a slash, so there is a parent for -p to remove.
  predicate HasParent(path: string)
  {
    exists i, j | 0 <= i < j < |path| :: path[i] == '/' && path[j] != '/'
  }

  // `parent` is what comes before the last component of `path`, without the slashes that end it.
  ghost predicate ParentName(path: string, parent: string)
  {
    exists head: string, name: string, trailing: string ::
      PathNames.LastComponentSplit(path, head, name, trailing) && head != "" &&
      if PathNames.SlashesOnly(head) then parent == "/" else PathNames.WithoutTrailingSlashes(head, parent)
  }

  // `path` without the slashes at its end; a path of slashes only stands for the root.
  ghost predicate StrippedSlashes(path: string, stripped: string)
  {
    if path != "" && PathNames.SlashesOnly(path) then stripped == "/"
    else PathNames.WithoutTrailingSlashes(path, stripped)
  }

  // One rmdir call: its argument, whether -p reached it, the file system before and after, the errno (0 for
  // success) and the diagnostic, which is empty for a success and for an ignored failure.
  datatype Removal = Removal(
    path: Path, parent: bool, before: FileSystem, after: FileSystem, err: int, note: Bytes)

  // -p makes the call `next` after the successful call `last`, on the parent that the text of its path names.
  ghost predicate ParentStep(raw: RmdirCmdRaw, last: Removal, next: Removal)
  {
    raw.parents && last.err == 0 && next.parent && ParentName(last.path, next.path)
  }

  // The calls for one operand: the operand, then with -p its parents for as long as the removals succeed.
  ghost predicate OperandRemovals(raw: RmdirCmdRaw, operand: string, chain: seq<Removal>)
  {
    chain != [] && chain[0].path == operand && !chain[0].parent &&
    (forall i {:trigger chain[i]} | 0 < i < |chain| :: ParentStep(raw, chain[i - 1], chain[i])) &&
    var last := chain[|chain| - 1];
    last.err != 0 || !raw.parents || !HasParent(last.path)
  }

  // Each call starts on the file system that the one before it left.
  ghost predicate Linked(before: FileSystem, after: FileSystem, calls: seq<Removal>)
  {
    calls != [] && calls[0].before == before && calls[|calls| - 1].after == after &&
    forall k | 0 < k < |calls| :: calls[k].before == calls[k - 1].after
  }

  // One read of the listing `handle`: `found` says whether it gave an entry.
  ghost predicate ReadsEntry(
    fs: FileSystem, handles: map<int, DirHandleState>, failures: NativeFailureRequest -> int, handle: int,
    found: bool)
  {
    exists after: map<int, DirHandleState>, name: string, kind: DirectoryEntryKind, err: int ::
      C.ReadDirSpec(fs, handles, failures, after, handle, found, name, kind, err)
  }

  // Opening the directory `path` and reading one entry besides "." and "..".
  ghost predicate FirstEntry(
    fs: FileSystem, handles: map<int, DirHandleState>, failures: NativeFailureRequest -> int, path: Path,
    found: bool)
  {
    exists listing: map<int, DirHandleState>, ok: bool, handle: int, err: int ::
      C.OpenDirSpec(fs, handles, failures, listing, path, false, ok, handle, err) &&
      if !ok then !found else ReadsEntry(fs, listing, failures, handle, found)
  }

  // Whether GNU sees an entry in the directory `path`. It does not follow a final symbolic link, and a
  // directory that cannot be opened or read does not count.
  ghost predicate SeenNonempty(
    fs: FileSystem, handles: map<int, DirHandleState>, failures: NativeFailureRequest -> int, path: Path,
    nonempty: bool)
  {
    exists linkOk: bool, link: bool, linkErr: int ::
      C.IsSymlinkSpec(fs, failures, path, linkOk, link, linkErr) &&
      if linkOk && link then !nonempty else FirstEntry(fs, handles, failures, path, nonempty)
  }

  // Whether --ignore-fail-on-non-empty hides the failure `err` of removing `path`.
  ghost predicate Ignorable(
    raw: RmdirCmdRaw, fs: FileSystem, handles: map<int, DirHandleState>, failures: NativeFailureRequest -> int,
    path: Path, err: int, ignored: bool)
  {
    if !raw.ignoreNonempty then !ignored
    else if err in {Errno.ENOTEMPTY, Errno.EEXIST} then ignored
    else if err in {Errno.EACCES, Errno.EPERM, Errno.EROFS, Errno.EBUSY} then
      SeenNonempty(fs, handles, failures, path, ignored)
    else !ignored
  }

  // The diagnostic for a failure that is not ignored. Linux refuses to remove through "link/", so GNU says that
  // the link is not followed if stat does not rule out a directory and the name without slashes is a link. In
  // the other such cases it names the operand without its slashes.
  ghost predicate FailureLine(
    fs: FileSystem, failures: NativeFailureRequest -> int, path: Path, parent: bool, err: int, line: Bytes)
  {
    var reason := C.CLocaleErrnoTextResult(err);
    if parent || err != Errno.ENOTDIR || !C.HasTrailingSlash(path) then
      line == CannotRemoveText(if parent && err != Errno.ENOTDIR then "directory " else "",
                               C.QuoteafPathResult(path), reason)
    else exists statOk: bool, isDir: bool, statErr: int ::
           C.IsDirectorySpec(fs, failures, path, true, statOk, isDir, statErr) &&
           if (statOk && !isDir) || (!statOk && statErr == Errno.ENOTDIR) then
             line == CannotRemoveText("", C.QuoteafPathResult(path), reason)
           else exists stripped: string, linkOk: bool, link: bool, linkErr: int ::
                  StrippedSlashes(path, stripped) &&
                  C.IsSymlinkSpec(fs, failures, stripped, linkOk, link, linkErr) &&
                  line == if linkOk && link then NotFollowedText(C.QuoteafPathResult(path))
                  else CannotRemoveText("", C.QuoteafPathResult(stripped), reason)
  }

  // The call is one that the system allows, and its diagnostic is the one that GNU prints for its result.
  ghost predicate Called(
    raw: RmdirCmdRaw, now: int, trusted: TrustedFilesystemRequest -> TrustedFilesystemResult,
    handles: map<int, DirHandleState>, failures: NativeFailureRequest -> int, call: Removal)
  {
    C.RemoveDirectorySpec(call.before, now, trusted, call.after, call.path, call.err == 0, call.err) &&
    if call.err == 0 then call.note == []
    else exists ignored: bool ::
           Ignorable(raw, call.after, handles, failures, call.path, call.err, ignored) &&
           if ignored then call.note == []
           else FailureLine(call.after, failures, call.path, call.parent, call.err, call.note)
  }

  ghost function CallParts(raw: RmdirCmdRaw, call: Removal): seq<Part>
  {
    [Out(if raw.verbose then VerboseText(C.QuoteafPathResult(call.path)) else []), Diag(call.note)]
  }

  // Each call prints its --verbose line and then its diagnostic. Any diagnostic makes the run fail.
  ghost function RunReport(raw: RmdirCmdRaw, calls: seq<Removal>): Report
  {
    Report(Sequences.Concat(seq(|calls|, k requires 0 <= k < |calls| => CallParts(raw, calls[k]))),
           if forall k | 0 <= k < |calls| :: calls[k].note == [] then 0 else 1)
  }

  // The file system effect of the run and what it prints.
  twostate predicate PreparedSpec(raw: RmdirCmdRaw, io: BenchIO.IO, report: Report)
    reads io.fsRegion, io.dirHandlesRegion
  {
    io.dirHandles() == old(io.dirHandles()) &&
    if raw.mode.ModeRun? && raw.operands != [] then
      exists calls: seq<Removal>, chains: seq<seq<Removal>> ::
        |chains| == |raw.operands| && calls == Sequences.Concat(chains) &&
        (forall i | 0 <= i < |chains| :: OperandRemovals(raw, raw.operands[i], chains[i])) &&
        Linked(old(io.fs()), io.fs(), calls) &&
        (forall k | 0 <= k < |calls| ::
           Called(raw, old(io.now()), old(io.trustedFilesystem()), old(io.dirHandles()),
                  old(io.trustedNativeFailures()), calls[k])) &&
        report == RunReport(raw, calls)
    else
      io.fs() == old(io.fs()) &&
      report == match raw.mode
                case ModeHelp => Printed(HelpText(), 0)
                case ModeVersion => Printed(VersionText(), 0)
                case ModeRun => Rejected(MissingOperandText(), 1)
  }

  twostate predicate Spec(raw: RmdirCmdRaw, io: BenchIO.IO, exit: int)
    reads io.fsRegion, io.dirHandlesRegion, io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  }
}
