include "RmSchema.dfy"
include "../../../core/CliText.dfy"
include "../../../core/Emission.dfy"
include "../../../core/Sequences.dfy"
include "../../../core/StringEscaping.dfy"

module RmSpec {
  import BenchIO
  import C = IOContract
  import Errno = Errnos
  import CliText
  import Utf8 = Utf8Semantics
  import Quote = StringEscaping
  import Sequences
  import opened BenchWorld
  import opened Emission
  import opened RmSchema

  function HelpText(): Bytes
  {
    "Usage: rm [OPTION]... [FILE]...\n"
    + "Remove (unlink) the FILE(s).\n"
    + "\n"
    + "  -f, --force\n"
    + "         ignore nonexistent files and arguments, never prompt\n"
    + "  -i\n"
    + "         prompt before every removal\n"
    + "  -I\n"
    + "         prompt once before removing more than three files,\n"
    + "         or when removing recursively; less intrusive than -i,\n"
    + "         while still giving protection against most mistakes\n"
    + "      --interactive[=WHEN]\n"
    + "         prompt according to WHEN: never, once (-I), or always (-i);\n"
    + "         without WHEN, prompt always\n"
    + "      --one-file-system\n"
    + "         when removing a hierarchy recursively,\n"
    + "         skip any directory that is on a file system different\n"
    + "         from that of the corresponding command line argument\n"
    + "      --no-preserve-root\n"
    + "         do not treat '/' specially\n"
    + "      --preserve-root[=all]\n"
    + "         do not remove '/' (default);\n"
    + "         with 'all', reject any command line argument\n"
    + "         on a separate device from its parent\n"
    + "  -r, -R, --recursive\n"
    + "         remove directories and their contents recursively\n"
    + "  -d, --dir\n"
    + "         remove empty directories\n"
    + "  -v, --verbose\n"
    + "         explain what is being done\n"
    + "      --help\n"
    + "         display this help and exit\n"
    + "      --version\n"
    + "         output version information and exit\n"
    + "\n"
    + "By default, rm does not remove directories.  Use the --recursive (-r or -R)\n"
    + "option to remove each listed directory, too, along with all of its contents.\n"
    + "\n"
    + "Any attempt to remove a file whose last file name component is '.' or '..'\n"
    + "is rejected with a diagnostic.\n"
    + "\n"
    + "To remove a file whose name starts with a '-', for example '-foo',\n"
    + "use one of these commands:\n"
    + "  rm -- -foo\n"
    + "\n"
    + "  rm ./-foo\n"
    + "\n"
    + "If you use rm to remove a file, it might be possible to recover\n"
    + "some of its contents, given sufficient expertise and/or time.  For greater\n"
    + "assurance that the contents are unrecoverable, consider using shred(1).\n"
    + "\n"
    + "Report bugs to: bug-coreutils@gnu.org\n"
    + "GNU coreutils home page: <https://www.gnu.org/software/coreutils/>\n"
    + "General help using GNU software: <https://www.gnu.org/gethelp/>\n"
    + "Report any translation bugs to <https://translationproject.org/team/>\n"
    + "Full documentation <https://www.gnu.org/software/coreutils/rm>\n"
    + "or available locally via: info '(coreutils) rm invocation'\n"
  }

  function VersionText(): Bytes
  {
    "rm (GNU coreutils) 9.10.13-2cf49\n"
    + "Copyright (C) 2026 Free Software Foundation, Inc.\n"
    + "License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.\n"
    + "This is free software: you are free to change and redistribute it.\n"
    + "There is NO WARRANTY, to the extent permitted by law.\n"
    + "\n"
    + "Written by Paul Rubin, David MacKenzie, Richard M. Stallman,\n"
    + "and Jim Meyering.\n"
  }

  const OnWriteError := OutputFailure("rm: write error", 1, AtExit)

  function MissingOperandText(): Bytes
  {
    "rm: missing operand\n" + CliText.TryHelpText("rm")
  }

  function Quoted(path: Path): Bytes
  {
    Quote.SpecQuoteAfBytes(Utf8.Encode(path))
  }

  // The diagnostic for a mode in which GNU ends before it looks at the file system.
  function RefusedModeText(mode: RmMode): Bytes
    requires mode.ModeInteractive? || mode.ModeInvalidInteractive? || mode.ModeInvalidPreserve? ||
             mode.ModeAbbreviatedNoPreserve?
  {
    match mode
    case ModeInteractive => CliText.NotSupportedText("rm", "interactive prompting")
    case ModeInvalidInteractive(value) => CliText.InvalidWordText("rm", "--interactive", value, WhenWords())
    case ModeInvalidPreserve(value) => "rm: unrecognized --preserve-root argument: " + Quoted(value) + "\n"
    case ModeAbbreviatedNoPreserve => "rm: you may not abbreviate the --no-preserve-root option\n"
  }

  // The line that suggests how to name a file that was read as an option. The first name is quoted only
  // if the shell needs it, and a colon alone does not count.
  function HintText(argument: string): Bytes
  {
    var encoded := Utf8.Encode(argument);
    var needsQuotes := exists i | 0 <= i < |encoded| ::
                         encoded[i] != ':' && Quote.SpecShellQuoteTriggerByte(encoded[i], i == 0, |encoded| == 1);
    "Try 'rm ./" + (if needsQuotes then Quote.SpecQuoteAfBytes(encoded) else encoded) +
    "' to remove the file " + Quote.SpecQuoteAfBytes(encoded) + ".\n"
  }

  // Whether GNU suggests `argument`: it looks like an option and lstat finds it.
  ghost predicate Suggested(
    trusted: TrustedFilesystemRequest -> TrustedFilesystemResult, fs: FileSystem, argument: string, found: bool)
  {
    if |argument| > 1 && argument[0] == '-' then
      exists err: int :: C.PathExistsSpec(fs, trusted, argument, false, found, err)
    else !found
  }

  // GNU suggests the first such argument, and prints nothing if there is none.
  ghost predicate Hint(
    trusted: TrustedFilesystemRequest -> TrustedFilesystemResult, fs: FileSystem, arguments: seq<string>,
    text: Bytes)
  {
    (text == [] && forall i | 0 <= i < |arguments| :: Suggested(trusted, fs, arguments[i], false)) ||
    exists k | 0 <= k < |arguments| ::
      (forall i | 0 <= i < k :: Suggested(trusted, fs, arguments[i], false)) &&
      Suggested(trusted, fs, arguments[k], true) && text == HintText(arguments[k])
  }

  // GNU drops repeated slashes at the end of an operand, but keeps "//" as it is.
  ghost predicate OperandPath(operand: string, path: Path)
  {
    if |operand| <= 2 then path == operand
    else
      path <= operand && (forall i | |path| <= i < |operand| :: operand[i] == '/') &&
      (path != operand ==> path != "" && path[|path| - 1] == '/') &&
      !(|path| > 1 && path[|path| - 1] == '/' && path[|path| - 2] == '/')
  }

  function ChildPath(parent: Path, name: string): Path
  {
    parent + (if |parent| > 0 && parent[|parent| - 1] == '/' then "" else "/") + name
  }

  // The last component of the path is "." or "..".
  predicate DotOperand(path: Path)
  {
    var parts := C.RawPathSegmentsFields(path);
    |parts| > 0 && parts[|parts| - 1] in {".", ".."}
  }

  // With -f these errors say that the name does not exist. A listing gave every name below an operand, so where
  // such a name is not found, rm has removed a part of the path to it, and that is a failure also with -f.
  predicate Ignored(raw: RmCmdRaw, top: bool, err: int)
  {
    raw.force && err in {Errno.ENOENT, Errno.ENOTDIR, Errno.EINVAL, Errno.EILSEQ} && (top || err != Errno.ENOENT)
  }

  // What the removal of a directory that rm could not list reports: the error of the listing explains
  // more than these errors of rmdir.
  function Reported(err: int, listingError: int): int
  {
    if listingError != 0 && err in {Errno.ENOTEMPTY, Errno.EISDIR, Errno.ENOTDIR, Errno.EEXIST}
    then listingError else err
  }

  ghost function CannotRemoveText(path: Path, err: int): Bytes
  {
    "rm: cannot remove " + Quoted(path) + ": " + Utf8.Encode(C.CLocaleErrnoTextResult(err)) + "\n"
  }

  ghost function TraversalText(path: Path, err: int): Bytes
  {
    "rm: traversal failed: " + Quote.SpecQuoteFBytes(Utf8.Encode(path)) + ": " +
    Utf8.Encode(C.CLocaleErrnoTextResult(err)) + "\n"
  }

  function RemovedText(path: Path, directory: bool): Bytes
  {
    (if directory then "removed directory " else "removed ") + Quoted(path) + "\n"
  }

  ghost function RootAttributesText(err: int): Bytes
  {
    "rm: failed to get attributes of '/': " + Utf8.Encode(C.CLocaleErrnoTextResult(err)) + "\n"
  }

  // Why rm leaves a directory alone without trying to remove it.
  datatype Refusal = NoRefusal | DirectoryRefusal | DotRefusal | RootRefusal |
                     CycleRefusal | DeviceRefusal | PreserveDeviceRefusal | ParentRefusal

  function RefusalText(path: Path, why: Refusal): Bytes
  {
    match why
    case NoRefusal => []
    case DirectoryRefusal => "rm: cannot remove " + Quoted(path) + ": Is a directory\n"
    case DotRefusal => "rm: refusing to remove '.' or '..' directory: skipping " + Quoted(path) + "\n"
    case RootRefusal =>
      (if path == "/" then "rm: it is dangerous to operate recursively on '/'\n"
       else "rm: it is dangerous to operate recursively on " + Quoted(path) + " (same as '/')\n") +
      "rm: use --no-preserve-root to override this failsafe\n"
    case CycleRefusal =>
      "rm: WARNING: Circular directory structure.\n" +
      "This almost certainly means that you have a corrupted file system.\n" +
      "NOTIFY YOUR SYSTEM MANAGER.\n" +
      "The following directory is part of the cycle:\n  " + Quote.SpecQuoteFBytes(Utf8.Encode(path)) + "\n\n"
    case DeviceRefusal => "rm: skipping " + Quoted(path) + ", since it's on a different device\n"
    case PreserveDeviceRefusal =>
      "rm: skipping " + Quoted(path) + ", since it's on a different device\n" +
      "rm: and --preserve-root=all is in effect\n"
    case ParentRefusal => "rm: failed to stat " + Quoted(ChildPath(path, "..")) + ": skipping " + Quoted(path) + "\n"
  }

  // What the recursion carries down: the identity of "/", the device of the operand and the directories
  // above this one.
  datatype Scope = Scope(rootKey: HostInodeKey, rootDevice: int, seen: set<HostInodeKey>)

  // What holds during the whole run.
  datatype Context = Context(
    ghost now: int,
    ghost trusted: TrustedFilesystemRequest -> TrustedFilesystemResult,
    ghost statuses: StatusTimeObservations,
    ghost failures: NativeFailureRequest -> int,
    ghost handles: map<int, DirHandleState>)

  // One name that rm visited: the file system before and after, what it printed, whether it failed, whether
  // the directories above it have to stay, and the names that it visited below.
  datatype Removal = Removal(
    path: Path, before: FileSystem, after: FileSystem, parts: seq<Part>, failed: bool, blocks: bool,
    children: seq<Removal>)

  // lstat of `path`.
  ghost predicate Looked(context: Context, fs: FileSystem, path: Path, status: IOResult<FileTimeStatus>)
  {
    C.FileTimesResultFields(context.statuses, context.failures, fs, path, false, status)
  }

  // One read of the listing `handle` that gave `name` and left the handles `after`.
  ghost predicate Gave(
    context: Context, fs: FileSystem, handle: int, before: map<int, DirHandleState>, name: string,
    after: map<int, DirHandleState>)
  {
    exists kind: DirectoryEntryKind ::
      C.ReadDirSpec(fs, before, context.failures, after, handle, true, name, kind, 0)
  }

  // The names that reading the directory `path` gives, in the order of the reads, until it ends or fails.
  ghost predicate Listing(
    context: Context, fs: FileSystem, path: Path, names: seq<string>, openError: int, readError: int)
  {
    if openError != 0 then
      names == [] && readError == 0 &&
      exists first: map<int, DirHandleState>, handle: int ::
        C.OpenDirSpec(fs, context.handles, context.failures, first, path, false, false, handle, openError)
    else
      exists first: map<int, DirHandleState>, handle: int ::
        C.OpenDirSpec(fs, context.handles, context.failures, first, path, false, true, handle, 0) &&
        exists states: seq<map<int, DirHandleState>> ::
          |states| == |names| + 1 && states[0] == first &&
          (forall k | 0 <= k < |names| :: Gave(context, fs, handle, states[k], names[k], states[k + 1])) &&
          exists last: map<int, DirHandleState>, kind: DirectoryEntryKind, closed: bool, closeError: int ::
            C.ReadDirSpec(fs, states[|names|], context.failures, last, handle, false, "", kind, readError) &&
            C.CloseDirSpec(last, context.failures, context.handles, handle, closed, closeError)
  }

  // One unlink or rmdir call. `top` marks an operand, `listingError` is the error that kept rm from listing
  // the directory (0 if none), and `missing` says that lstat did not find the name.
  ghost predicate Excision(
    context: Context, raw: RmCmdRaw, top: bool, directory: bool, listingError: int, missing: bool, removal: Removal)
  {
    removal.children == [] &&
    exists ok: bool, err: int ::
      (if directory then
         C.RemoveDirectorySpec(removal.before, context.now, context.trusted, removal.after, removal.path, ok, err)
       else C.UnlinkPathSpec(removal.before, context.now, context.trusted, removal.after, removal.path, ok, err)) &&
      // Linux says EROFS even for a name that does not exist; GNU then says ENOENT.
      var error := if err == Errno.EROFS && missing then Errno.ENOENT else err;
      removal.failed == (!ok && !Ignored(raw, top, error)) && removal.blocks == removal.failed &&
      removal.parts ==
      if ok then (if raw.verbose then [Out(RemovedText(removal.path, directory))] else [])
      else if removal.failed then [Diag(CannotRemoveText(removal.path, Reported(error, listingError)))]
      else []
  }

  // rm reports why it leaves the directory alone. Only a mount point keeps the directories above it.
  ghost predicate Refused(why: Refusal, removal: Removal)
  {
    removal.after == removal.before && removal.children == [] && removal.parts == [Diag(RefusalText(removal.path, why))] &&
    removal.failed && removal.blocks == why.DeviceRefusal?
  }

  // The checks that need only the status of the directory.
  function EarlyRefusal(raw: RmCmdRaw, path: Path, top: bool, scope: Scope, status: FileTimeStatus): Refusal
  {
    var key := HostInodeKey(status.device, status.inode);
    if !raw.recursive && !raw.directory then DirectoryRefusal
    else if !raw.recursive then NoRefusal
    else if top && DotOperand(path) then DotRefusal
    else if top && raw.preserveRoot && key == scope.rootKey then RootRefusal
    else if !top && raw.oneFileSystem && status.device != scope.rootDevice then DeviceRefusal
    else if key in scope.seen then CycleRefusal
    else NoRefusal
  }

  // --preserve-root=all leaves an operand alone whose parent is on another device.
  ghost predicate ParentCheck(
    context: Context, raw: RmCmdRaw, top: bool, fs: FileSystem, path: Path, status: FileTimeStatus, why: Refusal)
  {
    if !(raw.recursive && raw.preserveAll && top) then why == NoRefusal
    else
      exists parent: IOResult<FileTimeStatus> ::
        Looked(context, fs, ChildPath(path, ".."), parent) &&
        why == if parent.Err? then ParentRefusal
        else if parent.v.device != status.device then PreserveDeviceRefusal
        else NoRefusal
  }

  // Each removal starts on the file system that the one before it left.
  ghost predicate Linked(before: FileSystem, after: FileSystem, removals: seq<Removal>)
  {
    if removals == [] then after == before
    else
      removals[0].before == before && removals[|removals| - 1].after == after &&
      forall k | 0 < k < |removals| :: removals[k].before == removals[k - 1].after
  }

  // What the removals print, one after another.
  function Printouts(removals: seq<Removal>): seq<Part>
  {
    Sequences.Concat(seq(|removals|, i requires 0 <= i < |removals| => removals[i].parts))
  }

  predicate AnyFailed(removals: seq<Removal>)
  {
    exists i | 0 <= i < |removals| :: removals[i].failed
  }

  predicate AnyBlocks(removals: seq<Removal>)
  {
    exists i | 0 <= i < |removals| :: removals[i].blocks
  }

  // What rm does with the name `removal.path`. `top` marks an operand.
  ghost predicate Visited(context: Context, raw: RmCmdRaw, top: bool, scope: Scope, removal: Removal)
    decreases removal, 2
  {
    exists status: IOResult<FileTimeStatus> ::
      Looked(context, removal.before, removal.path, status) &&
      if status.Err? || !status.v.isDir then
        Excision(context, raw, top, false, 0, status.Err? && C.ResultErrno(status) == Errno.ENOENT, removal)
      else
        var why := EarlyRefusal(raw, removal.path, top, scope, status.v);
        if why != NoRefusal then Refused(why, removal)
        else
          exists mount: Refusal ::
            ParentCheck(context, raw, top, removal.before, removal.path, status.v, mount) &&
            if mount != NoRefusal then Refused(mount, removal)
            else Entered(context, raw, top, scope, status.v, removal)
  }

  // A directory that rm may remove. With -r it is listed first; if that gives no name, rm tries to remove
  // it as it is.
  ghost predicate Entered(
    context: Context, raw: RmCmdRaw, top: bool, scope: Scope, status: FileTimeStatus, removal: Removal)
    decreases removal, 1
  {
    if !raw.recursive then Excision(context, raw, top, true, 0, false, removal)
    else
      exists names: seq<string>, openError: int, readError: int ::
        Listing(context, removal.before, removal.path, names, openError, readError) &&
        if openError != 0 || (readError != 0 && names == []) then
          Excision(context, raw, top, true, if openError != 0 then openError else readError, false, removal)
        else
          var below := Scope(scope.rootKey, if top then status.device else scope.rootDevice,
                             scope.seen + {HostInodeKey(status.device, status.inode)});
          Emptied(context, raw, top, below, names, readError, removal)
  }

  // rm removes what is in the directory, in the order of the listing, and then the directory itself,
  // unless the listing failed or something below keeps it.
  ghost predicate Emptied(
    context: Context, raw: RmCmdRaw, top: bool, scope: Scope, names: seq<string>, readError: int,
    removal: Removal)
    decreases removal, 0
  {
    var children := removal.children;
    |children| == |names| &&
    (forall i | 0 <= i < |children| ::
       children[i].path == ChildPath(removal.path, names[i]) && Visited(context, raw, false, scope, children[i])) &&
    exists walked: FileSystem ::
      Linked(removal.before, walked, children) &&
      if readError != 0 then
        removal.after == walked &&
        removal.parts == Printouts(children) + [Diag(TraversalText(removal.path, readError))] &&
        removal.failed && removal.blocks == AnyBlocks(children)
      else if AnyBlocks(children) then
        removal.after == walked && removal.parts == Printouts(children) && removal.failed && removal.blocks
      else
        exists own: Removal ::
          own.path == removal.path && own.before == walked && own.after == removal.after &&
          Excision(context, raw, top, true, 0, false, own) &&
          removal.parts == Printouts(children) + own.parts &&
          removal.failed == (AnyFailed(children) || own.failed) && removal.blocks == own.blocks
  }

  // The operands are removed one after another; a failure does not stop the next one.
  ghost predicate OperandsRemoved(
    context: Context, raw: RmCmdRaw, rootKey: HostInodeKey, before: FileSystem, after: FileSystem, report: Report)
  {
    exists removals: seq<Removal> ::
      |removals| == |raw.operands| && Linked(before, after, removals) &&
      (forall i | 0 <= i < |removals| ::
         OperandPath(raw.operands[i], removals[i].path) &&
         Visited(context, raw, true, Scope(rootKey, 0, {}), removals[i])) &&
      report == Report(Printouts(removals), if AnyFailed(removals) then 1 else 0)
  }

  // With -r, GNU first examines "/", unless --no-preserve-root is given.
  ghost predicate Removed(context: Context, raw: RmCmdRaw, before: FileSystem, after: FileSystem, report: Report)
  {
    if raw.recursive && raw.preserveRoot then
      exists root: IOResult<FileTimeStatus> ::
        Looked(context, before, "/", root) &&
        if root.Err? then after == before && report == Rejected(RootAttributesText(C.ResultErrno(root)), 1)
        else OperandsRemoved(context, raw, HostInodeKey(root.v.device, root.v.inode), before, after, report)
    else OperandsRemoved(context, raw, HostInodeKey(0, 0), before, after, report)
  }

  // The file system effect of the run and what it prints.
  twostate predicate PreparedSpec(raw: RmCmdRaw, io: BenchIO.IO, report: Report)
    reads io.fsRegion, io.dirHandlesRegion
  {
    io.dirHandles() == old(io.dirHandles()) &&
    var context := Context(old(io.now()), old(io.trustedFilesystem()), io.statusObservations(),
                           old(io.trustedNativeFailures()), old(io.dirHandles()));
    match raw.mode
    case ModeRun =>
      if raw.operands == [] then
        io.fs() == old(io.fs()) && report == if raw.force then Report([], 0) else Rejected(MissingOperandText(), 1)
      else Removed(context, raw, old(io.fs()), io.fs(), report)
    case ModeHelp => io.fs() == old(io.fs()) && report == Printed(HelpText(), 0)
    case ModeVersion => io.fs() == old(io.fs()) && report == Printed(VersionText(), 0)
    case ModeUsageError(error, arguments) =>
      io.fs() == old(io.fs()) &&
      exists hint: Bytes ::
        Hint(old(io.trustedFilesystem()), old(io.fs()), arguments, hint) &&
        report == Rejected(CliText.OptionErrorText("rm", error) + hint + CliText.TryHelpText("rm"), 1)
    case _ => io.fs() == old(io.fs()) && report == Rejected(RefusedModeText(raw.mode), 1)
  }

  twostate predicate Spec(raw: RmCmdRaw, io: BenchIO.IO, exit: int)
    reads io.fsRegion, io.dirHandlesRegion, io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  }
}
