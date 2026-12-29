include "MvSchema.dfy"
include "../../../core/CliText.dfy"
include "../../../core/Decimal.dfy"
include "../../../core/Emission.dfy"
include "../../../core/PathNames.dfy"
include "../../../core/StringEscaping.dfy"

module MvSpec {
  import BenchIO
  import C = IOContract
  import Errno = Errnos
  import CliText
  import CliTypes
  import Utf8 = Utf8Semantics
  import Quote = StringEscaping
  import Decimal
  import PathNames
  import opened BenchWorld
  import opened Emission
  import opened MvSchema

  const HelpText: string :=
    "Usage: mv [OPTION]... [-T] SOURCE DEST\n"
    + "  or:  mv [OPTION]... SOURCE... DIRECTORY\n"
    + "  or:  mv [OPTION]... -t DIRECTORY SOURCE...\n"
    + "Rename SOURCE to DEST, or move SOURCE(s) to DIRECTORY.\n"
    + "\n"
    + "Mandatory arguments to long options are mandatory for short options too.\n"
    + "      --backup[=CONTROL]\n"
    + "         make a backup of each existing destination file\n"
    + "  -b\n"
    + "         like --backup but does not accept an argument\n"
    + "      --debug\n"
    + "         explain how a file is copied.  Implies -v\n"
    + "      --exchange\n"
    + "         exchange source and destination\n"
    + "  -f, --force\n"
    + "         do not prompt before overwriting\n"
    + "  -i, --interactive\n"
    + "         prompt before overwrite\n"
    + "  -n, --no-clobber\n"
    + "         do not overwrite an existing file\n"
    + "If you specify more than one of -i, -f, -n, only the final one takes effect.\n"
    + "      --no-copy\n"
    + "         do not copy if renaming fails\n"
    + "      --strip-trailing-slashes\n"
    + "         remove any trailing slashes from each SOURCE argument\n"
    + "  -S, --suffix=SUFFIX\n"
    + "         override the usual backup suffix\n"
    + "  -t, --target-directory=DIRECTORY\n"
    + "         move all SOURCE arguments into DIRECTORY\n"
    + "  -T, --no-target-directory\n"
    + "         treat DEST as a normal file\n"
    + "      --update[=UPDATE]\n"
    + "         control which existing files are updated;\n"
    + "         UPDATE={all,none,none-fail,older(default)}\n"
    + "  -u\n"
    + "         equivalent to --update[=older].  See below\n"
    + "  -v, --verbose\n"
    + "         explain what is being done\n"
    + "  -Z, --context\n"
    + "         set SELinux security context of destination file to default type\n"
    + "      --help\n"
    + "         display this help and exit\n"
    + "      --version\n"
    + "         output version information and exit\n"
    + "\n"
    + "UPDATE controls which existing files in the destination are replaced.\n"
    + "'all' is the default operation when an --update option is not specified,\n"
    + "and results in all existing files in the destination being replaced.\n"
    + "'none' is like the --no-clobber option, in that no files in the\n"
    + "destination are replaced, and skipped files do not induce a failure.\n"
    + "'none-fail' also ensures no files are replaced in the destination,\n"
    + "but any skipped files are diagnosed and induce a failure.\n"
    + "'older' is the default operation when --update is specified, and results\n"
    + "in files being replaced if they're older than the corresponding source file.\n"
    + "\n"
    + "The backup suffix is '~', unless set with --suffix or SIMPLE_BACKUP_SUFFIX.\n"
    + "The version control method may be selected via the --backup option or through\n"
    + "the VERSION_CONTROL environment variable.  Here are the values:\n"
    + "\n"
    + "  none, off       never make backups (even if --backup is given)\n"
    + "  numbered, t     make numbered backups\n"
    + "  existing, nil   numbered if numbered backups exist, simple otherwise\n"
    + "  simple, never   always make simple backups\n"
    + "\n"
    + "Report bugs to: bug-coreutils@gnu.org\n"
    + "GNU coreutils home page: <https://www.gnu.org/software/coreutils/>\n"
    + "General help using GNU software: <https://www.gnu.org/gethelp/>\n"
    + "Report any translation bugs to <https://translationproject.org/team/>\n"
    + "Full documentation <https://www.gnu.org/software/coreutils/mv>\n"
    + "or available locally via: info '(coreutils) mv invocation'\n"

  const VersionText: string :=
    "mv (GNU coreutils) 9.10.13-2cf49\n"
    + "Copyright (C) 2026 Free Software Foundation, Inc.\n"
    + "License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.\n"
    + "This is free software: you are free to change and redistribute it.\n"
    + "There is NO WARRANTY, to the extent permitted by law.\n"
    + "\n"
    + "Written by Mike Parker, David MacKenzie, and Jim Meyering.\n"

  const OnWriteError := OutputFailure("mv: write error", 1, AtExit)

  // Linux's errno for a busy text file.
  const ETXTBSY: int := 26

  // gnulib gives up after this many temporary names that are taken.
  const Attempts: nat := 238328

  function Quoted(path: string): Bytes
  {
    Quote.SpecQuoteAfBytes(Utf8.Encode(path))
  }

  // "mv: ...: " and the C locale text of `err`.
  ghost function Cannot(what: Bytes, err: int): Bytes
  {
    "mv: " + what + ": " + Utf8.Encode(C.CLocaleErrnoTextResult(err)) + "\n"
  }

  function UsageText(message: Bytes): Bytes
  {
    "mv: " + message + "\n" + CliText.TryHelpText("mv")
  }

  function MissingOperandText(operands: seq<string>): Bytes
  {
    if operands == [] then UsageText("missing file operand")
    else UsageText("missing destination file operand after " + Quoted(operands[0]))
  }

  // -n is --update=none and overrides --update.
  function Update(raw: MvCmdRaw): UpdateMode
  {
    if raw.overwriteMode == OverwriteSkip then UpdateNone else raw.updateMode
  }

  // The value of --backup, or else VERSION_CONTROL.
  function ControlText(env: map<string, string>, raw: MvCmdRaw): string
  {
    if raw.backupControl != "" then raw.backupControl
    else if "VERSION_CONTROL" in env then env["VERSION_CONTROL"]
    else ""
  }

  // An empty value means "existing"; abbreviations of a word count.
  function Control(env: map<string, string>, raw: MvCmdRaw): CliText.WordMatch<BackupMode>
  {
    if ControlText(env, raw) == "" then CliText.WordMatched(BackupExisting)
    else CliText.MatchWord(ControlText(env, raw), BackupWords())
  }

  // Why GNU refuses the backup options, which it checks after the operands; empty if it does not.
  function BackupRefusal(env: map<string, string>, raw: MvCmdRaw): Bytes
  {
    if !raw.makeBackups then []
    else if Update(raw) == UpdateNone || Update(raw) == UpdateNoneFail then
      UsageText("cannot combine --backup with --exchange, -n, or --update=none-fail")
    else if !Control(env, raw).WordMatched? then
      CliText.InvalidWordText("mv", if raw.backupControl != "" then "backup type" else "$VERSION_CONTROL",
                              ControlText(env, raw), BackupWords())
    else []
  }

  // What holds for every source. For a move into a directory, GNU names the files in it with `prefix`, and the
  // calls of mv reach them through `there`; both are empty otherwise.
  datatype Settings = Settings(
    verbose: bool, debug: bool, update: UpdateMode, noCopy: bool, backup: BackupMode, suffix: string,
    prefix: string, there: string)

  // The name that GNU gives the file that mv reaches under `path`.
  function Shown(settings: Settings, path: string): string
  {
    if |settings.there| <= |path| then settings.prefix + path[|settings.there|..] else path
  }

  function Named(settings: Settings, path: string): Bytes
  {
    Quoted(Shown(settings, path))
  }

  // The suffix is the value of -S, or else SIMPLE_BACKUP_SUFFIX, if that is a name without a directory,
  // which may end in slashes. Otherwise it is "~".
  ghost predicate BackupSuffix(env: map<string, string>, raw: MvCmdRaw, suffix: string)
  {
    var given := if raw.backupSuffix.Some? then raw.backupSuffix.value
                 else if "SIMPLE_BACKUP_SUFFIX" in env then env["SIMPLE_BACKUP_SUFFIX"]
                 else "";
    if exists name: string, trailing: string :: PathNames.LastComponentSplit(given, "", name, trailing)
    then suffix == given
    else suffix == "~"
  }

  ghost predicate Configured(env: map<string, string>, raw: MvCmdRaw, settings: Settings)
  {
    settings.verbose == (raw.verbose || raw.debug) && settings.debug == raw.debug &&
    settings.update == Update(raw) && settings.noCopy == raw.noCopy &&
    settings.backup == (if raw.makeBackups && Control(env, raw).WordMatched? then Control(env, raw).meaning
                        else BackupOff) &&
    BackupSuffix(env, raw, settings.suffix)
  }

  // --strip-trailing-slashes takes the slashes from the end of an operand; of a path of slashes one stays.
  ghost predicate Operand(raw: MvCmdRaw, operand: string, used: string)
  {
    if !raw.stripTrailingSlashes || operand == "" then used == operand
    else if PathNames.SlashesOnly(operand) then used == "/"
    else PathNames.WithoutTrailingSlashes(operand, used)
  }

  // `path` as the part before its last component, that component and then slashes. A path of slashes is all
  // before an empty name.
  ghost predicate SplitName(path: string, before: string, name: string)
  {
    if PathNames.SlashesOnly(path) then before == path && name == ""
    else exists trailing: string :: PathNames.LastComponentSplit(path, before, name, trailing)
  }

  // The last component of `path` without slashes; "" for a path of slashes.
  ghost predicate BaseName(path: string, base: string)
  {
    exists before: string :: SplitName(path, before, base)
  }

  // gnulib last_component: the last component and the slashes after it; "" for a path of slashes.
  ghost predicate LastPart(path: string, last: string)
  {
    exists before: string, name: string :: SplitName(path, before, name) && before + last == path
  }

  // What GNU puts before a name in `directory`.
  ghost predicate DirectoryPrefix(directory: string, prefix: string)
  {
    if PathNames.SlashesOnly(directory) then prefix == directory
    else exists trimmed: string :: PathNames.WithoutTrailingSlashes(directory, trimmed) && prefix == trimmed + "/"
  }

  // A component of `path` ends before position `end`.
  predicate ComponentEnd(path: string, end: nat)
  {
    0 < end <= |path| && path[end - 1] != '/' && (end == |path| || path[end] == '/')
  }

  // `trimmed` is `path` without the slashes at its end; a path of slashes stays as it is.
  ghost predicate Trimmed(path: string, trimmed: string)
  {
    if PathNames.SlashesOnly(path) then trimmed == path else PathNames.WithoutTrailingSlashes(path, trimmed)
  }

  // What holds during the whole run.
  datatype Context = Context(
    ghost now: int,
    ghost trusted: TrustedFilesystemRequest -> TrustedFilesystemResult,
    ghost statuses: StatusTimeObservations,
    ghost failures: NativeFailureRequest -> int,
    ghost handles: map<int, DirHandleState>,
    ghost env: map<string, string>)

  // lstat of `path`, or stat if `follow`.
  ghost predicate Looked(
    context: Context, fs: FileSystem, path: string, follow: bool, status: IOResult<FileTimeStatus>)
  {
    C.FileTimesResultFields(context.statuses, context.failures, fs, path, follow, status)
  }

  function Key(status: FileTimeStatus): HostInodeKey
  {
    HostInodeKey(status.device, status.inode)
  }

  // Whether the last component of `path` keeps its meaning while mv renames: it is neither "..", which follows a
  // directory that is moved, nor a symbolic link, which an earlier source can replace.
  ghost predicate Fixed(context: Context, fs: FileSystem, path: string, fixed: bool)
  {
    exists status: IOResult<FileTimeStatus> ::
      Looked(context, fs, path, false, status) &&
      fixed == (status.Ok? && !status.v.isSymlink && !BaseName(path, ".."))
  }

  // Whether every component of `path` keeps its meaning.
  ghost predicate Downward(context: Context, fs: FileSystem, path: string, downward: bool)
  {
    if downward then
      forall end: nat {:trigger ComponentEnd(path, end)} | ComponentEnd(path, end) ::
        Fixed(context, fs, path[..end], true)
    else exists end: nat :: ComponentEnd(path, end) && Fixed(context, fs, path[..end], false)
  }

  // How mv reaches the files of the target directory, which GNU keeps open: through the operand's own prefix if
  // the operand keeps its meaning, else through the physical path of the directory. None without such a path.
  ghost predicate Reaches(
    context: Context, fs: FileSystem, directory: string, prefix: string, there: CliTypes.OptionalString)
  {
    exists downward: bool ::
      Downward(context, fs, directory, downward) &&
      if downward then there == CliTypes.Some(prefix)
      else
        exists ok: bool, physical: string, err: int ::
          C.ResolvePathIdentitySpec(fs, context.failures, directory, ok, physical, err) &&
          if !ok then there == CliTypes.None
          else there.Some? && DirectoryPrefix(physical, there.value)
  }

  // GNU opens a directory operand, following links: the errno, or ENOTDIR for another kind of file.
  ghost predicate Opened(context: Context, fs: FileSystem, path: string, err: int)
  {
    exists status: IOResult<FileTimeStatus> ::
      Looked(context, fs, path, true, status) &&
      err == if status.Err? then C.ResultErrno(status) else if status.v.isDir then 0 else Errno.ENOTDIR
  }

  ghost predicate Renamed(
    context: Context, before: FileSystem, source: string, target: string, after: FileSystem, err: int)
  {
    exists ok: bool ::
      C.RenamePathSpec(before, context.now, context.failures, after, source, target, ok, err)
  }

  // renameat2 with RENAME_NOREPLACE, which refuses an existing `target`. `file` is the identity of the source.
  ghost predicate RenamedNew(
    context: Context, before: FileSystem, source: string, target: string, after: FileSystem, err: int,
    file: HostInodeKey)
  {
    exists entry: string, found: IOResult<FileTimeStatus> ::
      Trimmed(source, entry) && Looked(context, before, entry, false, found) &&
      if found.Err? then after == before && err == C.ResultErrno(found)
      else
        file == Key(found.v) &&
        exists name: string, there: IOResult<FileTimeStatus> ::
          Trimmed(target, name) && Looked(context, before, name, false, there) &&
          if there.Ok? then after == before && err == Errno.EEXIST
          else if C.ResultErrno(there) != Errno.ENOENT then after == before && err == C.ResultErrno(there)
          else Renamed(context, before, source, target, after, err)
  }

  ghost predicate LinkedTo(
    context: Context, before: FileSystem, source: string, target: string, after: FileSystem, err: int)
  {
    exists ok: bool ::
      C.CreateHardLinkSpec(before, context.now, context.trusted, after, source, target, ok, err)
  }

  ghost predicate Unlinked(context: Context, before: FileSystem, path: string, after: FileSystem, err: int)
  {
    exists ok: bool :: C.UnlinkPathSpec(before, context.now, context.trusted, after, path, ok, err)
  }

  // `path` is another name in the directory of `destination`.
  ghost predicate Beside(destination: string, path: string)
  {
    exists before: string, name: string, leaf: string ::
      SplitName(destination, before, name) && leaf != "" && '/' !in leaf && path == before + leaf
  }

  // A link at `path` fails because something is there, after calls that changed nothing but access times.
  ghost predicate Taken(context: Context, before: FileSystem, earlier: string, path: string)
  {
    exists start: FileSystem, after: FileSystem ::
      C.FailedFilesystemEffectFields(before, start) &&
      LinkedTo(context, start, earlier, path, after, Errno.EEXIST)
  }

  // gnulib force_linkat: link `earlier` at `destination`. An existing name is replaced by renaming a link that
  // was made at a free name beside it, so it is not lost if the link fails. `replaced` says that it existed.
  ghost predicate HardLinked(
    context: Context, before: FileSystem, earlier: string, destination: string, after: FileSystem, err: int,
    replaced: bool)
  {
    exists direct: FileSystem, first: int ::
      LinkedTo(context, before, earlier, destination, direct, first) &&
      if first != Errno.EEXIST then after == direct && err == first && !replaced
      else
        replaced == (err == 0) &&
        exists start: FileSystem, temporary: string, linked: FileSystem, second: int ::
          C.FailedFilesystemEffectFields(direct, start) && Beside(destination, temporary) &&
          LinkedTo(context, start, earlier, temporary, linked, second) &&
          (second == Errno.EEXIST ==>
             exists taken: set<string> ::
               |taken| == Attempts &&
               forall path | path in taken :: Beside(destination, path) && Taken(context, direct, earlier, path)) &&
          if second != 0 then after == linked && err == second
          else
            exists renamed: FileSystem, gone: int ::
              Renamed(context, linked, temporary, destination, renamed, err) &&
              Unlinked(context, renamed, temporary, after, gone)
  }

  // A file that an earlier source left at the name `name` in the destination directory.
  datatype Record = Record(file: HostInodeKey, name: string)

  // What one source did. `stops` ends the run. `made` is what a later source must not overwrite and `kept`
  // is what a later hard link of the same file is linked to.
  datatype Outcome = Outcome(parts: seq<Part>, failed: bool, stops: bool, made: seq<Record>, kept: seq<Record>)

  function Failed(parts: seq<Part>): Outcome
  {
    Outcome(parts, true, false, [], [])
  }

  predicate JustCreated(history: seq<Outcome>, name: string, file: HostInodeKey)
  {
    exists k | 0 <= k < |history| :: Record(file, name) in history[k].made
  }

  ghost predicate Remembered(history: seq<Outcome>, file: HostInodeKey, name: string)
  {
    exists k | 0 <= k < |history| :: Record(file, name) in history[k].kept
  }

  // GNU looks up and renames onto an empty destination as ".", while it still calls it ''.
  function Reached(destination: string): string
  {
    if destination == "" then "." else destination
  }

  // The path of `other` in the directory of `destination`, which ends in `name`.
  function Sibling(destination: string, name: string, other: string): string
  {
    if |name| <= |destination| then destination[..|destination| - |name|] + other else other
  }

  function Unsupported(source: string, destination: string): Bytes
  {
    CliText.NotSupportedText(
      "mv", "moving " + Quoted(source) + " to " + Quoted(destination) + " between file systems")
  }

  function UnreachedText(directory: string): Bytes
  {
    CliText.NotSupportedText("mv", "target directory " + Quoted(directory) + " without a physical path")
  }

  function RemovedText(path: string): Bytes
  {
    "removed " + Quoted(path) + "\n"
  }

  ghost function CannotLinkText(destination: string, earlier: string, err: int): Bytes
  {
    Cannot("cannot create hard link " + Quoted(destination) + " to " + Quoted(earlier), err)
  }

  // The diagnostic of the rename that moves a source.
  ghost function MoveFailureText(source: string, destination: string, err: int): Bytes
  {
    if err == Errno.EINVAL then
      "mv: cannot move " + Quoted(source) + " to a subdirectory of itself, " + Quoted(destination) + "\n"
    else if err in {Errno.EDQUOT, Errno.EEXIST, Errno.EISDIR, Errno.EMLINK, Errno.ENOSPC, ETXTBSY,
                    Errno.ENOTEMPTY} then
      Cannot("cannot overwrite " + Quoted(destination), err)
    else Cannot("cannot move " + Quoted(source) + " to " + Quoted(destination), err)
  }

  // What follows the rename of the source, which gave `err`. `remember` says that the file has other links
  // or is a directory.
  ghost function Concluded(
    settings: Settings, source: string, destination: string, name: string, backup: string, file: HostInodeKey,
    remember: bool, err: int): Outcome
  {
    var record := [Record(file, name)];
    var kept := if remember then record else [];
    if err == 0 then
      Outcome(
        if settings.verbose then
          [Out("renamed " + Quoted(source) + " -> " + Named(settings, destination) +
               (if backup == "" then [] else " (backup: " + Named(settings, backup) + ")") + "\n")]
        else [],
        false, false, record, kept)
    else if err == Errno.EXDEV && !settings.noCopy then
      Outcome([Diag(Unsupported(source, Shown(settings, destination)))], true, true, [], [])
    else
      Outcome([Diag(MoveFailureText(source, Shown(settings, destination), err))], true, false, [],
              if err == Errno.EINVAL then kept else [])
  }

  // The destination that was moved aside to `backup` takes its name again.
  ghost predicate Restored(
    context: Context, settings: Settings, before: FileSystem, backup: string, destination: string,
    after: FileSystem, parts: seq<Part>)
  {
    if backup == "" then after == before && parts == []
    else
      exists err: int ::
        Renamed(context, before, backup, Reached(destination), after, err) &&
        parts == if err != 0 then [Diag(Cannot("cannot un-backup " + Named(settings, destination), err))]
        else if settings.verbose then
          [Out(Named(settings, backup) + " -> " + Named(settings, destination) + " (unbackup)\n")]
        else []
  }

  // An earlier source was the same file and is at `earlier`: the destination becomes a link to it, and the
  // source is removed.
  ghost predicate Preserved(
    context: Context, settings: Settings, source: string, destination: string, earlier: string,
    backup: string, before: FileSystem, after: FileSystem, outcome: Outcome)
  {
    exists linked: FileSystem, err: int, replaced: bool ::
      HardLinked(context, before, earlier, destination, linked, err, replaced) &&
      if err != 0 then
        exists undone: seq<Part> ::
          Restored(context, settings, linked, backup, destination, after, undone) &&
          outcome ==
          Failed([Diag(CannotLinkText(Shown(settings, destination), Shown(settings, earlier), err))] + undone)
      else
        exists gone: int ::
          Unlinked(context, linked, source, after, gone) &&
          outcome == Outcome(
            (if settings.verbose && replaced then [Out(RemovedText(Shown(settings, destination)))] else []) +
            (if gone != 0 then [Diag(Cannot("cannot remove " + Quoted(source), gone))]
             else if settings.verbose then [Out(RemovedText(source))]
             else []),
            gone != 0, false, [], [])
  }

  // The source takes its place: as a hard link if an earlier source was the same file, else by rename.
  // `tried` is the errno of the first rename; a destination that exists needs a second one.
  ghost predicate Placed(
    context: Context, settings: Settings, history: seq<Outcome>, source: string, destination: string,
    name: string, status: FileTimeStatus, tried: int, backup: string, before: FileSystem, after: FileSystem,
    outcome: Outcome)
  {
    var file := Key(status);
    if exists earlier: string :: Remembered(history, file, earlier) then
      exists earlier: string ::
        Remembered(history, file, earlier) &&
        var sibling := Sibling(destination, name, earlier);
        if !status.isDir then
          Preserved(context, settings, source, destination, sibling, backup, before, after, outcome)
        else if earlier == name then
          after == before &&
          outcome == Outcome(
            [Diag("mv: warning: source directory " + Quoted(source) + " specified more than once\n")],
            false, false, [], [])
        else
          exists undone: seq<Part> ::
            Restored(context, settings, before, backup, destination, after, undone) &&
            outcome == Failed(
              [Diag("mv: will not create hard link " + Named(settings, destination) + " to directory " +
                    Named(settings, sibling) + "\n")] + undone)
    else
      var remember := status.isDir || status.linkCount > 1;
      if tried == Errno.EEXIST then
        exists renamed: FileSystem, err: int ::
          Renamed(context, before, source, Reached(destination), renamed, err) &&
          if err == Errno.EXDEV && !settings.noCopy then
            // GNU would copy now. mv refuses, and the destination that was moved aside comes back.
            exists undone: seq<Part> ::
              Restored(context, settings, renamed, backup, destination, after, undone) &&
              outcome ==
              Outcome([Diag(Unsupported(source, Shown(settings, destination)))] + undone, true, true, [], [])
          else
            after == renamed &&
            outcome == Concluded(settings, source, destination, name, backup, file, remember, err)
      else
        after == before &&
        outcome == Concluded(settings, source, destination, name, backup, file, remember, tried)
  }

  // Whether two files of a move are one for GNU: distinct ones, one file, or a directory that GNU cannot
  // look at, which ends the run.
  datatype Verdict = Distinct | OneFile | Stuck(directory: string, err: int)

  // gnulib same_nameat: one entry if the last components are equal and the directories are one.
  ghost predicate ByName(context: Context, fs: FileSystem, a: string, b: string, verdict: Verdict)
  {
    exists left: string, right: string ::
      PathNames.BasenameRelation(a, left) && PathNames.BasenameRelation(b, right) &&
      if left != right then verdict == Distinct
      else
        exists from: string, to: string, first: IOResult<FileTimeStatus> ::
          PathNames.DirnameRelation(a, from) && PathNames.DirnameRelation(b, to) &&
          Looked(context, fs, from, false, first) &&
          if first.Err? then verdict == Stuck(from, C.ResultErrno(first))
          else
            exists second: IOResult<FileTimeStatus> ::
              Looked(context, fs, to, false, second) &&
              verdict == if second.Err? then Stuck(to, C.ResultErrno(second))
              else if Key(first.v) == Key(second.v) then OneFile
              else Distinct
  }

  // A symbolic link `source` and the file that it leads to.
  ghost predicate Referent(context: Context, fs: FileSystem, source: string, file: HostInodeKey, verdict: Verdict)
  {
    exists followed: IOResult<FileTimeStatus> ::
      Looked(context, fs, source, true, followed) &&
      verdict == if followed.Ok? && Key(followed.v) == file then OneFile else Distinct
  }

  // GNU same_file_ok for a move onto an existing destination.
  ghost predicate Judged(
    context: Context, settings: Settings, fs: FileSystem, source: string, destination: string,
    status: FileTimeStatus, there: FileTimeStatus, verdict: Verdict)
  {
    var same := Key(status) == Key(there);
    var links := status.isSymlink && there.isSymlink;
    if settings.backup != BackupOff then
      if !same && !links then verdict == Distinct else ByName(context, fs, source, destination, verdict)
    else if links then
      if same then verdict == OneFile else ByName(context, fs, source, destination, verdict)
    else if there.isSymlink then verdict == Distinct
    else if !status.isSymlink then verdict == if same then OneFile else Distinct
    else if there.linkCount <= 1 then Referent(context, fs, source, Key(there), verdict)
    else
      // A link moved onto its referent is fine if another name of the file stays.
      exists ok: bool, resolved: string, err: int ::
        C.ResolvePathIdentitySpec(fs, context.failures, source, ok, resolved, err) &&
        if ok then ByName(context, fs, resolved, destination, verdict)
        else Referent(context, fs, source, Key(there), verdict)
  }

  predicate NotOlder(there: FileTimeStatus, status: FileTimeStatus)
  {
    there.mtimeSec > status.mtimeSec ||
    (there.mtimeSec == status.mtimeSec && there.mtimeNsec >= status.mtimeNsec)
  }

  function SkippedParts(settings: Settings, destination: string): seq<Part>
  {
    if settings.debug then [Out("skipped " + Named(settings, destination) + "\n")] else []
  }

  // -n, --update=none and none-fail leave an existing destination alone.
  function Declined(settings: Settings, destination: string): Outcome
  {
    if settings.update == UpdateNoneFail then
      Failed([Diag("mv: not replacing " + Named(settings, destination) + "\n")])
    else Outcome(SkippedParts(settings, destination), false, false, [], [])
  }

  // --update leaves a destination that is not older than the source. GNU remembers it for the other links of
  // the file, and links it to the destination of an earlier one.
  ghost predicate Older(
    context: Context, settings: Settings, history: seq<Outcome>, destination: string, name: string,
    file: HostInodeKey, before: FileSystem, after: FileSystem, outcome: Outcome)
  {
    if exists earlier: string :: Remembered(history, file, earlier) then
      exists earlier: string, err: int, replaced: bool ::
        Remembered(history, file, earlier) &&
        var sibling := Sibling(destination, name, earlier);
        HardLinked(context, before, sibling, destination, after, err, replaced) &&
        outcome ==
        if err != 0 then
          Failed([Diag(CannotLinkText(Shown(settings, destination), Shown(settings, sibling), err))])
        else Outcome(
               (if settings.verbose && replaced then [Out(RemovedText(Shown(settings, destination)))] else []) +
               SkippedParts(settings, destination), false, false, [], [])
    else
      after == before &&
      outcome == Outcome(SkippedParts(settings, destination), false, false, [], [Record(file, name)])
  }

  // GNU refuses a simple backup that would overwrite the source: the source is named like the backup of the
  // destination and is that file.
  ghost predicate SourceIsBackup(
    context: Context, settings: Settings, fs: FileSystem, source: string, destination: string, name: string,
    file: HostInodeKey, doubtful: bool)
  {
    if settings.backup == BackupNumbered then !doubtful
    else
      exists last: string, target: string ::
        LastPart(source, last) && LastPart(name, target) &&
        if last != target + settings.suffix then !doubtful
        else
          exists there: IOResult<FileTimeStatus> ::
            Looked(context, fs, destination + settings.suffix, true, there) &&
            doubtful == (there.Ok? && Key(there.v) == file)
  }

  // --backup moves the destination aside first. So that nothing changes if the source is on another file
  // system, mv asks before: a rename to "DIRECTORY/." cannot succeed, and it says EXDEV there.
  ghost predicate CrossesDevices(
    context: Context, settings: Settings, fs: FileSystem, source: string, destination: string, crosses: bool)
  {
    if settings.noCopy then !crosses
    else
      exists directory: string, err: int ::
        PathNames.DirnameRelation(destination, directory) &&
        Renamed(context, fs, source, directory + "/.", fs, err) && crosses == (err == Errno.EXDEV)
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
    context: Context, fs: FileSystem, path: string, names: seq<string>, openError: int, readError: int)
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

  // One more than the largest N among the entries `base`.~N~, or 1 without such an entry.
  ghost predicate NextNumber(names: seq<string>, base: string, next: nat)
  {
    next >= 1 &&
    (next > 1 ==> PathNames.NumberedBackupPath(base, next - 1) in names) &&
    forall n: nat | n >= next :: PathNames.NumberedBackupPath(base, n) !in names
  }

  // The number of the next backup has as many digits as the number before it, which exists.
  predicate AsLongAsBefore(next: nat)
  {
    next > 1 && |Decimal.NatText(next)| == |Decimal.NatText(next - 1)|
  }

  // The destination is renamed to the backup name `backup`; a numbered backup never replaces a file. `long`
  // says that a numbered or existing backup has a name that GNU shortens, which this benchmark does not do, so
  // nothing is renamed: GNU does that to names of more than 254 bytes, but takes a numbered backup that is as
  // long as the one before it.
  ghost predicate MovedAside(
    context: Context, settings: Settings, before: FileSystem, destination: string, backup: string,
    after: FileSystem, err: int, long: bool)
  {
    exists trimmed: string ::
      Trimmed(destination, trimmed) &&
      if settings.backup == BackupSimple then
        !long && backup == trimmed + settings.suffix && Renamed(context, before, destination, backup, after, err)
      else
        // The names beside the destination are listed to find the highest backup number.
        exists parent: string, base: string, names: seq<string>, openError: int, readError: int ::
          SplitName(destination, parent, base) &&
          Listing(context, before, parent + ".", names, openError, readError) &&
          if openError == 0 && readError != 0 then
            backup == "" && !long && after == before && err == readError
          else
            exists next: nat, last: string ::
              var simple := settings.backup == BackupExisting && next == 1;
              NextNumber(names, base, next) &&
              backup == (if simple then trimmed + settings.suffix
                         else PathNames.NumberedBackupPath(trimmed, next)) &&
              BaseName(backup, last) &&
              long == (!AsLongAsBefore(next) && |Utf8.Encode(last)| > 254) &&
              if long then after == before && err == 0
              else if simple then Renamed(context, before, destination, backup, after, err)
              else exists file: HostInodeKey :: RenamedNew(context, before, destination, backup, after, err, file)
  }

  ghost predicate BackedUp(
    context: Context, settings: Settings, history: seq<Outcome>, source: string, destination: string,
    name: string, status: FileTimeStatus, before: FileSystem, after: FileSystem, outcome: Outcome)
  {
    exists doubtful: bool ::
      SourceIsBackup(context, settings, before, source, destination, name, Key(status), doubtful) &&
      if doubtful then
        after == before &&
        outcome == Failed(
          [Diag("mv: backing up " + Named(settings, destination) + " might destroy source;  " + Quoted(source) +
                " not moved\n")])
      else if name == "" then
        // There is nothing to move aside: the rename of an empty name finds nothing.
        Placed(context, settings, history, source, destination, name, status, Errno.EEXIST, "", before, after,
               outcome)
      else
        exists crosses: bool ::
          CrossesDevices(context, settings, before, source, destination, crosses) &&
          if crosses then
            after == before &&
            outcome == Outcome([Diag(Unsupported(source, Shown(settings, destination)))], true, true, [], [])
          else
            exists aside: FileSystem, backup: string, err: int, long: bool ::
              MovedAside(context, settings, before, destination, backup, aside, err, long) &&
              if long then
                after == aside &&
                outcome == Failed(
                  [Diag(CliText.NotSupportedText(
                          "mv", "shortening the backup name of " + Named(settings, destination)))])
              else if err != 0 && (err != Errno.ENOENT || backup == "") then
                after == aside &&
                outcome == Failed([Diag(Cannot("cannot backup " + Named(settings, destination), err))])
              else
                Placed(context, settings, history, source, destination, name, status, Errno.EEXIST,
                       if err == 0 then backup else "", aside, after, outcome)
  }

  // The destination exists.
  ghost predicate Replaced(
    context: Context, settings: Settings, history: seq<Outcome>, source: string, destination: string,
    name: string, status: FileTimeStatus, there: FileTimeStatus, before: FileSystem, after: FileSystem,
    outcome: Outcome)
  {
    if settings.update == UpdateNone || settings.update == UpdateNoneFail then
      after == before && outcome == Declined(settings, destination)
    else
      exists verdict: Verdict ::
        Judged(context, settings, before, source, Reached(destination), status, there, verdict) &&
        if verdict.Stuck? then
          after == before &&
          outcome == Outcome([Diag(Cannot(Utf8.Encode(verdict.directory), verdict.err))], true, true, [], [])
        else if verdict.OneFile? then
          after == before &&
          outcome == Failed(
            [Diag("mv: " + Quoted(source) + " and " + Named(settings, destination) + " are the same file\n")])
        else if settings.update == UpdateOlder && !status.isDir && NotOlder(there, status) then
          Older(context, settings, history, destination, name, Key(status), before, after, outcome)
        else if status.isDir != there.isDir && settings.backup == BackupOff then
          after == before &&
          outcome == Failed(
            [Diag(if status.isDir then
                    "mv: cannot overwrite non-directory " + Named(settings, destination) + " with directory " +
                    Quoted(source) + "\n"
                  else
                    "mv: cannot overwrite directory " + Named(settings, destination) + " with non-directory " +
                    Quoted(source) + "\n")])
        else if !there.isDir && settings.backup != BackupNumbered && JustCreated(history, name, Key(there)) then
          after == before &&
          outcome == Failed(
            [Diag("mv: will not overwrite just-created " + Named(settings, destination) + " with " + Quoted(source) +
                  "\n")])
        else if settings.backup != BackupOff && !BaseName(source, ".") && !BaseName(source, "..")
        then BackedUp(context, settings, history, source, destination, name, status, before, after, outcome)
        else
          Placed(context, settings, history, source, destination, name, status, Errno.EEXIST, "", before, after,
                 outcome)
  }

  // What GNU does with a source after the first rename, which gave `tried` for the file `file`.
  ghost predicate Handled(
    context: Context, settings: Settings, history: seq<Outcome>, source: string, destination: string,
    name: string, tried: int, file: HostInodeKey, before: FileSystem, after: FileSystem, outcome: Outcome)
  {
    if tried == 0 then
      after == before && outcome == Concluded(settings, source, destination, name, "", file, false, 0)
    else if tried == Errno.EEXIST && (settings.update == UpdateNone || settings.update == UpdateNoneFail) then
      after == before && outcome == Declined(settings, destination)
    else
      exists found: IOResult<FileTimeStatus> ::
        Looked(context, before, source, false, found) &&
        if found.Err? then
          after == before &&
          outcome == Failed([Diag(Cannot("cannot stat " + Quoted(source), C.ResultErrno(found)))])
        else
          exists there: IOResult<FileTimeStatus> ::
            Looked(context, before, Reached(destination), false, there) &&
            if there.Ok? then
              Replaced(context, settings, history, source, destination, name, found.v, there.v, before, after,
                       outcome)
            else if C.ResultErrno(there) != Errno.ENOENT then
              after == before &&
              outcome == Failed([Diag(Cannot("cannot stat " + Named(settings, destination), C.ResultErrno(there)))])
            else
              Placed(context, settings, history, source, destination, name, found.v, tried, "", before, after,
                     outcome)
  }

  ghost predicate Step(
    context: Context, settings: Settings, history: seq<Outcome>, source: string, destination: string,
    name: string, before: FileSystem, after: FileSystem, outcome: Outcome)
  {
    exists tried: int, file: HostInodeKey, renamed: FileSystem ::
      RenamedNew(context, before, source, Reached(destination), renamed, tried, file) &&
      Handled(context, settings, history, source, destination, name, tried, file, renamed, after, outcome)
  }

  // One operand moved into the target directory.
  ghost predicate Entered(
    context: Context, settings: Settings, raw: MvCmdRaw, history: seq<Outcome>, operand: string,
    before: FileSystem, after: FileSystem, outcome: Outcome)
  {
    exists source: string, name: string ::
      Operand(raw, operand, source) && BaseName(source, name) &&
      Step(context, settings, history, source, settings.there + name, name, before, after, outcome)
  }

  ghost function Printouts(outcomes: seq<Outcome>): seq<Part>
  {
    if outcomes == [] then []
    else Printouts(outcomes[..|outcomes| - 1]) + outcomes[|outcomes| - 1].parts
  }

  predicate AnyFailed(outcomes: seq<Outcome>)
  {
    exists k | 0 <= k < |outcomes| :: outcomes[k].failed
  }

  // The operands go into `directory` one after another, until one of them ends the run.
  ghost predicate Into(
    context: Context, raw: MvCmdRaw, directory: string, operands: seq<string>, before: FileSystem,
    after: FileSystem, report: Report)
  {
    var refusal := BackupRefusal(context.env, raw);
    if refusal != [] then after == before && report == Rejected(refusal, 1)
    else
      exists prefix: string, there: CliTypes.OptionalString ::
        DirectoryPrefix(directory, prefix) && Reaches(context, before, directory, prefix, there) &&
        if there.None? then after == before && report == Rejected(UnreachedText(directory), 1)
        else
          exists settings: Settings, outcomes: seq<Outcome>, states: seq<FileSystem> ::
            Configured(context.env, raw, settings) && settings.prefix == prefix && settings.there == there.value &&
            |outcomes| <= |operands| && |states| == |outcomes| + 1 && states[0] == before &&
            states[|outcomes|] == after &&
            (forall k | 0 <= k < |outcomes| ::
               Entered(context, settings, raw, outcomes[..k], operands[k], states[k], states[k + 1], outcomes[k])) &&
            (forall k | 0 <= k < |outcomes| - 1 :: !outcomes[k].stops) &&
            (|outcomes| < |operands| ==> outcomes != [] && outcomes[|outcomes| - 1].stops) &&
            report == Report(Printouts(outcomes), if AnyFailed(outcomes) then 1 else 0)
  }

  // The first of two operands is moved to the second one itself, after a first rename that gave `tried`.
  ghost predicate Onto(
    context: Context, raw: MvCmdRaw, tried: int, file: HostInodeKey, before: FileSystem, after: FileSystem,
    report: Report)
    requires |raw.operands| == 2
  {
    var refusal := BackupRefusal(context.env, raw);
    if refusal != [] then after == before && report == Rejected(refusal, 1)
    else
      exists settings: Settings, source: string, destination: string, outcome: Outcome ::
        Configured(context.env, raw, settings) && settings.prefix == "" && settings.there == "" &&
        Operand(raw, raw.operands[0], source) && Operand(raw, raw.operands[1], destination) &&
        Handled(context, settings, [], source, destination, destination, tried, file, before, after, outcome) &&
        report == Report(outcome.parts, if outcome.failed then 1 else 0)
  }

  // -T: the two operands are the source and the destination.
  ghost predicate OntoDestination(
    context: Context, raw: MvCmdRaw, before: FileSystem, after: FileSystem, report: Report)
    requires |raw.operands| == 2
  {
    var refusal := BackupRefusal(context.env, raw);
    if refusal != [] then after == before && report == Rejected(refusal, 1)
    else
      exists settings: Settings, source: string, destination: string, outcome: Outcome ::
        Configured(context.env, raw, settings) && settings.prefix == "" && settings.there == "" &&
        Operand(raw, raw.operands[0], source) && Operand(raw, raw.operands[1], destination) &&
        Step(context, settings, [], source, destination, destination, before, after, outcome) &&
        report == Report(outcome.parts, if outcome.failed then 1 else 0)
  }

  // Two operands without -t and -T: GNU first renames to a free name, before it strips slashes or looks at
  // the backup options, and only then asks whether the second one is a directory.
  ghost predicate TwoOperands(
    context: Context, raw: MvCmdRaw, before: FileSystem, after: FileSystem, report: Report)
    requires |raw.operands| == 2
  {
    exists tried: int, file: HostInodeKey, renamed: FileSystem ::
      RenamedNew(context, before, raw.operands[0], raw.operands[1], renamed, tried, file) &&
      if tried == 0 then Onto(context, raw, tried, file, renamed, after, report)
      else
        exists err: int ::
          Opened(context, renamed, raw.operands[1], err) &&
          if err == 0 then
            Into(context, raw, raw.operands[1], raw.operands[..1], renamed, after, report)
          else Onto(context, raw, tried, file, renamed, after, report)
  }

  // GNU's checks of the operands, in its order, and its three forms.
  ghost predicate Ran(context: Context, raw: MvCmdRaw, before: FileSystem, after: FileSystem, report: Report)
  {
    var count := |raw.operands|;
    if count == 0 || (count == 1 && raw.targetDirectory.None?) then
      after == before && report == Rejected(MissingOperandText(raw.operands), 1)
    else if raw.noTargetDirectory then
      if raw.targetDirectory.Some? then
        after == before &&
        report == Rejected("mv: cannot combine --target-directory (-t) and --no-target-directory (-T)\n", 1)
      else if count > 2 then
        after == before && report == Rejected(UsageText("extra operand " + Quoted(raw.operands[2])), 1)
      else OntoDestination(context, raw, before, after, report)
    else if raw.targetDirectory.Some? then
      var directory := raw.targetDirectory.value;
      exists err: int ::
        Opened(context, before, directory, err) &&
        if err != 0 then
          after == before && report == Rejected(Cannot("target directory " + Quoted(directory), err), 1)
        else Into(context, raw, directory, raw.operands, before, after, report)
    else if count == 2 then TwoOperands(context, raw, before, after, report)
    else
      var directory := raw.operands[count - 1];
      exists err: int ::
        Opened(context, before, directory, err) &&
        if err != 0 then after == before && report == Rejected(Cannot("target " + Quoted(directory), err), 1)
        else Into(context, raw, directory, raw.operands[..count - 1], before, after, report)
  }

  // The file system effect of the run and what it prints.
  twostate predicate PreparedSpec(raw: MvCmdRaw, io: BenchIO.IO, report: Report)
    reads io.fsRegion, io.dirHandlesRegion
  {
    io.dirHandles() == old(io.dirHandles()) &&
    var context := Context(old(io.now()), old(io.trustedFilesystem()), io.statusObservations(),
                           old(io.trustedNativeFailures()), old(io.dirHandles()), old(io.env()));
    match raw.mode
    case ModeRun => Ran(context, raw, old(io.fs()), io.fs(), report)
    case ModeInvalidUpdate(value) =>
      io.fs() == old(io.fs()) &&
      report == Rejected(CliText.InvalidWordText("mv", "--update", value, UpdateWords()), 1)
    case ModeSecondTarget =>
      io.fs() == old(io.fs()) && report == Rejected("mv: multiple target directories specified\n", 1)
    case ModeHelp => io.fs() == old(io.fs()) && report == Printed(Utf8.Encode(HelpText), 0)
    case ModeVersion => io.fs() == old(io.fs()) && report == Printed(Utf8.Encode(VersionText), 0)
  }

  twostate predicate Spec(raw: MvCmdRaw, io: BenchIO.IO, exit: int)
    reads io.fsRegion, io.dirHandlesRegion, io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  }
}
