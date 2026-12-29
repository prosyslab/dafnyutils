include "CpSchema.dfy"
include "../../../core/CliText.dfy"
include "../../../core/Emission.dfy"
include "../../../core/Sequences.dfy"
include "../../../core/StringEscaping.dfy"
include "../../../core/PathNames.dfy"

// What cp does, after GNU cp.c and copy.c. A run is described by what it did to each source: the file system
// before and after, what it printed, and what it remembers for later sources.
module CpSpec {
  import BenchIO
  import C = IOContract
  import Errno = Errnos
  import CliText
  import Utf8 = Utf8Semantics
  import Quote = StringEscaping
  import Sequences
  import PathNames
  import opened CliTypes
  import opened BenchWorld
  import opened Emission
  import opened CpSchema

  function HelpText(): string
  {
    "Usage: cp [OPTION]... [-T] SOURCE DEST\n"
    + "  or:  cp [OPTION]... SOURCE... DIRECTORY\n"
    + "  or:  cp [OPTION]... -t DIRECTORY SOURCE...\n"
    + "Copy SOURCE to DEST, or multiple SOURCE(s) to DIRECTORY.\n"
    + "\n"
    + "Mandatory arguments to long options are mandatory for short options too.\n"
    + "  -a, --archive\n"
    + "         same as -dR --preserve=all\n"
    + "      --attributes-only\n"
    + "         don't copy the file data, just the attributes\n"
    + "      --backup[=CONTROL]\n"
    + "         make a backup of each existing destination file\n"
    + "  -b\n"
    + "         like --backup but does not accept an argument\n"
    + "      --copy-contents\n"
    + "         copy contents of special files when recursive\n"
    + "  -d\n"
    + "         same as --no-dereference --preserve=links\n"
    + "      --debug\n"
    + "         explain how a file is copied.  Implies -v\n"
    + "  -f, --force\n"
    + "         if an existing destination file cannot be opened, remove it and try\n"
    + "         again (this option is ignored when the -n option is also used)\n"
    + "  -i, --interactive\n"
    + "         prompt before overwrite (overrides a previous -n option)\n"
    + "  -H\n"
    + "         follow command-line symbolic links in SOURCE\n"
    + "  -L, --dereference\n"
    + "         always follow symbolic links in SOURCE\n"
    + "  -P, --no-dereference\n"
    + "         never follow symbolic links in SOURCE\n"
    + "      --keep-directory-symlink\n"
    + "         follow existing symlinks to directories\n"
    + "  -l, --link\n"
    + "         hard link files instead of copying\n"
    + "  -n, --no-clobber\n"
    + "         (deprecated) silently skip existing files.  See also --update\n"
    + "  -p\n"
    + "         same as --preserve=mode,ownership,timestamps\n"
    + "      --preserve[=ATTR_LIST]\n"
    + "         preserve the specified attributes\n"
    + "      --no-preserve=ATTR_LIST\n"
    + "         don't preserve the specified attributes\n"
    + "      --parents\n"
    + "         use full source file name under DIRECTORY\n"
    + "  -R, -r, --recursive\n"
    + "         copy directories recursively\n"
    + "      --reflink[=WHEN]\n"
    + "         control clone/CoW copies. See below\n"
    + "      --remove-destination\n"
    + "         remove each existing destination file before attempting to open it\n"
    + "         (contrast with --force)\n"
    + "      --sparse=WHEN\n"
    + "         control creation of sparse files. See below\n"
    + "      --strip-trailing-slashes\n"
    + "         remove any trailing slashes from each SOURCE argument\n"
    + "  -s, --symbolic-link\n"
    + "         make symbolic links instead of copying\n"
    + "  -S, --suffix=SUFFIX\n"
    + "         override the usual backup suffix\n"
    + "  -t, --target-directory=DIRECTORY\n"
    + "         copy all SOURCE arguments into DIRECTORY\n"
    + "  -T, --no-target-directory\n"
    + "         treat DEST as a normal file\n"
    + "      --update[=UPDATE]\n"
    + "         control which existing files are updated;\n"
    + "         UPDATE={all,none,none-fail,older(default)}\n"
    + "  -u\n"
    + "         equivalent to --update[=older].  See below\n"
    + "  -v, --verbose\n"
    + "         explain what is being done\n"
    + "  -x, --one-file-system\n"
    + "         stay on this file system\n"
    + "  -Z\n"
    + "         set SELinux security context of destination file to default type\n"
    + "      --context[=CTX]\n"
    + "         like -Z, or if CTX is specified then set the\n"
    + "         SELinux or SMACK security context to CTX\n"
    + "      --help\n"
    + "         display this help and exit\n"
    + "      --version\n"
    + "         output version information and exit\n"
    + "\n"
    + "ATTR_LIST is a comma-separated list of attributes. Attributes are 'mode' for\n"
    + "permissions (including any ACL and xattr permissions), 'ownership' for user\n"
    + "and group, 'timestamps' for file timestamps, 'links' for hard links, 'context'\n"
    + "for security context, 'xattr' for extended attributes, and 'all' for all\n"
    + "attributes.\n"
    + "\n"
    + "By default, sparse SOURCE files are detected by a crude heuristic and the\n"
    + "corresponding DEST file is made sparse as well.  That is the behavior\n"
    + "selected by --sparse=auto.  Specify --sparse=always to create a sparse DEST\n"
    + "file whenever the SOURCE file contains a long enough sequence of zero bytes.\n"
    + "Use --sparse=never to inhibit creation of sparse files.\n"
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
    + "By default or with --reflink=auto, cp will try a lightweight copy, where the\n"
    + "data blocks are copied only when modified, falling back to a standard copy\n"
    + "if this is not possible.  With --reflink[=always] cp will fail if CoW is not\n"
    + "supported, while --reflink=never ensures a standard copy is performed.\n"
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
    + "As a special case, cp makes a backup of SOURCE when the force and backup\n"
    + "options are given and SOURCE and DEST are the same name for an existing,\n"
    + "regular file.\n"
    + "\n"
    + "Report bugs to: bug-coreutils@gnu.org\n"
    + "GNU coreutils home page: <https://www.gnu.org/software/coreutils/>\n"
    + "General help using GNU software: <https://www.gnu.org/gethelp/>\n"
    + "Report any translation bugs to <https://translationproject.org/team/>\n"
    + "Full documentation <https://www.gnu.org/software/coreutils/cp>\n"
    + "or available locally via: info '(coreutils) cp invocation'\n"
  }

  function VersionText(): string
  {
    "cp (GNU coreutils) 9.10.13-2cf49\n"
    + "Copyright (C) 2026 Free Software Foundation, Inc.\n"
    + "License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.\n"
    + "This is free software: you are free to change and redistribute it.\n"
    + "There is NO WARRANTY, to the extent permitted by law.\n"
    + "\n"
    + "Written by Torbjorn Granlund, David MacKenzie, and Jim Meyering.\n"
  }

  const OnWriteError := OutputFailure("cp: write error", 1, AtExit)

  // ----- Diagnostics -----

  function Quoted(path: Path): Bytes
  {
    Quote.SpecQuoteAfBytes(Utf8.Encode(path))
  }

  ghost function Reason(err: int): Bytes
  {
    Utf8.Encode(C.CLocaleErrnoTextResult(err))
  }

  // "cp: cannot stat 'x': No such file or directory".
  ghost function Failure(what: Bytes, path: Path, err: int): Bytes
  {
    what + " " + Quoted(path) + ": " + Reason(err) + "\n"
  }

  // The report of gnulib's xcopy_acl and xset_acl, which quote the name as the C locale does.
  ghost function AclFailure(what: Bytes, path: Path, err: int): Bytes
  {
    what + " " + Quote.SpecLocaleQuoteBytes(Utf8.Encode(path)) + ": " + Reason(err) + "\n"
  }

  // "cp: cannot create hard link 'x' to 'y': File exists".
  ghost function LinkFailure(what: Bytes, path: Path, source: Path, err: int): Bytes
  {
    what + " " + Quoted(path) + " to " + Quoted(source) + ": " + Reason(err) + "\n"
  }

  function UsageText(line: Bytes): Bytes
  {
    line + "\n" + CliText.TryHelpText("cp")
  }

  // "'a' -> 'b'", and the name of the backup that was made.
  function CopiedText(source: Path, path: Path, backup: OptionalString): Bytes
  {
    Quoted(source) + " -> " + Quoted(path) +
    (if backup.Some? then " (backup: " + Quoted(backup.value) + ")" else "") + "\n"
  }

  function Removed(path: Path): Bytes
  {
    "removed " + Quoted(path) + "\n"
  }

  // The line of `-v` for a parent directory that was made: the names as they are, without quotes.
  function ParentText(name: string, path: Path): Bytes
  {
    Utf8.Encode(name + " -> " + path + "\n")
  }

  function LinkReplacement(): Bytes
  {
    CliText.NotSupportedText("cp", Utf8.Encode("replacing an existing destination with a link"))
  }

  function ShortenedName(): Bytes
  {
    CliText.NotSupportedText("cp", Utf8.Encode("a backup name that must be shortened"))
  }

  // ----- The settings of a run -----

  // ----- Permission bits -----

  // The owner may read, write and search.
  predicate OwnerFull(mode: bv32)
  {
    mode & 448 == 448
  }

  function WithOwnerFull(mode: bv32): bv32
  {
    mode | 448
  }

  // `mode` has every bit of `bits`.
  predicate Has(mode: bv32, bits: bv32)
  {
    bits & !mode == 0
  }

  function Union(mode: bv32, bits: bv32): bv32
  {
    mode | bits
  }

  function Without(mode: bv32, bits: bv32): bv32
  {
    mode & !bits
  }

  datatype BackupKind = NoBackups | SimpleBackups | NumberedBackups | ExistingBackups

  function BackupWords(): seq<(string, BackupKind)>
  {
    [("none", NoBackups), ("off", NoBackups), ("simple", SimpleBackups), ("never", SimpleBackups),
     ("existing", ExistingBackups), ("nil", ExistingBackups), ("numbered", NumberedBackups), ("t", NumberedBackups)]
  }

  datatype Switch = Unchanged | On | Off

  // Whether a list of attributes names `attribute`. "all" stands for the four that need no security module
  // and no extended attributes.
  predicate Named(attributes: seq<Attribute>, attribute: Attribute)
  {
    attribute in attributes ||
    (attribute in {AttrMode, AttrTimestamps, AttrOwnership, AttrLinks} && AttrAll in attributes)
  }

  function Switches(option: Preservation, attribute: Attribute): Switch
  {
    match option
    case PreserveDefault => if attribute in {AttrMode, AttrTimestamps, AttrOwnership} then On else Unchanged
    case Preserve(attributes) => if Named(attributes, attribute) then On else Unchanged
    case NoPreserve(attributes) => if Named(attributes, attribute) then Off else Unchanged
    case PreserveLinksOnly => if attribute == AttrLinks then On else Unchanged
  }

  // The last option that switches `attribute` turns it on.
  predicate Kept(options: seq<Preservation>, attribute: Attribute)
  {
    exists i | 0 <= i < |options| ::
      Switches(options[i], attribute) == On &&
      forall j | i < j < |options| :: Switches(options[j], attribute) == Unchanged
  }

  // The last list that names the mode is a --no-preserve list. New files then get the default permissions.
  predicate ModeRefused(options: seq<Preservation>)
  {
    exists i | 0 <= i < |options| ::
      options[i].NoPreserve? && Named(options[i].attributes, AttrMode) &&
      forall j | i < j < |options| && (options[j].Preserve? || options[j].NoPreserve?) ::
        !Named(options[j].attributes, AttrMode)
  }

  datatype Settings = Settings(
    dereference: Dereference,      // never DerefUnsaid
    update: Update,
    backup: BackupKind,
    suffix: string,                // of simple backups
    keepMode: bool,
    keepTimes: bool,
    keepOwnership: bool,           // only restricts the permissions of new files; owners are not changed
    keepLinks: bool,
    defaultMode: bool,             // --no-preserve=mode
    strict: bool,                  // a failure to restore permissions of a directory fails the run
    posixly: bool,                 // POSIXLY_CORRECT is set
    several: bool,                 // two or more sources, so that cp remembers sources and destinations
    held: OptionalString)          // the target directory, which cp holds open while it copies into it

  datatype Setup = Refused(report: Report) | Configured(settings: Settings)

  function UpdateOf(raw: CpCmdRaw): Update
  {
    if raw.noClobber then UpdateNone
    else
      match raw.update
      case UpdateNotGiven => UpdateAll
      case UpdateWithoutValue => UpdateOlder
      case UpdateValue(update) => update
  }

  ghost predicate Environment(env: C.Environment, key: string, value: OptionalString)
  {
    exists result: IOResult<string> ::
      C.GetEnvSpec(env, key, result) && value == (if result.Ok? then Some(result.v) else None)
  }

  // The backup kind that `word` or $VERSION_CONTROL asks for, and how GNU names the one it took.
  datatype Control = Control(what: string, word: string)

  ghost predicate BackupControl(env: C.Environment, raw: CpCmdRaw, control: Control)
  {
    if raw.backupControl.Some? && raw.backupControl.value != "" then
      control == Control("backup type", raw.backupControl.value)
    else
      exists value: OptionalString ::
        Environment(env, "VERSION_CONTROL", value) &&
        control == Control("$VERSION_CONTROL", if value.Some? && value.value != "" then value.value else "existing")
  }

  // A suffix is used if it is a file name without a directory part.
  predicate SimpleSuffix(suffix: string)
  {
    suffix != "" && suffix[0] != '/' &&
    forall i | 0 <= i < |suffix| - 1 :: suffix[i] == '/' ==> suffix[i + 1] == '/'
  }

  ghost predicate Suffix(env: C.Environment, raw: CpCmdRaw, suffix: string)
  {
    exists variable: OptionalString ::
      Environment(env, "SIMPLE_BACKUP_SUFFIX", variable) &&
      var given := if raw.suffix.Some? then raw.suffix else variable;
      suffix == if given.Some? && SimpleSuffix(given.value) then given.value else "~"
  }

  // The checks that GNU makes after it has read the options, in its order.
  ghost predicate Configure(env: C.Environment, raw: CpCmdRaw, setup: Setup)
  {
    hide *;
    var update := UpdateOf(raw);
    if raw.link && raw.symbolicLink then
      setup == Refused(Rejected(UsageText(Utf8.Encode("cp: cannot make both hard and symbolic links")), 1))
    else if raw.backup && (update == UpdateNone || update == UpdateNoneFail) then
      setup == Refused(Rejected(UsageText(
                                  Utf8.Encode("cp: --backup is mutually exclusive with -n or --update=none-fail")), 1))
    else
      exists control: Control ::
        BackupControl(env, raw, control) &&
        var word := CliText.MatchWord(control.word, BackupWords());
        if raw.backup && !word.WordMatched? then
          setup == Refused(Rejected(CliText.InvalidWordText("cp", control.what, control.word, BackupWords()), 1))
        else if Kept(raw.preservations, AttrContext) then
          setup == Refused(Rejected(
                             Utf8.Encode(
                               "cp: cannot preserve security context without an SELinux-enabled kernel\n"), 1))
        else if Kept(raw.preservations, AttrXattr) then
          setup == Refused(Rejected(
                             Utf8.Encode(
                               "cp: cannot preserve extended attributes, cp is built without xattr support\n"), 1))
        else
          exists suffix: string, posixly: OptionalString ::
            Suffix(env, raw, suffix) && Environment(env, "POSIXLY_CORRECT", posixly) &&
            setup == Configured(Settings(
                                  if raw.dereference != DerefUnsaid then raw.dereference
                                  else if raw.recursive && !raw.link then DerefNever
                                  else DerefAlways,
                                  update,
                                  if raw.backup && word.WordMatched? then word.meaning else NoBackups,
                                  suffix,
                                  Kept(raw.preservations, AttrMode),
                                  Kept(raw.preservations, AttrTimestamps),
                                  Kept(raw.preservations, AttrOwnership),
                                  Kept(raw.preservations, AttrLinks),
                                  ModeRefused(raw.preservations),
                                  exists i | 0 <= i < |raw.preservations| ::
                                    raw.preservations[i].PreserveDefault? || raw.preservations[i].Preserve?,
                                  posixly.Some?,
                                  false,
                                  None))
  }

  // ----- Parts of a path, as gnulib takes them -----

  // The length of path[..n] without the slashes at its end.
  function TrimmedLength(path: string, n: nat): (length: nat)
    requires n <= |path|
    ensures length <= n
    decreases n
  {
    if n == 0 || path[n - 1] != '/' then n else TrimmedLength(path, n - 1)
  }

  // Where the name that ends at `n` starts.
  function NameStart(path: string, n: nat): (start: nat)
    requires n <= |path|
    ensures start <= n
    decreases n
  {
    if n == 0 || path[n - 1] == '/' then n else NameStart(path, n - 1)
  }

  // The last name without the slashes after it; empty for a path that is all slashes.
  function BaseName(path: string): string
  {
    var end := TrimmedLength(path, |path|);
    path[NameStart(path, end)..end]
  }

  // The last name with the slashes after it (last_component).
  function LastPart(path: string): string
  {
    var end := TrimmedLength(path, |path|);
    if end == 0 then "" else path[NameStart(path, end)..]
  }

  // dir_name, as dirname prints it.
  function DirName(path: string): string
  {
    var end := TrimmedLength(path, |path|);
    if end == 0 then (if path == "" then "." else "/")
    else
      var start := NameStart(path, end);
      var parent := TrimmedLength(path, start);
      if start == 0 then "." else if parent == 0 then "/" else path[..parent]
  }

  // The path without the slashes at its end; "/" for a path that is all slashes.
  function Stripped(path: string): string
  {
    var end := TrimmedLength(path, |path|);
    if end > 0 then path[..end] else if path == "" then "" else "/"
  }

  predicate Rooted(path: string)
  {
    |path| > 0 && path[0] == '/'
  }

  // file_name_concat: the directory, a slash if one is missing, and the name.
  function Concat(directory: string, name: string): string
  {
    var end := TrimmedLength(directory, |directory|);
    if end == 0 then directory + (if Rooted(name) then "." else "") + name
    else directory[..end] + (if Rooted(name) then "" else "/") + name
  }

  // ----- Observations -----

  // What the run observes besides the file system, which every step changes.
  datatype Observed = Observed(ghost now: int, ghost umask: bv32, ghost credentials: ProcessCredentials,
                               ghost trusted: C.ValidFilesystemObservations,
                               ghost streams: TrustedStreamRequest -> TrustedStreamResult, ghost input: InputState,
                               ghost failures: C.ValidNativeFailureObservations,
                               ghost statuses: StatusTimeObservations, ghost handles: map<int, DirHandleState>)

  datatype Lookup = Found(status: FileStatus) | Unfound(err: int)

  ghost predicate Looked(context: Observed, fs: FileSystem, path: Path, follow: bool, result: Lookup)
  {
    exists ordinal: nat ::
      match C.ObservedNativeStatusResultFields(context.statuses, context.failures, ordinal, fs, path, follow)
      case Ok(status) => result == Found(status)
      case Err(error) => result == Unfound(C.IOErrorErrno(error))
  }

  predicate IsDirectory(status: FileStatus)
  {
    status.kind == DirectoryKind
  }

  predicate IsSymlink(status: FileStatus)
  {
    status.kind == SymlinkKind
  }

  // An entry of a directory, as reading it gives it.
  datatype Entry = Entry(name: string, inode: int)

  ghost predicate Gave(
    context: Observed, fs: FileSystem, handle: int, before: map<int, DirHandleState>, entry: Entry,
    after: map<int, DirHandleState>)
  {
    exists kind: DirectoryEntryKind ::
      C.ReadDirSpec(fs, before, context.failures, after, handle, true, entry.name, kind, 0) &&
      C.ReadDirInodeFields(fs, before, handle, entry.name, true, entry.inode)
  }

  // The entries that reading the directory `path` gives until it ends or fails with `err`, and `closeErr` of closing
  // it. `openable` says that the directory could be opened at all.
  ghost predicate Listed(
    context: Observed, fs: FileSystem, path: Path, entries: seq<Entry>, openable: bool, err: int, closeErr: int)
  {
    exists first: map<int, DirHandleState>, succeeded: bool, handle: int, openError: int ::
      C.OpenDirSpec(fs, context.handles, context.failures, first, path, false, succeeded, handle, openError) &&
      openable == succeeded &&
      if !succeeded then entries == [] && err == openError && err != 0 && closeErr == 0
      else
        exists states: seq<map<int, DirHandleState>> ::
          |states| == |entries| + 1 && states[0] == first &&
          (forall k | 0 <= k < |entries| :: Gave(context, fs, handle, states[k], entries[k], states[k + 1])) &&
          exists last: map<int, DirHandleState>, kind: DirectoryEntryKind, closed: bool ::
            C.ReadDirSpec(fs, states[|entries|], context.failures, last, handle, false, "", kind, err) &&
            C.CloseDirSpec(last, context.failures, context.handles, handle, closed, closeErr)
  }

  // GNU takes the entries of a directory in the order of their inode numbers.
  ghost predicate InodeOrder(listed: seq<Entry>, ordered: seq<Entry>)
  {
    multiset(ordered) == multiset(listed) &&
    forall i, j | 0 <= i < j < |ordered| :: ordered[i].inode <= ordered[j].inode
  }

  // ----- What cp remembers -----

  datatype Remembered = Remembered(path: Path, key: HostInodeKey)

  datatype Memory = Memory(
    copies: map<HostInodeKey, Path>,   // where the file of an identity was copied
    made: seq<Remembered>,             // the destinations of the operands
    sources: seq<Remembered>)          // the operands that were looked at

  // cp names an entry of the target directory relative to the open directory, so that a symbolic link that
  // names this directory is followed when cp asks for the directory of such an entry.
  predicate HeldEntry(settings: Settings, path: Path)
  {
    settings.held.Some? && path == Concat(settings.held.value, BaseName(path))
  }

  // Two names are the same directory entry: the same last name in the same directory (gnulib same_name).
  ghost predicate SameName(
    context: Observed, fs: FileSystem, a: Path, aHeld: bool, b: Path, bHeld: bool, same: bool)
  {
    if BaseName(a) != BaseName(b) then !same
    else
      exists first: Lookup, second: Lookup ::
        Looked(context, fs, DirName(a), aHeld, first) && Looked(context, fs, DirName(b), bHeld, second) &&
        same == (first.Found? && second.Found? && first.status.hostKey == second.status.hostKey)
  }

  // Whether `entries` hold the file `key` under the same name as `path`.
  ghost predicate Seen(
    context: Observed, fs: FileSystem, entries: seq<Remembered>, path: Path, key: HostInodeKey, seen: bool)
  {
    if seen then
      exists i | 0 <= i < |entries| ::
        entries[i].key == key && SameName(context, fs, entries[i].path, false, path, false, true)
    else
      forall i | 0 <= i < |entries| && entries[i].key == key ::
        SameName(context, fs, entries[i].path, false, path, false, false)
  }

  function WithCopy(memory: Memory, key: HostInodeKey, path: Path): Memory
  {
    if key in memory.copies then memory else memory.(copies := memory.copies[key := path])
  }

  function WithoutCopy(memory: Memory, key: HostInodeKey): Memory
  {
    memory.(copies := memory.copies - {key})
  }

  // ----- One copy -----

  // cp gives up below this depth. The path of a source there is longer than the system accepts.
  const DepthLimit: nat := 4096

  // One source and its destination.
  datatype Job = Job(
    src: Path,
    dst: Path,
    vacant: bool,                    // the directory of dst was just made, so that GNU takes dst to be missing
    unopened: bool,                  // dst is the second operand, and there was nothing to open as a directory
    ancestors: seq<HostInodeKey>,   // the source directories above src; empty for an operand
    covered: bool,                  // a directory above dst was made for this operand
    topSrc: Path,
    topDst: Path)

  // What a copy did: the file system and the memory after it, what it printed, whether it succeeded, whether it
  // found that it copies a directory into itself, and the copies of the entries of a source directory.
  datatype Visit = Visit(
    after: FileSystem, memory: Memory, parts: seq<Part>, ok: bool, intoSelf: bool, children: seq<Visit>)

  // Whether cp follows a symbolic link that is the source.
  predicate Follows(settings: Settings, job: Job)
  {
    settings.dereference == DerefAlways || (settings.dereference == DerefCommandLine && job.ancestors == [])
  }

  // Without -r, or with --copy-contents, a special file is read like a regular one.
  predicate ReadsContents(raw: CpCmdRaw)
  {
    !raw.recursive || raw.copyContents
  }

  // GNU would make a FIFO, a device or a socket, which the benchmark leaves out.
  predicate NeedsNode(raw: CpCmdRaw, source: FileStatus)
  {
    source.kind in {FifoKind, CharacterDeviceKind, BlockDeviceKind, SocketKind} &&
    !ReadsContents(raw) && !raw.link && !raw.symbolicLink
  }

  // The destination as GNU finds it. Looping: -f, and following the destination ends in a loop of links.
  datatype Destination = Absent | Present(status: FileStatus) | Looping | Unreadable(err: int)

  // GNU looks at the destination itself, not at what a symbolic link there leads to.
  predicate FollowsDestination(settings: Settings, raw: CpCmdRaw, source: FileStatus)
  {
    !LooksAtLink(settings, raw, source)
  }

  predicate LooksAtLink(settings: Settings, raw: CpCmdRaw, source: FileStatus)
  {
    (source.kind != RegularKind &&
     (!ReadsContents(raw) || (IsDirectory(source) && !raw.keepDirectorySymlink) || IsSymlink(source))) ||
    raw.symbolicLink || raw.link || settings.backup != NoBackups || raw.removeDestination
  }

  ghost predicate Destined(
    context: Observed, settings: Settings, raw: CpCmdRaw, job: Job, fs: FileSystem, source: FileStatus,
    destination: Destination)
  {
    // cp.c's hint for a second operand that did not exist is used only where GNU would follow dst.
    if job.vacant || (job.unopened && !LooksAtLink(settings, raw, source)) then destination == Absent
    else
      exists result: Lookup ::
        Looked(context, fs, job.dst, FollowsDestination(settings, raw, source), result) &&
        destination ==
        match result
        case Found(status) => Present(status)
        case Unfound(err) =>
          if err == Errno.ENOENT then Absent
          else if err == Errno.ELOOP && FollowsDestination(settings, raw, source) && raw.force then Looping
          else Unreadable(err)
  }

  // ----- An existing destination -----

  // Whether GNU may copy onto a destination that may be the source itself (same_file_ok).
  datatype Verdict = Proceed | Nothing | SameFile

  // The file that `path`, which has the status `status`, leads to.
  ghost predicate Referent(context: Observed, fs: FileSystem, path: Path, status: FileStatus, referent: Lookup)
  {
    if IsSymlink(status) then Looked(context, fs, path, true, referent) else referent == Found(status)
  }

  // The last checks of same_file_ok, on the two names as they are (not followed).
  ghost predicate Judged(
    context: Observed, settings: Settings, raw: CpCmdRaw, job: Job, fs: FileSystem,
    source: FileStatus, target: FileStatus, sameLink: bool, verdict: Verdict)
  {
    if settings.backup != NoBackups then
      if !sameLink then
        verdict == if Follows(settings, job) && IsSymlink(source) && !IsSymlink(target) then SameFile else Proceed
      else
        exists same: bool ::
          SameName(context, fs, job.src, false, job.dst, HeldEntry(settings, job.dst), same) &&
          verdict == if same then SameFile else Proceed
    else if raw.removeDestination && IsSymlink(target) then verdict == Proceed
    else
      exists same: bool ::
        SameName(context, fs, job.src, false, job.dst, HeldEntry(settings, job.dst), same) &&
        if raw.removeDestination && sameLink && target.linkCount > 1 && !same then verdict == Proceed
        else if !IsSymlink(source) && !IsSymlink(target) && source.hostKey != target.hostKey then verdict == Proceed
        else if raw.symbolicLink && IsSymlink(target) then verdict == Proceed
        else if Follows(settings, job) then verdict == SameFile
        else
          exists first: Lookup, second: Lookup ::
            Referent(context, fs, job.src, source, first) && Referent(context, fs, job.dst, target, second) &&
            verdict ==
            if first.Unfound? || second.Unfound? || first.status.hostKey != second.status.hostKey then Proceed
            else if raw.link then (if IsSymlink(target) then Proceed else Nothing)
            else SameFile
  }

  ghost predicate SameFileCheck(
    context: Observed, settings: Settings, raw: CpCmdRaw, job: Job, fs: FileSystem,
    source: FileStatus, target: FileStatus, verdict: Verdict)
  {
    var same := source.hostKey == target.hostKey;
    if same && raw.link then verdict == Nothing
    else if !Follows(settings, job) then
      if IsSymlink(source) && IsSymlink(target) then
        exists names: bool ::
          SameName(context, fs, job.src, false, job.dst, HeldEntry(settings, job.dst), names) &&
          verdict ==
          if names then SameFile else if settings.backup != NoBackups || !same then Proceed else Nothing
      else Judged(context, settings, raw, job, fs, source, target, same, verdict)
    else if !same then verdict == Proceed
    else
      exists first: Lookup, second: Lookup ::
        Looked(context, fs, job.dst, false, first) && Looked(context, fs, job.src, false, second) &&
        if first.Unfound? || second.Unfound? then verdict == Proceed
        else if IsSymlink(second.status) && IsSymlink(first.status) && raw.removeDestination then verdict == Proceed
        else
          Judged(context, settings, raw, job, fs, second.status, first.status,
                 second.status.hostKey == first.status.hostKey, verdict)
  }

  // The destination is not older than the source.
  predicate NotOlder(target: FileStatus, source: FileStatus)
  {
    target.times.mtimeSec > source.times.mtimeSec ||
    (target.times.mtimeSec == source.times.mtimeSec && target.times.mtimeNsec >= source.times.mtimeNsec)
  }

  // ----- Backups -----

  ghost predicate NumberedName(base: string, name: string, version: nat)
  {
    version >= 1 && name == PathNames.NumberedBackupPath(base, version)
  }

  // The highest numbered backup of `base` among the entries, 0 if there is none.
  ghost predicate HighestBackup(base: string, entries: seq<Entry>, highest: nat)
  {
    (highest == 0 || exists i | 0 <= i < |entries| :: NumberedName(base, entries[i].name, highest)) &&
    forall i, version: nat | 0 <= i < |entries| && NumberedName(base, entries[i].name, version) :: version <= highest
  }

  // The name for a backup. `exclusive` says that GNU moves a file there only if nothing has that name, as it does with
  // a numbered name. GNU has no name without memory for the listing, and cuts a name short that may be too long.
  // cp has none either where a name that is not valid UTF-8 ends the listing: the numbers behind it stay unknown.
  datatype BackupChoice = Chosen(name: Path, exclusive: bool) | OutOfMemory | PartlyListed | Shortened

  // All digits of `n` are 9, so that the next number has one more digit.
  predicate AllNines(n: nat)
  {
    n % 10 == 9 && (n < 10 || AllNines(n / 10))
  }

  // The name that the backup of `path` gets. Where the directory cannot be listed for a reason of the file system, the
  // numbers that were read count.
  // GNU compares the length of the new name with the limit of the file system, 255 bytes on Linux, only where it
  // found no numbered name of the same length; it then keeps at most 254 bytes. A simple backup of its own is not
  // compared.
  ghost predicate BackupName(
    context: Observed, kind: BackupKind, suffix: string, fs: FileSystem, path: Path, choice: BackupChoice)
    requires kind != NoBackups
  {
    if kind == SimpleBackups then choice == Chosen(path + suffix, false)
    else
      exists entries: seq<Entry>, openable: bool, err: int, closeErr: int, highest: nat ::
        Listed(context, fs, DirName(path), entries, openable, err, closeErr) &&
        HighestBackup(BaseName(path), entries, highest) &&
        var simple := kind == ExistingBackups && highest == 0;
        var name := if simple then path + suffix else PathNames.NumberedBackupPath(path, highest + 1);
        choice ==
        if !openable && err == Errno.ENOMEM then OutOfMemory
        else if err == Errno.EILSEQ then PartlyListed
        else if (highest == 0 || AllNines(highest)) && |Utf8.Encode(BaseName(name))| > 254 then Shortened
        else Chosen(name, !simple)
  }

  // The source is the simple backup of the destination, which the backup would destroy.
  ghost predicate SourceIsBackup(
    context: Observed, settings: Settings, job: Job, fs: FileSystem, source: FileStatus, holds: bool)
  {
    if settings.backup == NumberedBackups || LastPart(job.src) != LastPart(job.dst) + settings.suffix then !holds
    else
      exists result: Lookup ::
        Looked(context, fs, job.dst + settings.suffix, true, result) &&
        holds == (result.Found? && result.status.hostKey == source.hostKey)
  }

  // ----- Before the copy -----

  // Either cp is done with this source, or the way is free: the destination is `vacant` if cp now takes it to be
  // missing, and `backup` is where the old destination went.
  datatype Readiness =
    | Stopped(after: FileSystem, memory: Memory, parts: seq<Part>, ok: bool)
    | Ready(after: FileSystem, vacant: bool, backup: OptionalString, parts: seq<Part>)

  // The destination becomes another name of the copy at `path`. Where another file is in the way, GNU replaces it
  // through a temporary name, which the benchmark leaves out. A destination that is such a name already stays as it
  // is, which GNU reports as removing it.
  ghost predicate Aliased(
    context: Observed, settings: Settings, raw: CpCmdRaw, job: Job, fs: FileSystem, path: Path, after: FileSystem,
    parts: seq<Part>, ok: bool)
  {
    hide *;
    exists made: bool, err: int ::
      C.CreateHardLinkSpec(fs, context.now, context.trusted, after, path, job.dst, made, err,
                           Follows(settings, job)) &&
      if made then ok && parts == []
      else if err != Errno.EEXIST then
        !ok && parts == [Diag(LinkFailure("cp: cannot create hard link", job.dst, path, err))]
      else
        exists there: bool ::
          NamesCopy(context, after, path, Follows(settings, job), job.dst, there) &&
          ok == there &&
          parts == if !there then [Diag(LinkReplacement())]
          else if raw.verbose then [Out(Removed(job.dst))]
          else []
  }

  // `name` itself is the file that `path` leads to, through a symbolic link if the link call follows it.
  ghost predicate NamesCopy(
    context: Observed, fs: FileSystem, path: Path, follow: bool, name: Path, there: bool)
  {
    exists copy: Lookup, present: Lookup ::
      Looked(context, fs, path, follow, copy) && Looked(context, fs, name, false, present) &&
      there == (copy.Found? && present.Found? && copy.status.hostKey == present.status.hostKey)
  }

  // --update=older leaves a destination that is not older. It still remembers where the source went, and links
  // the destination to an earlier copy of the source.
  ghost predicate LeftNewer(
    context: Observed, settings: Settings, raw: CpCmdRaw, job: Job, fs: FileSystem, memory: Memory,
    source: FileStatus, ready: Readiness)
  {
    if source.hostKey !in memory.copies then
      ready == Stopped(fs, WithCopy(memory, source.hostKey, job.dst), [], true)
    else
      exists after: FileSystem, parts: seq<Part>, ok: bool ::
        Aliased(context, settings, raw, job, fs, memory.copies[source.hostKey], after, parts, ok) &&
        ready == Stopped(after, memory, parts, ok)
  }

  // The old destination is moved to the backup name. A name that has to be new and is taken is reported, where
  // GNU asks for another name without end.
  ghost predicate BackedUp(
    context: Observed, settings: Settings, job: Job, fs: FileSystem, memory: Memory, ready: Readiness)
    requires settings.backup != NoBackups
  {
    hide *;
    exists choice: BackupChoice ::
      BackupName(context, settings.backup, settings.suffix, fs, job.dst, choice) &&
      if choice.OutOfMemory? then
        ready == Stopped(fs, memory, [Diag(Failure("cp: cannot backup", job.dst, Errno.ENOMEM))], false)
      else if choice.PartlyListed? then
        ready == Stopped(fs, memory, [Diag(Failure("cp: cannot backup", job.dst, Errno.EILSEQ))], false)
      else if choice.Shortened? then ready == Stopped(fs, memory, [Diag(ShortenedName())], false)
      else if !choice.exclusive then Moved(context, job, fs, memory, choice.name, ready)
      else
        exists present: Lookup ::
          Looked(context, fs, choice.name, false, present) &&
          if present.Unfound? && (present.err == Errno.ENOENT || present.err == Errno.ENAMETOOLONG) then
            Moved(context, job, fs, memory, choice.name, ready)
          else
            ready == Stopped(fs, memory,
                             [Diag(Failure("cp: cannot backup", job.dst,
                                           if present.Found? then Errno.EEXIST else present.err))], false)
  }

  // The rename of the destination to `name`.
  ghost predicate Moved(
    context: Observed, job: Job, fs: FileSystem, memory: Memory, name: Path, ready: Readiness)
  {
    hide *;
    exists after: FileSystem, ok: bool, err: int ::
      C.RenamePathSpec(fs, context.now, context.failures, after, job.dst, name, ok, err) &&
      ready ==
      if ok then Ready(after, true, Some(name), [])
      else if err == Errno.ENOENT then Ready(after, true, None, [])
      else Stopped(after, memory, [Diag(Failure("cp: cannot backup", job.dst, err))], false)
  }

  // The destination is removed before the copy.
  ghost predicate Unlinked(
    context: Observed, raw: CpCmdRaw, job: Job, fs: FileSystem, memory: Memory, ready: Readiness)
  {
    hide *;
    exists after: FileSystem, ok: bool, err: int ::
      C.UnlinkPathSpec(fs, context.now, context.trusted, after, job.dst, ok, err) &&
      ready ==
      if !ok && err != Errno.ENOENT then
        Stopped(after, memory, [Diag(Failure("cp: cannot remove", job.dst, err))], false)
      else Ready(after, true, None, if raw.verbose then [Out(Removed(job.dst))] else [])
  }

  // The destination is overwritten, moved aside or removed.
  ghost predicate Cleared(
    context: Observed, settings: Settings, raw: CpCmdRaw, job: Job, fs: FileSystem, memory: Memory,
    source: FileStatus, target: FileStatus, ready: Readiness)
  {
    hide *;
    if NeedsNode(raw, source) then
      ready == Stopped(fs, memory, [Diag(SpecialText(job.src))], false)
    else if settings.backup != NoBackups && BaseName(job.src) != "." && BaseName(job.src) != ".." &&
            !IsDirectory(target) then
      exists holds: bool ::
        SourceIsBackup(context, settings, job, fs, source, holds) &&
        if holds then
          ready == Stopped(fs, memory,
                           [Diag("cp: backing up " + Quoted(job.dst) + " might destroy source;  " +
                                 Quoted(job.src) + " not copied\n")], false)
        else BackedUp(context, settings, job, fs, memory, ready)
    else if !IsDirectory(target) &&
            (raw.removeDestination ||
             (!raw.attributesOnly &&
              ((settings.keepLinks && target.linkCount > 1) ||
               (!Follows(settings, job) && source.kind != RegularKind)))) then
      Unlinked(context, raw, job, fs, memory, ready)
    else ready == Ready(fs, false, None, [])
  }

  function SpecialText(path: Path): Bytes
  {
    CliText.NotSupportedText("cp", "copying the special file " + Quoted(path))
  }

  // The destination is what cp made for an earlier operand.
  ghost predicate JustCreated(
    context: Observed, settings: Settings, job: Job, fs: FileSystem, memory: Memory, target: FileStatus, seen: bool)
  {
    if !IsDirectory(target) && job.ancestors == [] && settings.backup != NumberedBackups && settings.several then
      Seen(context, fs, memory.made, job.dst, target.hostKey, seen)
    else !seen
  }

  // The refusals for a destination that exists, after the same-file check.
  ghost predicate Overwritten(
    context: Observed, settings: Settings, raw: CpCmdRaw, job: Job, fs: FileSystem, memory: Memory,
    source: FileStatus, target: FileStatus, ready: Readiness)
  {
    hide *;
    if IsDirectory(source) != IsDirectory(target) && settings.backup == NoBackups then
      ready ==
      Stopped(fs, memory,
              [Diag(if IsDirectory(source) then
                      "cp: cannot overwrite non-directory " + Quoted(job.dst) + " with directory " +
                      Quoted(job.src) + "\n"
                    else
                      "cp: cannot overwrite directory " + Quoted(job.dst) + " with non-directory " +
                      Quoted(job.src) + "\n")], false)
    else
      exists seen: bool ::
        JustCreated(context, settings, job, fs, memory, target, seen) &&
        if seen then
          ready == Stopped(fs, memory,
                           [Diag("cp: will not overwrite just-created " + Quoted(job.dst) + " with " +
                                 Quoted(job.src) + "\n")], false)
        else Cleared(context, settings, raw, job, fs, memory, source, target, ready)
  }

  // Whether an existing destination is replaced at all.
  predicate Overwrites(settings: Settings)
  {
    settings.update != UpdateNone && settings.update != UpdateNoneFail
  }

  // GNU looks for a copy onto the source itself only if it would overwrite.
  ghost predicate Checked(
    context: Observed, settings: Settings, raw: CpCmdRaw, job: Job, fs: FileSystem,
    source: FileStatus, target: FileStatus, verdict: Verdict)
  {
    if Overwrites(settings) then SameFileCheck(context, settings, raw, job, fs, source, target, verdict)
    else verdict == Proceed
  }

  ghost predicate Prepared(
    context: Observed, settings: Settings, raw: CpCmdRaw, job: Job, fs: FileSystem, memory: Memory,
    source: FileStatus, destination: Destination, ready: Readiness)
    requires !destination.Unreadable?
  {
    hide *;
    match destination
    case Absent =>
      ready == if NeedsNode(raw, source) then Stopped(fs, memory, [Diag(SpecialText(job.src))], false)
      else Ready(fs, true, None, [])
    case Looping =>
      ready == Ready(fs, false, None, [])
    case Present(target) =>
      var overwrites := Overwrites(settings);
      exists verdict: Verdict ::
        Checked(context, settings, raw, job, fs, source, target, verdict) &&
        if verdict == SameFile then
          ready == Stopped(fs, memory,
                           [Diag("cp: " + Quoted(job.src) + " and " + Quoted(job.dst) + " are the same file\n")],
                           false)
        else if settings.update == UpdateOlder && !IsDirectory(source) && NotOlder(target, source) then
          LeftNewer(context, settings, raw, job, fs, memory, source, ready)
        else if !IsDirectory(source) && !overwrites then
          ready == if settings.update == UpdateNone then Stopped(fs, memory, [], true)
          else Stopped(fs, memory, [Diag("cp: not replacing " + Quoted(job.dst) + "\n")], false)
        else if verdict == Nothing then ready == Stopped(fs, memory, [], true)
        else Overwritten(context, settings, raw, job, fs, memory, source, target, ready)
  }

  // ----- Failures after the way was free -----

  // A failed copy gives the destination its backup back.
  ghost predicate Undone(
    context: Observed, raw: CpCmdRaw, job: Job, fs: FileSystem, memory: Memory, backup: OptionalString,
    parts: seq<Part>, intoSelf: bool, visit: Visit)
  {
    hide *;
    if backup.None? then visit == Visit(fs, memory, parts, false, intoSelf, [])
    else
      exists after: FileSystem, ok: bool, err: int ::
        C.RenamePathSpec(fs, context.now, context.failures, after, backup.value, job.dst, ok, err) &&
        visit == Visit(after, memory,
                       parts +
                       (if !ok then [Diag(Failure("cp: cannot un-backup", job.dst, err))]
                        else if raw.verbose then
                          [Out(Quoted(backup.value) + " -> " + Quoted(job.dst) + " (unbackup)\n")]
                        else []), false, intoSelf, [])
  }

  // ----- Making the copy -----

  // What one step did and printed, and whether it succeeded.
  datatype Step = Step(after: FileSystem, parts: seq<Part>, ok: bool)

  // The source file is opened and, unless only attributes are copied, read.
  ghost predicate SourceRead(
    context: Observed, fs: FileSystem, path: Path, contents: bool, data: Bytes, err: int, stage: FileReadStage)
  {
    exists moment: nat ::
      var input := context.input.(moment := moment);
      if contents then C.ReadFileSpec(fs, input, context.streams, path, data, err, stage)
      else C.OpenReadFileSpec(fs, input, context.streams, path, data, err, stage)
  }

  ghost function WriteText(path: Path, err: int, stage: FileWriteStage): Bytes
  {
    match stage
    case WriteOpenFailed =>
      // open says EISDIR for a name that ends in a slash and does not exist; GNU then says ENOTDIR.
      Failure("cp: cannot create regular file", path,
              if err == Errno.EISDIR && |path| > 0 && path[|path| - 1] == '/' then Errno.ENOTDIR else err)
    case WriteFailed => Failure("cp: error writing", path, err)
    case WriteCloseFailed => Failure("cp: failed to close", path, err)
    case WriteSucceeded => []
  }

  // One write of `data`: over the file that is there, or appending nothing for --attributes-only.
  ghost predicate Wrote(
    context: Observed, raw: CpCmdRaw, fs: FileSystem, path: Path, data: Bytes, createMode: bv32,
    after: FileSystem, ok: bool, err: int, stage: FileWriteStage)
  {
    exists committed: nat ::
      if raw.attributesOnly then
        C.AppendFileSpec(fs, context.umask, context.now, context.credentials, context.trusted, after, path, [],
                         ok, err, committed, stage)
      else
        C.WriteFileSpec(fs, context.umask, context.now, context.credentials, context.trusted, after, path, data,
                        ok, err, committed, stage, createMode)
  }

  // A new destination file. GNU creates it with O_EXCL, so that a file or a link that is there is an error;
  // with POSIXLY_CORRECT it writes through a dangling link.
  ghost predicate Created(
    context: Observed, settings: Settings, raw: CpCmdRaw, job: Job, fs: FileSystem, data: Bytes,
    createMode: bv32, step: Step)
  {
    hide *;
    exists present: Lookup ::
      Looked(context, fs, job.dst, false, present) &&
      if present.Found? && IsSymlink(present.status) && !settings.posixly then
        step == Step(fs, [Diag("cp: not writing through dangling symlink " + Quoted(job.dst) + "\n")], false)
      else if present.Found? && !IsSymlink(present.status) then
        step == Step(fs, [Diag(Failure("cp: cannot create regular file", job.dst, Errno.EEXIST))], false)
      else if present.Unfound? && present.err != Errno.ENOENT then
        step == Step(fs, [Diag(Failure("cp: cannot create regular file", job.dst, present.err))], false)
      else
        exists ok: bool, err: int, stage: FileWriteStage, committed: nat ::
          C.WriteFileSpec(fs, context.umask, context.now, context.credentials, context.trusted, step.after,
                          job.dst, data, ok, err, committed, stage, createMode) &&
          step.ok == ok && step.parts == if ok then [] else [Diag(WriteText(job.dst, err, stage))]
  }

  // The destination file gets the data. With -f, a file that cannot be opened is removed and made anew.
  // `made` says whether the file is now a new one.
  ghost predicate Stored(
    context: Observed, settings: Settings, raw: CpCmdRaw, job: Job, fs: FileSystem, vacant: bool, data: Bytes,
    createMode: bv32, step: Step, made: bool)
  {
    hide *;
    if vacant then made && Created(context, settings, raw, job, fs, data, createMode, step)
    else
      exists after: FileSystem, ok: bool, err: int, stage: FileWriteStage ::
        Wrote(context, raw, fs, job.dst, data, createMode, after, ok, err, stage) &&
        if stage == WriteOpenFailed && err != Errno.ENOENT && raw.force then
          made &&
          exists unlinked: FileSystem, removed: bool, unlinkError: int ::
            C.UnlinkPathSpec(after, context.now, context.trusted, unlinked, job.dst, removed, unlinkError) &&
            if !removed && unlinkError != Errno.ENOENT then
              step == Step(unlinked, [Diag(Failure("cp: cannot remove", job.dst, unlinkError))], false)
            else
              exists rest: Step ::
                Created(context, settings, raw, job, unlinked, data, createMode, rest) &&
                step == rest.(parts :=
                (if removed && raw.verbose then [Out(Removed(job.dst))] else []) + rest.parts)
        else
          !made && step == Step(after, if ok then [] else [Diag(WriteText(job.dst, err, stage))], ok)
  }

  // --preserve=timestamps: the destination gets the times of the source.
  ghost predicate Timed(
    context: Observed, settings: Settings, fs: FileSystem, path: Path, follow: bool, source: FileStatus,
    what: Bytes, step: Step)
  {
    if !settings.keepTimes then step == Step(fs, [], true)
    else
      exists err: int ::
        C.SetFileTimesSpec(fs, context.now, context.trusted, step.after, path, follow, source.times.atimeSec,
                           source.times.atimeNsec, source.times.mtimeSec, source.times.mtimeNsec, step.ok, err) &&
        step.parts == if step.ok then [] else [Diag(Failure(what, path, err))]
  }

  // The permissions of `path` are set. `gnulib` says that GNU sets them through gnulib, whose report quotes the name
  // as the C locale does, and not as the shell does.
  ghost predicate ModeSet(
    context: Observed, fs: FileSystem, path: Path, mode: bv32, what: Bytes, gnulib: bool, step: Step)
  {
    exists err: int ::
      C.SetFileModeSpec(fs, context.now, context.failures, step.after, path, true, mode, step.ok, err) &&
      step.parts ==
      if step.ok then []
      else if gnulib then [Diag(AclFailure(what, path, err))]
      else [Diag(Failure(what, path, err))]
  }

  // Permissions that the group and others do not get before the copy is complete.
  function Withheld(settings: Settings, source: FileStatus): bv32
  {
    source.mode & (if settings.keepOwnership then 63 else if IsDirectory(source) then 18 else 0)
  }

  // The permissions that a copy with the status `copy` gets from its source. GNU takes the set-id and sticky bits
  // away where it cannot give the copy the owner and group of the source. cp changes no owner, so it takes them away
  // wherever the copy has another owner or group.
  function CopiedMode(settings: Settings, source: FileStatus, copy: Lookup): bv32
  {
    if settings.keepOwnership && !(copy.Found? && copy.status.ownership == source.ownership) then source.mode & !3584
    else source.mode
  }

  // The permissions of a copied regular file. `made` says that the file is new.
  ghost predicate FileMode(
    context: Observed, settings: Settings, job: Job, fs: FileSystem, source: FileStatus, made: bool, step: Step)
  {
    hide *;
    if settings.keepMode then
      exists copy: Lookup ::
        (if settings.keepOwnership then Looked(context, fs, job.dst, true, copy) else copy == Unfound(0)) &&
        ModeSet(context, fs, job.dst, CopiedMode(settings, source, copy), "cp: preserving permissions for", true, step)
    else if settings.defaultMode && made then
      ModeSet(context, fs, job.dst, Without(438, context.umask), "cp: setting permissions for", true, step)
    else if made && !Has(context.umask, Withheld(settings, source)) then
      ModeSet(context, fs, job.dst, Without(source.mode & 511, context.umask), "cp: preserving permissions for", false,
              step)
    else step == Step(fs, [], true)
  }

  // Times and then permissions of a copied regular file.
  ghost predicate FileAttributes(
    context: Observed, settings: Settings, job: Job, fs: FileSystem, source: FileStatus, made: bool, step: Step)
  {
    exists times: Step ::
      Timed(context, settings, fs, job.dst, true, source, "cp: preserving times for", times) &&
      if !times.ok then step == times
      else
        exists mode: Step ::
          FileMode(context, settings, job, times.after, source, made, mode) &&
          step == Step(mode.after, times.parts + mode.parts, mode.ok)
  }

  // --attributes-only opens the source without reading it.
  predicate ReadsData(raw: CpCmdRaw)
  {
    !raw.attributesOnly
  }

  // The permissions that a new file is created with.
  function CreateMode(settings: Settings, source: FileStatus): bv32
  {
    source.mode & 511 & !Withheld(settings, source)
  }

  // The data and then the attributes of a regular file. GNU opens the source first.
  ghost predicate DataCopied(
    context: Observed, settings: Settings, raw: CpCmdRaw, job: Job, fs: FileSystem, source: FileStatus,
    vacant: bool, step: Step)
  {
    hide *;
    exists data: Bytes, readError: int, readStage: FileReadStage ::
      SourceRead(context, fs, job.src, ReadsData(raw), data, readError, readStage) &&
      if readStage == OpenFailed then
        step == Step(fs, [Diag("cp: cannot open " + Quoted(job.src) + " for reading: " + Reason(readError) + "\n")],
                     false)
      else
        exists stored: Step, made: bool ::
          Stored(context, settings, raw, job, fs, vacant, data, CreateMode(settings, source), stored, made) &&
          if !stored.ok then step == stored
          else if readStage == ReadFailed then
            step == Step(stored.after, stored.parts + [Diag(Failure("cp: error reading", job.src, readError))], false)
          else
            exists attributes: Step ::
              FileAttributes(context, settings, job, stored.after, source, made, attributes) &&
              step ==
              if readStage == CloseFailed then
                Step(attributes.after,
                     stored.parts + attributes.parts + [Diag(Failure("cp: failed to close", job.src, readError))],
                     false)
              else Step(attributes.after, stored.parts + attributes.parts, attributes.ok)
  }

  // A copy of a symbolic link: a new link with the same content.
  ghost predicate LinkCopied(
    context: Observed, settings: Settings, raw: CpCmdRaw, job: Job, fs: FileSystem, destination: Destination,
    vacant: bool, step: Step)
  {
    hide *;
    exists content: IOResult<Path> ::
      C.ReadLinkSpec(fs, context.failures, job.src, content) &&
      if content.Err? then
        step == Step(fs, [Diag(Failure("cp: cannot read symbolic link", job.src, C.IOErrorErrno(content.e)))], false)
      else
        exists ok: bool, err: int ::
          C.CreateSymlinkSpec(fs, context.now, context.credentials, context.failures, step.after, job.dst,
                              content.v, ok, err) &&
          if err == Errno.EEXIST && raw.force then step == Step(step.after, [Diag(LinkReplacement())], false)
          else
            exists untouched: bool ::
              AlreadyLinked(context, settings, job, step.after, destination, vacant, ok, content.v, untouched) &&
              step.ok == (ok || untouched) &&
              step.parts ==
              if step.ok then [] else [Diag(Failure("cp: cannot create symbolic link", job.dst, err))]
  }

  // --update=older: a destination that already is the wanted link is no failure.
  ghost predicate AlreadyLinked(
    context: Observed, settings: Settings, job: Job, fs: FileSystem, destination: Destination, vacant: bool,
    linked: bool, content: Path, untouched: bool)
  {
    if !linked && settings.update == UpdateOlder && !vacant && destination.Present? && IsSymlink(destination.status)
    then
      exists previous: IOResult<Path> ::
        C.ReadLinkSpec(fs, context.failures, job.dst, previous) &&
        untouched == (previous.Ok? && previous.v == content)
    else !untouched
  }

  // Whether a relative name of the source is right for the link: GNU takes it to be unless it can tell "." apart from
  // the directory of the link. GNU still finds "." in a removed working directory, which the file model does not, so
  // there every directory that is found is another one.
  ghost predicate InPlace(context: Observed, job: Job, fs: FileSystem, here: bool)
  {
    if Rooted(job.src) then here
    else
      exists dot: Lookup, parent: Lookup ::
        Looked(context, fs, ".", true, dot) && Looked(context, fs, DirName(job.dst), true, parent) &&
        here ==
        !(parent.Found? &&
            if dot.Found? then dot.status.hostKey != parent.status.hostKey else dot.err == Errno.ENOENT)
  }

  // -s: a symbolic link to the source. A relative name of the source is only right in the current directory.
  ghost predicate SymbolicCopy(context: Observed, raw: CpCmdRaw, job: Job, fs: FileSystem, step: Step)
  {
    hide *;
    exists here: bool ::
      InPlace(context, job, fs, here) &&
      if !here then
        step == Step(fs, [Diag("cp: " + Quote.SpecQuoteFBytes(Utf8.Encode(job.dst)) +
                               Utf8.Encode(": can make relative symbolic links only in current directory\n"))], false)
      else
        exists err: int ::
          C.CreateSymlinkSpec(fs, context.now, context.credentials, context.failures, step.after, job.dst, job.src,
                              step.ok, err) &&
          step.parts ==
          if step.ok then []
          else if err == Errno.EEXIST && raw.force then [Diag(LinkReplacement())]
          else [Diag(LinkFailure("cp: cannot create symbolic link", job.dst, job.src, err))]
  }

  // -l: a hard link to the source.
  ghost predicate HardCopy(
    context: Observed, settings: Settings, raw: CpCmdRaw, job: Job, fs: FileSystem, step: Step)
  {
    hide *;
    exists err: int ::
      C.CreateHardLinkSpec(fs, context.now, context.trusted, step.after, job.src, job.dst, step.ok, err,
                           Follows(settings, job)) &&
      step.parts ==
      if step.ok then []
      else if err == Errno.EEXIST && raw.force then [Diag(LinkReplacement())]
      else [Diag(LinkFailure("cp: cannot create hard link", job.dst, job.src, err))]
  }

  // Whether the source that is not a directory is read and written, rather than linked to.
  predicate CopiesData(raw: CpCmdRaw, source: FileStatus)
  {
    !raw.symbolicLink && !raw.link && (source.kind == RegularKind || (ReadsContents(raw) && !IsSymlink(source)))
  }

  // The copy of a source that is not a directory, up to the point where GNU remembers the destination.
  ghost predicate FileMade(
    context: Observed, settings: Settings, raw: CpCmdRaw, job: Job, fs: FileSystem, source: FileStatus,
    destination: Destination, vacant: bool, step: Step)
  {
    if raw.symbolicLink then SymbolicCopy(context, raw, job, fs, step)
    else if raw.link then HardCopy(context, settings, raw, job, fs, step)
    else if CopiesData(raw, source) then DataCopied(context, settings, raw, job, fs, source, vacant, step)
    else LinkCopied(context, settings, raw, job, fs, destination, vacant, step)
  }

  // GNU remembers the destinations of its operands.
  ghost predicate Recorded(
    context: Observed, settings: Settings, job: Job, fs: FileSystem, memory: Memory, recorded: Memory)
  {
    if job.ancestors == [] && settings.several then
      exists present: Lookup ::
        Looked(context, fs, job.dst, false, present) &&
        recorded ==
        if present.Found? then memory.(made := memory.made + [Remembered(job.dst, present.status.hostKey)])
        else memory
    else recorded == memory
  }

  // A new symbolic link gets the times of the source too.
  ghost predicate LinkTimed(
    context: Observed, settings: Settings, raw: CpCmdRaw, job: Job, fs: FileSystem, source: FileStatus, step: Step)
  {
    if raw.symbolicLink || (!raw.link && !CopiesData(raw, source)) then
      Timed(context, settings, fs, job.dst, false, source, "cp: preserving times for", step)
    else step == Step(fs, [], true)
  }

  // The copy of a source that is not a directory.
  ghost predicate FileCopied(
    context: Observed, settings: Settings, raw: CpCmdRaw, job: Job, fs: FileSystem, memory: Memory,
    source: FileStatus, destination: Destination, ready: Readiness, parts: seq<Part>, visit: Visit)
    requires ready.Ready?
  {
    exists copied: Step ::
      FileMade(context, settings, raw, job, ready.after, source, destination, ready.vacant, copied) &&
      if !copied.ok then
        Undone(context, raw, job, copied.after, WithoutCopy(memory, source.hostKey), ready.backup,
               parts + copied.parts, false, visit)
      else
        exists recorded: Memory ::
          Recorded(context, settings, job, copied.after, memory, recorded) &&
          exists times: Step ::
            LinkTimed(context, settings, raw, job, copied.after, source, times) &&
            visit == Visit(times.after, recorded, parts + copied.parts + times.parts, times.ok, false, [])
  }

  // ----- Directories -----

  // The destination directory is there for the copy of the entries: a new one, or the one that existed.
  // `status` is the status of a new one, and `restore` says that cp changed its permissions for the copy.
  datatype DirectoryReady =
    | NoDirectory(after: FileSystem, parts: seq<Part>)
    | DirectoryAt(after: FileSystem, memory: Memory, parts: seq<Part>, made: bool, covered: bool,
                  status: Lookup, restore: bool)

  function DirectoryCreateMode(settings: Settings, source: FileStatus): bv32
  {
    source.mode & !Withheld(settings, source)
  }

  // A new directory gets the permissions of the source without the withheld ones, and is made searchable and
  // writable for its owner if it is not. The first one that is made under an operand is remembered, so that cp
  // notices when it meets it again in the source.
  ghost predicate DirectoryMade(
    context: Observed, settings: Settings, raw: CpCmdRaw, job: Job, fs: FileSystem, memory: Memory,
    source: FileStatus, ready: DirectoryReady)
  {
    hide *;
    exists created: FileSystem, ok: bool, err: int ::
      C.CreateDirectorySpec(fs, context.now, context.trusted, context.umask, created, job.dst,
                            DirectoryCreateMode(settings, source), ok, err) &&
      if !ok then ready == NoDirectory(created, [Diag(Failure("cp: cannot create directory", job.dst, err))])
      else
        exists status: Lookup ::
          Looked(context, created, job.dst, false, status) &&
          if status.Unfound? then
            ready == NoDirectory(created, [Diag(Failure("cp: cannot stat", job.dst, status.err))])
          else DirectoryOpened(context, settings, raw, job, created, memory, status.status, ready)
  }

  // The directory that was just made, which has the status `status`.
  ghost predicate DirectoryOpened(
    context: Observed, settings: Settings, raw: CpCmdRaw, job: Job, created: FileSystem, memory: Memory,
    status: FileStatus, ready: DirectoryReady)
  {
    var recorded := if job.covered then memory else WithCopy(memory, status.hostKey, job.dst);
    var said := if raw.verbose then [Out(CopiedText(job.src, job.dst, None))] else [];
    if OwnerFull(status.mode) then ready == DirectoryAt(created, recorded, said, true, true, Found(status), false)
    else
      exists widened: Step ::
        ModeSet(context, created, job.dst, WithOwnerFull(status.mode), "cp: setting permissions for", false, widened) &&
        if !widened.ok then ready == NoDirectory(widened.after, widened.parts)
        else ready == DirectoryAt(widened.after, recorded, said + widened.parts, true, true, Found(status), true)
  }

  // The destination directory that is there is used; otherwise one is made.
  ghost predicate DirectoryPrepared(
    context: Observed, settings: Settings, raw: CpCmdRaw, job: Job, memory: Memory, source: FileStatus,
    destination: Destination, ready: Readiness, directory: DirectoryReady)
    requires ready.Ready?
  {
    if !ready.vacant && destination.Present? && IsDirectory(destination.status) then
      directory == DirectoryAt(ready.after, memory, [], false, job.covered, Found(destination.status), false)
    else DirectoryMade(context, settings, raw, job, ready.after, memory, source, directory)
  }

  // --one-file-system: a directory on another device than the directory above it is copied without its entries.
  predicate Crosses(raw: CpCmdRaw, job: Job, source: FileStatus)
  {
    raw.oneFileSystem && job.ancestors != [] &&
    job.ancestors[|job.ancestors| - 1].device != source.hostKey.device
  }

  function Child(job: Job, source: FileStatus, name: string, vacant: bool, covered: bool): Job
  {
    Job(Concat(job.src, name), Concat(job.dst, name), vacant, false, job.ancestors + [source.hostKey], covered,
        job.topSrc, job.topDst)
  }

  // The copies of the entries, one after the other. A copy that finds it copies a directory into itself is the
  // last one.
  ghost predicate Traversed(
    context: Observed, settings: Settings, raw: CpCmdRaw, job: Job, source: FileStatus, names: seq<Entry>,
    vacant: bool, covered: bool, fs: FileSystem, memory: Memory, visit: Visit)
    decreases visit, 0
  {
    var children := visit.children;
    |children| <= |names| &&
    (|children| < |names| ==> |children| > 0 && children[|children| - 1].intoSelf) &&
    (forall i | 0 <= i < |children| - 1 :: !children[i].intoSelf) &&
    forall i: nat | i < |children| ::
      EntryCopied(context, settings, raw, job, source, names, vacant, covered, fs, memory, children, i)
  }

  // The copy of the entry `i` starts where the copy of the entry before it ended.
  ghost predicate EntryCopied(
    context: Observed, settings: Settings, raw: CpCmdRaw, job: Job, source: FileStatus, names: seq<Entry>,
    vacant: bool, covered: bool, fs: FileSystem, memory: Memory, children: seq<Visit>, i: nat)
    requires i < |children| <= |names|
    decreases children[i], 6
  {
    Copied(context, settings, raw, Child(job, source, names[i].name, vacant, covered),
           if i == 0 then fs else children[i - 1].after, if i == 0 then memory else children[i - 1].memory,
           children[i])
  }

  function ChildParts(children: seq<Visit>): seq<Part>
  {
    Sequences.Concat(seq(|children|, i requires 0 <= i < |children| => children[i].parts))
  }

  predicate AllSucceeded(children: seq<Visit>)
  {
    forall i | 0 <= i < |children| :: children[i].ok
  }

  predicate AnyIntoSelf(children: seq<Visit>)
  {
    exists i | 0 <= i < |children| :: children[i].intoSelf
  }

  // What copying the entries of a directory did.
  datatype Gathered = Gathered(after: FileSystem, memory: Memory, parts: seq<Part>, ok: bool, intoSelf: bool)

  // The entries of a source directory are copied into the destination directory. `visit` is the copy of the
  // directory, whose children are the copies of the entries.
  ghost predicate Entries(
    context: Observed, settings: Settings, raw: CpCmdRaw, job: Job, source: FileStatus, vacant: bool,
    covered: bool, fs: FileSystem, memory: Memory, visit: Visit, gathered: Gathered)
    decreases visit, 1
  {
    hide *;
    if Crosses(raw, job, source) then visit.children == [] && gathered == Gathered(fs, memory, [], true, false)
    else
      exists listed: seq<Entry>, openable: bool, err: int, closeErr: int ::
        Listed(context, fs, job.src, listed, openable, err, closeErr) &&
        // GNU's savedir fails with the error of closing the directory, or else with that of reading it.
        var failure := if closeErr != 0 then closeErr else err;
        if failure != 0 then
          visit.children == [] &&
          gathered == Gathered(fs, memory, [Diag(Failure("cp: cannot access", job.src, failure))], false, false)
        else
          exists names: seq<Entry> ::
            InodeOrder(listed, names) &&
            Traversed(context, settings, raw, job, source, names, vacant, covered, fs, memory, visit) &&
            var children := visit.children;
            gathered == Gathered(if children == [] then fs else children[|children| - 1].after,
                                 if children == [] then memory else children[|children| - 1].memory,
                                 ChildParts(children), AllSucceeded(children), AnyIntoSelf(children))
  }

  // All permissions, and the set-group-ID bit that the new directory got from its parent.
  function NewDirectoryMode(status: FileStatus): bv32
  {
    511 | (status.mode & 1024)
  }

  // The permissions of a destination directory after its entries are in it. cp gives a new one back what it
  // withheld or added.
  ghost predicate DirectoryMode(
    context: Observed, settings: Settings, job: Job, fs: FileSystem, source: FileStatus, ready: DirectoryReady,
    step: Step)
    requires ready.DirectoryAt?
  {
    hide *;
    if settings.keepMode then
      ModeSet(context, fs, job.dst, CopiedMode(settings, source, ready.status), "cp: preserving permissions for", true,
              step)
    else if !ready.made then step == Step(fs, [], true)
    else
      var status := ready.status;
      status.Found? &&
      if settings.defaultMode then
        ModeSet(context, fs, job.dst, Without(NewDirectoryMode(status.status), context.umask),
                "cp: setting permissions for", true, step)
      else WithheldRestored(context, settings, job, fs, source, status.status, ready.restore, step)
  }

  // A new directory gets back the permissions that were withheld from it.
  ghost predicate WithheldRestored(
    context: Observed, settings: Settings, job: Job, fs: FileSystem, source: FileStatus, status: FileStatus,
    restore: bool, step: Step)
  {
    hide *;
    var withheld := Without(Withheld(settings, source), context.umask);
    if restore then Restored(context, settings, job, fs, Union(status.mode, withheld), step)
    else if withheld == 0 then step == Step(fs, [], true)
    else
      exists present: Lookup ::
        Looked(context, fs, job.dst, false, present) &&
        if present.Unfound? then step == Step(fs, [Diag(Failure("cp: cannot stat", job.dst, present.err))], false)
        else if Has(present.status.mode, withheld) then step == Step(fs, [], true)
        else Restored(context, settings, job, fs, Union(present.status.mode, withheld), step)
  }

  // Restoring permissions fails the run only if attributes were asked for.
  ghost predicate Restored(
    context: Observed, settings: Settings, job: Job, fs: FileSystem, mode: bv32, step: Step)
  {
    exists restored: Step ::
      ModeSet(context, fs, job.dst, mode, "cp: preserving permissions for", false, restored) &&
      step == restored.(ok := restored.ok || !settings.strict)
  }

  // Times and then permissions of a destination directory.
  ghost predicate DirectoryAttributes(
    context: Observed, settings: Settings, job: Job, fs: FileSystem, source: FileStatus, ready: DirectoryReady,
    step: Step)
    requires ready.DirectoryAt?
  {
    exists times: Step ::
      Timed(context, settings, fs, job.dst, true, source, "cp: preserving times for", times) &&
      if !times.ok then step == times
      else
        exists mode: Step ::
          DirectoryMode(context, settings, job, times.after, source, ready, mode) &&
          step == Step(mode.after, times.parts + mode.parts, mode.ok)
  }

  // The copy of a directory: the destination directory, the entries, and then the attributes.
  // `before` is what cp remembered when it met this source. It remembers that again if the directory cannot be
  // copied: GNU forgets an entry only if this visit made it.
  ghost predicate DirectoryCopied(
    context: Observed, settings: Settings, raw: CpCmdRaw, job: Job, fs: FileSystem, memory: Memory, before: Memory,
    source: FileStatus, destination: Destination, ready: Readiness, parts: seq<Part>, visit: Visit)
    requires ready.Ready?
    decreases visit, 2
  {
    hide *;
    if source.hostKey in job.ancestors then
      Undone(context, raw, job, ready.after, before, ready.backup,
             parts + [Diag("cp: cannot copy cyclic symbolic link " + Quoted(job.src) + "\n")], false, visit)
    else
      exists directory: DirectoryReady ::
        DirectoryPrepared(context, settings, raw, job, memory, source, destination, ready, directory) &&
        if directory.NoDirectory? then
          Undone(context, raw, job, directory.after, before, ready.backup, parts + directory.parts, false, visit)
        else
          exists gathered: Gathered ::
            Entries(context, settings, raw, job, source, directory.made, directory.covered, directory.after,
                    directory.memory, visit, gathered) &&
            exists recorded: Memory ::
              Recorded(context, settings, job, gathered.after, gathered.memory, recorded) &&
              exists attributes: Step ::
                DirectoryAttributes(context, settings, job, gathered.after, source, directory, attributes) &&
                visit == Visit(attributes.after, recorded,
                               parts + directory.parts + gathered.parts + attributes.parts,
                               gathered.ok && attributes.ok, gathered.intoSelf, visit.children)
  }

  // ----- The table of copied files -----

  // Whether cp remembers the destination of this source, to link later names of the same file to it.
  predicate Remembers(settings: Settings, raw: CpCmdRaw, job: Job, source: FileStatus)
  {
    if IsDirectory(source) then job.ancestors == []
    else
      settings.keepLinks && !raw.link &&
      (source.linkCount > 1 || (job.ancestors == [] && settings.dereference == DerefCommandLine) ||
       settings.dereference == DerefAlways)
  }

  // The source was copied before if the table has its identity and cp looks there. Such a source is a second
  // name of a file, or a directory that cp meets again.
  ghost predicate Tabulated(
    context: Observed, settings: Settings, raw: CpCmdRaw, job: Job, fs: FileSystem, memory: Memory,
    source: FileStatus, destination: Destination, ready: Readiness, parts: seq<Part>, visit: Visit)
    requires ready.Ready?
    decreases visit, 3
  {
    hide *;
    var remembers := Remembers(settings, raw, job, source);
    if (IsDirectory(source) || remembers) && source.hostKey in memory.copies then
      var earlier := memory.copies[source.hostKey];
      if IsDirectory(source) then
        exists itself: bool ::
          SameName(context, ready.after, job.src, false, earlier, HeldEntry(settings, earlier), itself) &&
          if itself then
            Undone(context, raw, job, ready.after, memory, ready.backup,
                   parts + [Diag("cp: cannot copy a directory, " + Quoted(job.topSrc) + ", into itself, " +
                                 Quoted(job.topDst) + "\n")], true, visit)
          else
            exists repeated: bool ::
              SameName(context, ready.after, job.dst, HeldEntry(settings, job.dst), earlier,
                       HeldEntry(settings, earlier), repeated) &&
              if repeated then
                visit == Visit(ready.after, memory,
                               parts + [Diag("cp: warning: source directory " + Quoted(job.topSrc) +
                                             " specified more than once\n")], true, false, [])
              else if Follows(settings, job) then
                DirectoryCopied(context, settings, raw, job, ready.after, memory, memory, source, destination, ready,
                                parts, visit)
              else
                Undone(context, raw, job, ready.after, memory, ready.backup,
                       parts + [Diag("cp: will not create hard link " + Quoted(job.dst) + " to directory " +
                                     Quoted(earlier) + "\n")], false, visit)
      else
        exists after: FileSystem, linked: seq<Part>, ok: bool ::
          Aliased(context, settings, raw, job, ready.after, earlier, after, linked, ok) &&
          if ok then visit == Visit(after, memory, parts + linked, true, false, [])
          else Undone(context, raw, job, after, memory, ready.backup, parts + linked, false, visit)
    else
      var table := if remembers then WithCopy(memory, source.hostKey, job.dst) else memory;
      if IsDirectory(source) then
        DirectoryCopied(context, settings, raw, job, ready.after, table, memory, source, destination, ready, parts,
                        visit)
      else
        FileCopied(context, settings, raw, job, ready.after, table, source, destination, ready, parts, visit)
  }

  // ----- One source -----

  // The destination is a symbolic link that cp made for an earlier operand.
  ghost predicate ThroughMadeLink(
    context: Observed, settings: Settings, job: Job, fs: FileSystem, memory: Memory, through: bool)
  {
    if job.ancestors == [] && settings.several && settings.backup == NoBackups then
      exists present: Lookup ::
        Looked(context, fs, job.dst, false, present) &&
        if present.Found? && IsSymlink(present.status) then
          Seen(context, fs, memory.made, job.dst, present.status.hostKey, through)
        else !through
    else !through
  }

  // The way is free. cp refuses to write through a link that it made for an earlier operand, then it names the
  // copy and looks into the table.
  ghost predicate Delivered(
    context: Observed, settings: Settings, raw: CpCmdRaw, job: Job, memory: Memory, source: FileStatus,
    destination: Destination, ready: Readiness, visit: Visit)
    requires ready.Ready?
    decreases visit, 4
  {
    hide *;
    exists through: bool ::
      ThroughMadeLink(context, settings, job, ready.after, memory, through) &&
      if through then
        visit == Visit(ready.after, memory,
                       ready.parts + [Diag("cp: will not copy " + Quoted(job.src) + " through just-created symlink " +
                                           Quoted(job.dst) + "\n")], false, false, [])
      else
        var said := if raw.verbose && !IsDirectory(source) then [Out(CopiedText(job.src, job.dst, ready.backup))]
                    else [];
        Tabulated(context, settings, raw, job, ready.after, memory, source, destination, ready,
                  ready.parts + said, visit)
  }

  // The operand was given before. Directories are left to the table of copied files.
  ghost predicate Repeated(
    context: Observed, settings: Settings, job: Job, fs: FileSystem, memory: Memory, source: FileStatus, seen: bool)
  {
    if job.ancestors == [] && settings.several && !IsDirectory(source) && settings.backup == NoBackups then
      Seen(context, fs, memory.sources, job.src, source.hostKey, seen)
    else !seen
  }

  // The source is looked at; an operand that was given before is only warned about.
  ghost predicate Copied(
    context: Observed, settings: Settings, raw: CpCmdRaw, job: Job, fs: FileSystem, memory: Memory, visit: Visit)
    decreases visit, 5
  {
    hide *;
    if |job.ancestors| >= DepthLimit then
      visit == Visit(fs, memory, [Diag(Failure("cp: cannot stat", job.src, Errno.ENAMETOOLONG))], false, false, [])
    else
      exists found: Lookup ::
        Looked(context, fs, job.src, Follows(settings, job), found) &&
        if found.Unfound? then
          visit == Visit(fs, memory, [Diag(Failure("cp: cannot stat", job.src, found.err))], false, false, [])
        else
          var source := found.status;
          if IsDirectory(source) && !raw.recursive then
            visit == Visit(fs, memory, [Diag("cp: -r not specified; omitting directory " + Quoted(job.src) + "\n")],
                           false, false, [])
          else
            var tracked := job.ancestors == [] && settings.several;
            exists seen: bool ::
              Repeated(context, settings, job, fs, memory, source, seen) &&
              if seen then
                visit == Visit(fs, memory,
                               [Diag("cp: warning: source file " + Quoted(job.src) + " specified more than once\n")],
                               true, false, [])
              else
                var noted := if tracked then
                               memory.(sources := memory.sources + [Remembered(job.src, source.hostKey)])
                             else memory;
                exists destination: Destination ::
                  Destined(context, settings, raw, job, fs, source, destination) &&
                  if destination.Unreadable? then
                    visit == Visit(fs, noted, [Diag(Failure("cp: cannot stat", job.dst, destination.err))], false,
                                   false, [])
                  else
                    exists ready: Readiness ::
                      Prepared(context, settings, raw, job, fs, noted, source, destination, ready) &&
                      if ready.Stopped? then
                        visit == Visit(ready.after, ready.memory, ready.parts, ready.ok, false, [])
                      else Delivered(context, settings, raw, job, noted, source, destination, ready, visit)
  }

  // ----- --parents -----

  // A directory name of `arg` ends before the slash at `i`.
  predicate Boundary(arg: string, i: nat)
  {
    0 < i < |arg| && arg[i] == '/' && arg[i - 1] != '/'
  }

  // The directories above the last name of `arg`, the outermost first: "a" and "a/b" for "a/b/c".
  ghost predicate ParentNames(arg: string, parents: seq<string>)
  {
    (forall k | 0 <= k < |parents| :: |parents[k]| < |arg| && Boundary(arg, |parents[k]|) &&
                                      parents[k] == arg[..|parents[k]|]) &&
    (forall k, l | 0 <= k < l < |parents| :: |parents[k]| < |parents[l]|) &&
    forall i: nat | Boundary(arg, i) :: exists k | 0 <= k < |parents| :: |parents[k]| == i
  }

  // A parent directory whose attributes cp restores after the copy: the source directory `name`, the destination
  // directory `path`, the status of the source, and the permissions to give back if cp changed them.
  datatype Protection = Protection(name: string, path: Path, source: FileStatus, restore: bool, mode: bv32)

  // `newParent` is GNU's answer whether the destination is missing, after this directory.
  datatype ParentStep = ParentStep(after: FileSystem, parts: seq<Part>, ok: bool, newParent: bool,
                                   protection: seq<Protection>)

  // GNU reads the status of the source directory of a parent only if it makes the destination directory or
  // restores attributes.
  ghost predicate SourceWanted(
    context: Observed, fs: FileSystem, name: string, wanted: bool, found: Lookup)
  {
    if wanted then Looked(context, fs, name, true, found) else found == Unfound(0)
  }

  predicate FoundDirectory(found: Lookup)
  {
    found.Found? && IsDirectory(found.status)
  }

  predicate RestoresParents(settings: Settings)
  {
    settings.keepOwnership || settings.keepMode || settings.keepTimes
  }

  ghost predicate AttributesFailure(name: string, err: int, fs: FileSystem, newParent: bool, step: ParentStep)
  {
    step == ParentStep(fs, [Diag(Failure("cp: failed to get attributes of", name, err))], false, newParent, [])
  }

  // The permissions that are withheld from a new parent directory, and those it is made with.
  function ParentWithheld(settings: Settings, source: FileStatus): bv32
  {
    source.mode & (if settings.keepOwnership then 63 else if settings.keepMode then 18 else 0)
  }

  function ParentCreateMode(settings: Settings, source: FileStatus): bv32
  {
    (if settings.defaultMode then 511 else source.mode) & 4095 & !ParentWithheld(settings, source)
  }

  // A missing parent directory: cp makes it with the permissions of the source directory.
  ghost predicate MissingParent(
    context: Observed, settings: Settings, fs: FileSystem, name: string, path: Path, source: FileStatus,
    said: bool, step: ParentStep)
  {
    hide *;
    step.newParent &&
    exists created: FileSystem, ok: bool, err: int ::
      C.CreateDirectorySpec(fs, context.now, context.trusted, context.umask, created, path,
                            ParentCreateMode(settings, source), ok, err) &&
      if !ok then
        step == ParentStep(created, [Diag(Failure("cp: cannot make directory", path, err))], false, true, [])
      else
        CreatedParent(context, settings, created, name, path, source, said, step)
  }

  // The parent directory that was just made.
  ghost predicate CreatedParent(
    context: Observed, settings: Settings, created: FileSystem, name: string, path: Path, source: FileStatus,
    said: bool, step: ParentStep)
  {
    hide *;
    var verbose := if said then [Out(ParentText(name, path))] else [];
    exists made: Lookup ::
      Looked(context, created, path, false, made) &&
      if made.Unfound? then
        step == ParentStep(created, verbose + [Diag(Failure("cp: failed to get attributes of", path, made.err))],
                           false, true, [])
      else KeptParent(context, settings, created, name, path, source, made.status, verbose, step)
  }

  // The permissions of the new parent directory: what was withheld is given back after the copy, and the
  // directory is made searchable and writable for its owner until then.
  ghost predicate KeptParent(
    context: Observed, settings: Settings, created: FileSystem, name: string, path: Path, source: FileStatus,
    status: FileStatus, verbose: seq<Part>, step: ParentStep)
  {
    hide *;
    var withheld := ParentWithheld(settings, source);
    var back := if Has(status.mode, withheld) then withheld else Without(withheld, context.umask);
    var restore := !settings.keepMode && (!Has(status.mode, back) || !OwnerFull(status.mode));
    var protection := [Protection(name, path, source, restore, Union(status.mode, back))];
    if OwnerFull(status.mode) then step == ParentStep(created, verbose, true, true, protection)
    else
      exists widened: Step ::
        ModeSet(context, created, path, WithOwnerFull(status.mode), "cp: setting permissions for", false, widened) &&
        step == ParentStep(widened.after, verbose + widened.parts, widened.ok, true,
                           if widened.ok then protection else [])
  }

  // One parent directory of the destination. `newParent` is the answer before it: GNU keeps it when it gives up
  // before it can tell, because the source directory cannot be read or a file is in the way.
  ghost predicate ParentMade(
    context: Observed, settings: Settings, raw: CpCmdRaw, directory: string, name: string, fs: FileSystem,
    newParent: bool, step: ParentStep)
  {
    hide *;
    reveal FoundDirectory();
    var path := Concat(directory, name);
    exists present: Lookup ::
      Looked(context, fs, path, true, present) &&
      var wanted := present.Unfound? || RestoresParents(settings);
      exists found: Lookup ::
        SourceWanted(context, fs, name, wanted, found) &&
        if wanted && !FoundDirectory(found) then
          AttributesFailure(name, if found.Unfound? then found.err else Errno.ENOTDIR, fs, newParent, step)
        else if present.Unfound? then
          MissingParent(context, settings, fs, name, path, found.status, raw.verbose, step)
        else if !IsDirectory(present.status) then
          step == ParentStep(fs, [Diag("cp: " + Quoted(path) + " exists but is not a directory\n")], false,
                             newParent, [])
        else
          step == ParentStep(fs, [], true, false,
                             if wanted then [Protection(name, path, found.status, false, 0)] else [])
  }

  // The parent directories of a destination. `newParent` is GNU's answer whether the destination is missing: the
  // last directory that cp could tell about says so, and an operand without a parent keeps the earlier answer.
  datatype ParentsMade = ParentsMade(after: FileSystem, parts: seq<Part>, ok: bool, newParent: bool,
                                     protections: seq<Protection>)

  function StepParts(steps: seq<ParentStep>): seq<Part>
  {
    Sequences.Concat(seq(|steps|, i requires 0 <= i < |steps| => steps[i].parts))
  }

  function StepProtections(steps: seq<ParentStep>): seq<Protection>
  {
    Sequences.Concat(seq(|steps|, i requires 0 <= i < |steps| => steps[i].protection))
  }

  ghost predicate StepsMade(
    context: Observed, settings: Settings, raw: CpCmdRaw, directory: string, names: seq<string>, fs: FileSystem,
    newParent: bool, steps: seq<ParentStep>)
  {
    |steps| <= |names| &&
    (|steps| < |names| ==> |steps| > 0 && !steps[|steps| - 1].ok) &&
    (forall i | 0 <= i < |steps| - 1 :: steps[i].ok) &&
    forall i: nat | i < |steps| :: ParentStepMade(context, settings, raw, directory, names, fs, newParent, steps, i)
  }

  ghost predicate ParentStepMade(
    context: Observed, settings: Settings, raw: CpCmdRaw, directory: string, names: seq<string>, fs: FileSystem,
    newParent: bool, steps: seq<ParentStep>, i: nat)
    requires i < |steps| <= |names|
  {
    ParentMade(context, settings, raw, directory, names[i], if i == 0 then fs else steps[i - 1].after,
               if i == 0 then newParent else steps[i - 1].newParent, steps[i])
  }

  ghost predicate MadeParents(
    context: Observed, settings: Settings, raw: CpCmdRaw, directory: string, arg: string, fs: FileSystem,
    newParent: bool, made: ParentsMade)
  {
    hide *;
    if !exists i: nat :: Boundary(arg, i) then made == ParentsMade(fs, [], true, newParent, [])
    else
      var above := DirName(Concat(directory, arg));
      exists present: Lookup ::
        Looked(context, fs, above, true, present) &&
        if present.Found? && IsDirectory(present.status) then made == ParentsMade(fs, [], true, false, [])
        else if present.Found? then
          made == ParentsMade(fs, [Diag("cp: " + Quoted(above) + " exists but is not a directory\n")], false,
                              newParent, [])
        else
          exists names: seq<string>, steps: seq<ParentStep> ::
            ParentNames(arg, names) && StepsMade(context, settings, raw, directory, names, fs, newParent, steps) &&
            |steps| > 0 &&
            var last := steps[|steps| - 1];
            made == ParentsMade(last.after, StepParts(steps), last.ok, last.newParent, StepProtections(steps))
  }

  // The attributes of one parent directory after the copy.
  ghost predicate Protected(context: Observed, settings: Settings, fs: FileSystem, protection: Protection, step: Step)
  {
    exists times: Step ::
      Timed(context, settings, fs, protection.path, true, protection.source, "cp: failed to preserve times for",
            times) &&
      if !times.ok then step == times
      else
        exists mode: Step ::
          ProtectedMode(context, settings, times.after, protection, mode) &&
          step == Step(mode.after, times.parts + mode.parts, mode.ok)
  }

  ghost predicate ProtectedMode(
    context: Observed, settings: Settings, fs: FileSystem, protection: Protection, step: Step)
  {
    if settings.keepMode then
      ModeSet(context, fs, protection.path, protection.source.mode, "cp: preserving permissions for", true, step)
    else if protection.restore then
      ModeSet(context, fs, protection.path, protection.mode, "cp: failed to preserve permissions for", false, step)
    else step == Step(fs, [], true)
  }

  // GNU restores the attributes from the innermost directory outwards, and stops at the first failure.
  ghost predicate Reprotected(
    context: Observed, settings: Settings, fs: FileSystem, protections: seq<Protection>, step: Step)
    decreases |protections|
  {
    if protections == [] then step == Step(fs, [], true)
    else
      exists first: Step ::
        Protected(context, settings, fs, protections[|protections| - 1], first) &&
        if !first.ok then step == first
        else
          exists rest: Step ::
            Reprotected(context, settings, first.after, protections[..|protections| - 1], rest) &&
            step == Step(rest.after, first.parts + rest.parts, rest.ok)
  }

  // ----- The operands -----

  // What the copy of one operand into a directory did.
  datatype Operand = Operand(after: FileSystem, memory: Memory, newParent: bool, parts: seq<Part>, ok: bool)

  function OperandJob(src: string, dst: Path, vacant: bool, unopened: bool): Job
  {
    Job(src, dst, vacant, unopened, [], false, src, dst)
  }

  // One source operand in the directory `directory`.
  ghost predicate CopiedInto(
    context: Observed, settings: Settings, raw: CpCmdRaw, directory: string, arg: string, fs: FileSystem,
    memory: Memory, newParent: bool, operand: Operand)
  {
    var source := if raw.stripTrailingSlashes then Stripped(arg) else arg;
    if raw.parents then
      var trimmed := Stripped(source);
      exists made: ParentsMade ::
        MadeParents(context, settings, raw, directory, trimmed, fs, newParent, made) &&
        if !made.ok then operand == Operand(made.after, memory, made.newParent, made.parts, false)
        else
          exists visit: Visit ::
            Copied(context, settings, raw, OperandJob(source, Concat(directory, trimmed), made.newParent, false),
                   made.after,
                   memory, visit) &&
            exists protected: Step ::
              Reprotected(context, settings, visit.after, made.protections, protected) &&
              operand == Operand(protected.after, visit.memory, made.newParent,
                                 made.parts + visit.parts + protected.parts, visit.ok && protected.ok)
    else
      var base := BaseName(source);
      // For "dir/.." the copy goes into the directory itself.
      var name := if base == ".." then "." else base;
      exists visit: Visit ::
        Copied(context, settings, raw, OperandJob(source, Concat(directory, name), newParent, false), fs, memory,
               visit) &&
        operand == Operand(visit.after, visit.memory, newParent, visit.parts, visit.ok)
  }

  function OperandParts(operands: seq<Operand>): seq<Part>
  {
    Sequences.Concat(seq(|operands|, i requires 0 <= i < |operands| => operands[i].parts))
  }

  predicate AllOperandsCopied(operands: seq<Operand>)
  {
    forall i | 0 <= i < |operands| :: operands[i].ok
  }

  const NoMemory := Memory(map[], [], [])

  // The sources in the directory `directory`, one after another.
  ghost predicate CopiedAll(
    context: Observed, settings: Settings, raw: CpCmdRaw, directory: string, sources: seq<string>,
    fs: FileSystem, after: FileSystem, report: Report)
  {
    var each := settings.(several := |sources| >= 2, held := Some(directory));
    exists operands: seq<Operand> ::
      |operands| == |sources| &&
      (forall i: nat | i < |operands| :: OperandCopied(context, each, raw, directory, sources, fs, operands, i)) &&
      after == (if operands == [] then fs else operands[|operands| - 1].after) &&
      report == Report(OperandParts(operands), if AllOperandsCopied(operands) then 0 else 1)
  }

  // The copy of the source `i` starts where the copy of the source before it ended.
  ghost predicate OperandCopied(
    context: Observed, settings: Settings, raw: CpCmdRaw, directory: string, sources: seq<string>,
    fs: FileSystem, operands: seq<Operand>, i: nat)
    requires i < |operands| <= |sources|
  {
    CopiedInto(context, settings, raw, directory, sources[i], if i == 0 then fs else operands[i - 1].after,
               if i == 0 then NoMemory else operands[i - 1].memory, i > 0 && operands[i - 1].newParent, operands[i])
  }

  // Where the single source goes, and whether a backup is still made of what is there. `choice` is the name that the
  // copy gets: GNU ends the run where it cannot tell it for lack of memory.
  ghost predicate Redirected(
    context: Observed, settings: Settings, raw: CpCmdRaw, source: string, dest: string, newDst: bool,
    fs: FileSystem, kind: BackupKind, choice: BackupChoice)
  {
    if raw.force && settings.backup != NoBackups && source == dest && !newDst then
      exists present: Lookup ::
        Looked(context, fs, dest, true, present) &&
        if present.Found? && present.status.kind == RegularKind then
          kind == NoBackups && BackupName(context, settings.backup, settings.suffix, fs, dest, choice)
        else choice == Chosen(dest, false) && kind == settings.backup
    else choice == Chosen(dest, false) && kind == settings.backup
  }

  // Two operands whose second is not a directory. `newDst` says that there is nothing at the destination.
  ghost predicate CopiedOnto(
    context: Observed, settings: Settings, raw: CpCmdRaw, source: string, dest: string, newDst: bool,
    fs: FileSystem, after: FileSystem, report: Report)
  {
    hide *;
    if raw.parents then
      after == fs &&
      report == Rejected(UsageText(Utf8.Encode("cp: with --parents, the destination must be a directory")), 1)
    else
      // With -f and a backup, "cp a a" copies a to its backup name.
      exists kind: BackupKind, choice: BackupChoice ::
        Redirected(context, settings, raw, source, dest, newDst, fs, kind, choice) &&
        if choice.OutOfMemory? then after == fs && report == Rejected("cp: memory exhausted\n", 1)
        else if choice.PartlyListed? then
          after == fs && report == Rejected(Failure("cp: cannot backup", dest, Errno.EILSEQ), 1)
        else if choice.Shortened? then after == fs && report == Rejected(ShortenedName(), 1)
        else
          exists visit: Visit ::
            Copied(context, settings.(backup := kind), raw, OperandJob(source, choice.name, false, newDst), fs,
                   NoMemory, visit) &&
            after == visit.after && report == Report(visit.parts, if visit.ok then 0 else 1)
  }

  // ----- The run -----

  ghost function TargetText(what: Bytes, path: Path, found: Lookup): Bytes
  {
    Failure(what, path, if found.Unfound? then found.err else Errno.ENOTDIR)
  }

  // The operands, after GNU's do_copy.
  ghost predicate Ran(
    context: Observed, settings: Settings, raw: CpCmdRaw, fs: FileSystem, after: FileSystem, report: Report)
  {
    hide *;
    var operands := raw.operands;
    var target := raw.targetDirectory;
    if operands == [] then
      after == fs && report == Rejected(UsageText("cp: missing file operand"), 1)
    else if |operands| == 1 && target.None? then
      after == fs &&
      report == Rejected(UsageText(Utf8.Encode("cp: missing destination file operand after ") + Quoted(operands[0])), 1)
    else if raw.noTargetDirectory && target.Some? then
      after == fs &&
      report == Rejected(Utf8.Encode("cp: cannot combine --target-directory (-t) and --no-target-directory (-T)\n"), 1)
    else if raw.noTargetDirectory && |operands| > 2 then
      after == fs && report == Rejected(UsageText("cp: extra operand " + Quoted(operands[2])), 1)
    else if raw.noTargetDirectory then
      CopiedOnto(context, settings, raw, operands[0], operands[1], false, fs, after, report)
    else if target.Some? then
      exists found: Lookup ::
        Looked(context, fs, target.value, true, found) &&
        if found.Found? && IsDirectory(found.status) then
          CopiedAll(context, settings, raw, target.value, operands, fs, after, report)
        else after == fs && report == Rejected(TargetText("cp: target directory", target.value, found), 1)
    else
      var last := operands[|operands| - 1];
      exists found: Lookup ::
        Looked(context, fs, last, true, found) &&
        if found.Found? && IsDirectory(found.status) then
          CopiedAll(context, settings, raw, last, operands[..|operands| - 1], fs, after, report)
        else if |operands| > 2 then
          after == fs && report == Rejected(TargetText("cp: target", last, found), 1)
        else
          CopiedOnto(context, settings, raw, operands[0], last,
                     found.Unfound? && found.err == Errno.ENOENT, fs, after, report)
  }

  // The file system effect of the run and what it prints.
  twostate predicate PreparedSpec(raw: CpCmdRaw, io: BenchIO.IO, report: Report)
    reads io.fsRegion, io.dirHandlesRegion, io.stdinRegion, io.statusObservationsRegion
  {
    hide *;
    io.dirHandles() == old(io.dirHandles()) && io.stdin().bytes == old(io.stdin()).bytes &&
    var context := Observed(old(io.now()), old(io.umask()), old(io.credentials()), old(io.trustedFilesystem()),
                            old(io.trustedStreams()), old(io.stdin()), old(io.trustedNativeFailures()),
                            io.statusObservations(), old(io.dirHandles()));
    var untouched := io.fs() == old(io.fs());
    match raw.mode
    case ModeRun =>
      exists setup: Setup ::
        Configure(old(io.env()), raw, setup) &&
        if setup.Refused? then untouched && report == setup.report
        else Ran(context, setup.settings, raw, old(io.fs()), io.fs(), report)
    case ModeHelp => untouched && report == Printed(Utf8.Encode(HelpText()), 0)
    case ModeVersion => untouched && report == Printed(Utf8.Encode(VersionText()), 0)
    case ModeManyTargets => untouched && report == Rejected("cp: multiple target directories specified\n", 1)
    case ModeInvalidUpdate(text) =>
      untouched && report == Rejected(CliText.InvalidWordText("cp", "--update", text, UpdateWords()), 1)
    case ModeInvalidPreserve(text) =>
      untouched && report == Rejected(CliText.InvalidWordText("cp", "--preserve", text, AttributeWords()), 1)
    case ModeInvalidNoPreserve(text) =>
      untouched && report == Rejected(CliText.InvalidWordText("cp", "--no-preserve", text, AttributeWords()), 1)
    case ModeInvalidSparse(text) =>
      untouched && report == Rejected(CliText.InvalidWordText("cp", "--sparse", text, SparseWords()), 1)
    case ModeInvalidReflink(text) =>
      untouched && report == Rejected(CliText.InvalidWordText("cp", "--reflink", text, ReflinkWords()), 1)
    case ModeUnsupported(option) =>
      untouched && report == Rejected(CliText.UnsupportedOptionText("cp", option), 1)
  }

  twostate predicate Spec(raw: CpCmdRaw, io: BenchIO.IO, exit: int)
    reads io.fsRegion, io.dirHandlesRegion, io.stdinRegion, io.statusObservationsRegion, io.stdoutRegion,
          io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  }
}
