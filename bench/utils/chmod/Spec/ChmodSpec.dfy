include "ChmodSchema.dfy"
include "ChmodModeSpec.dfy"
include "../../../core/CliText.dfy"
include "../../../core/Emission.dfy"
include "../../../core/Sequences.dfy"
include "../../../core/StringEscaping.dfy"

// Observable behavior of GNU chmod (src/chmod.c, with the directory walk of gnulib lib/fts.c).
module ChmodSpec {
  import BenchIO
  import C = IOContract
  import Errno = Errnos
  import CliText
  import Utf8 = Utf8Semantics
  import Quote = StringEscaping
  import Sequences
  import Mode = ChmodModeSpec
  import opened BenchWorld
  import opened Emission
  import opened ChmodSchema

  // ===========================================================================
  // Texts
  // ===========================================================================

  function HelpText(): Bytes
  {
    "Usage: chmod [OPTION]... MODE[,MODE]... FILE...\n"
    + "  or:  chmod [OPTION]... OCTAL-MODE FILE...\n"
    + "  or:  chmod [OPTION]... --reference=RFILE FILE...\n"
    + "Change the mode of each FILE to MODE.\n"
    + "With --reference, change the mode of each FILE to that of RFILE.\n"
    + "\n"
    + "  -c, --changes\n"
    + "         like verbose but report only when a change is made\n"
    + "  -f, --silent, --quiet\n"
    + "         suppress most error messages\n"
    + "  -v, --verbose\n"
    + "         output a diagnostic for every file processed\n"
    + "      --dereference\n"
    + "         affect the referent of each symbolic link,\n"
    + "         rather than the symbolic link itself\n"
    + "  -h, --no-dereference\n"
    + "         affect each symbolic link, rather than the referent\n"
    + "      --no-preserve-root\n"
    + "         do not treat '/' specially (the default)\n"
    + "      --preserve-root\n"
    + "         fail to operate recursively on '/'\n"
    + "      --reference=RFILE\n"
    + "         use RFILE's mode instead of specifying MODE values.\n"
    + "         RFILE is always dereferenced if a symbolic link.\n"
    + "  -R, --recursive\n"
    + "         change files and directories recursively\n"
    + "\n"
    + "The following options modify how a hierarchy is traversed when the -R\n"
    + "option is also specified.  If more than one is specified, only the final\n"
    + "one takes effect. -H is the default.\n"
    + "\n"
    + "  -H\n"
    + "         if a command line argument is a symlink to a directory, traverse it\n"
    + "  -L\n"
    + "         traverse every symbolic link to a directory encountered\n"
    + "  -P\n"
    + "         do not traverse any symbolic links\n"
    + "\n"
    + "      --help\n"
    + "         display this help and exit\n"
    + "      --version\n"
    + "         output version information and exit\n"
    + "\n"
    + "Each MODE is of the form '[ugoa]*([-+=]([rwxXst]*|[ugo]))+|[-+=][0-7]+'.\n"
    + "\n"
    + "Report bugs to: bug-coreutils@gnu.org\n"
    + "GNU coreutils home page: <https://www.gnu.org/software/coreutils/>\n"
    + "General help using GNU software: <https://www.gnu.org/gethelp/>\n"
    + "Report any translation bugs to <https://translationproject.org/team/>\n"
    + "Full documentation <https://www.gnu.org/software/coreutils/chmod>\n"
    + "or available locally via: info '(coreutils) chmod invocation'\n"
  }

  function VersionText(): Bytes
  {
    "chmod (GNU coreutils) 9.10.13-2cf49\n"
    + "Copyright (C) 2026 Free Software Foundation, Inc.\n"
    + "License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.\n"
    + "This is free software: you are free to change and redistribute it.\n"
    + "There is NO WARRANTY, to the extent permitted by law.\n"
    + "\n"
    + "Written by David MacKenzie and Jim Meyering.\n"
  }

  const OnWriteError := OutputFailure("chmod: write error", 1, AtExit)

  function Quoted(path: Path): Bytes
  {
    Quote.SpecQuoteAfBytes(Utf8.Encode(path))
  }

  ghost function Reason(err: int): Bytes
  {
    Utf8.Encode(C.CLocaleErrnoTextResult(err))
  }

  // Such as "chmod: cannot access 'f': No such file or directory".
  ghost function Cannot(what: string, path: Path, err: int): Bytes
  {
    Utf8.Encode("chmod: " + what + " ") + Quoted(path) + ": " + Reason(err) + "\n"
  }

  // "missing operand after" is for a MODE that is the only operand.
  function MissingOperandText(raw: ChmodCmdRaw): Bytes
  {
    "chmod: missing operand" +
    (if raw.reference.None? && raw.modeOptions == [] && raw.operands != []
     then " after " + Quote.SpecLocaleQuoteBytes(Utf8.Encode(raw.operands[0])) else "") +
    "\n" + CliText.TryHelpText("chmod")
  }

  function InvalidModeText(text: string): Bytes
  {
    "chmod: invalid mode: " + Quote.SpecLocaleQuoteBytes(Utf8.Encode(text)) + "\n" + CliText.TryHelpText("chmod")
  }

  function CycleText(path: Path): Bytes
  {
    "chmod: WARNING: Circular directory structure.\n" +
    "This almost certainly means that you have a corrupted file system.\n" +
    "NOTIFY YOUR SYSTEM MANAGER.\n" +
    "The following directory is part of the cycle:\n  " + Quote.SpecQuoteFBytes(Utf8.Encode(path)) + "\n\n"
  }

  function RootText(path: Path): Bytes
  {
    "chmod: it is dangerous to operate recursively on " +
    (if path == "/" then "'/'\n" else Quoted(path) + " (same as '/')\n")
  }

  function PermissionLetter(mode: bv32, bit: bv32, letter: char): char
  {
    if mode & bit != 0 then letter else '-'
  }

  // x; with a set-ID or sticky bit a letter, which is a capital if x is not set.
  function ExecuteLetter(mode: bv32, bit: bv32, special: bv32, lower: char, upper: char): char
  {
    if mode & special == 0 then PermissionLetter(mode, bit, 'x') else if mode & bit != 0 then lower else upper
  }

  // The permissions as ls shows them, such as "rwxr-sr-t".
  function Permissions(mode: bv32): Bytes
  {
    [PermissionLetter(mode, 0x100, 'r'), PermissionLetter(mode, 0x80, 'w'), ExecuteLetter(mode, 0x40, 0x800, 's', 'S'),
     PermissionLetter(mode, 0x20, 'r'), PermissionLetter(mode, 0x10, 'w'), ExecuteLetter(mode, 0x8, 0x400, 's', 'S'),
     PermissionLetter(mode, 0x4, 'r'), PermissionLetter(mode, 0x2, 'w'), ExecuteLetter(mode, 0x1, 0x200, 't', 'T')]
  }

  function OctalDigit(mode: bv32, shift: nat): char
    requires shift <= 9
  {
    ('0' as int + ((mode >> shift) & 7) as int) as char
  }

  // Such as "0644 (rw-r--r--)".
  function ModeText(mode: bv32): Bytes
  {
    [OctalDigit(mode, 9), OctalDigit(mode, 6), OctalDigit(mode, 3), OctalDigit(mode, 0)] +
    " (" + Permissions(mode) + ")"
  }

  // ===========================================================================
  // The command
  // ===========================================================================

  // -H is the default.
  function Walk(raw: ChmodCmdRaw): Traversal
  {
    if raw.traversal == Unchosen then FollowOperands else raw.traversal
  }

  // What --dereference and -h come to: -R -P implies -h, and -L implies --dereference.
  function Links(raw: ChmodCmdRaw): Dereference
  {
    if raw.recursive && Walk(raw) == FollowNone then Link
    else if raw.dereference == Unstated && Walk(raw) == FollowAll then Referent
    else raw.dereference
  }

  function Joined(parts: seq<string>): string
  {
    Sequences.Concat(seq(|parts|, i requires 0 <= i < |parts| => if i == 0 then parts[i] else "," + parts[i]))
  }

  // The MODE is given by the mode options, or else by the first operand.
  function ModeString(raw: ChmodCmdRaw): string
    requires raw.modeOptions != [] || raw.operands != []
  {
    if raw.modeOptions != [] then Joined(raw.modeOptions) else raw.operands[0]
  }

  function Files(raw: ChmodCmdRaw): seq<string>
  {
    if raw.reference.Some? || raw.modeOptions != [] then raw.operands
    else if raw.operands == [] then [] else raw.operands[1..]
  }

  // ===========================================================================
  // Calls
  // ===========================================================================

  // What the observations of a run are fixed by.
  datatype Env = Env(
    ghost now: int,
    ghost failures: C.ValidNativeFailureObservations,
    ghost statuses: StatusTimeObservations,
    ghost directories: DirectoryObservations)

  // The file system and the working and open directories. The context counts the calls; a state does not.
  datatype State = State(fs: FileSystem, context: CwdContext)

  function Uncounted(context: CwdContext): CwdContext
  {
    context.(ordinal := 0)
  }

  // A path from the working directory, or a name in an open directory.
  datatype Place = AtCwd(path: Path) | Member(directory: int, name: string)

  // lstat (`follow` false) or stat of `place`, answered with `status`. The two numbers say which call of
  // the run this is; the observations may answer each call differently.
  ghost predicate StattedAt(
    env: Env, s: State, place: Place, follow: bool, status: IOResult<FileStatus>, ordinal: nat, cursor: nat)
  {
    var context := s.context.(ordinal := ordinal);
    match place
    case AtCwd(path) =>
      C.GetFileStatusAtCwdSpec(
        env.statuses, env.failures, cursor, cursor + 1, s.fs, context, path, follow,
        status.Ok?, C.ResultValue(status, DEFAULT_FILE_STATUS), C.ResultErrno(status))
    case Member(directory, name) =>
      C.GetFileStatusAtDirSpec(
        env.statuses, env.failures, cursor, cursor + 1, s.fs, context, directory, name, follow,
        status.Ok?, C.ResultValue(status, DEFAULT_FILE_STATUS), C.ResultErrno(status))
  }

  ghost predicate Statted(env: Env, s: State, place: Place, follow: bool, status: IOResult<FileStatus>)
  {
    exists ordinal: nat, cursor: nat :: StattedAt(env, s, place, follow, status, ordinal, cursor)
  }

  // chmod() of `place`; `err` is 0 on success.
  ghost predicate ModeSet(env: Env, before: State, place: Place, follow: bool, mode: bv32, after: State, err: int)
  {
    exists ordinal: nat, context: CwdContext ::
      after.context == Uncounted(context) &&
      var start := before.context.(ordinal := ordinal);
      match place
      case AtCwd(path) =>
        C.SetFileModeAtCwdSpec(
          before.fs, start, env.now, env.failures, after.fs, context, path, follow, mode, err == 0, err)
      case Member(directory, name) =>
        C.SetFileModeAtDirSpec(
          before.fs, start, env.now, env.failures, after.fs, context, directory, name, follow, mode, err == 0, err)
  }

  // opendir() of `place`; on success `handle` names the open directory.
  ghost predicate Opened(env: Env, before: State, place: Place, after: State, handle: int, err: int)
  {
    after.fs == before.fs &&
    exists ordinal: nat, context: CwdContext ::
      after.context == Uncounted(context) &&
      var start := before.context.(ordinal := ordinal);
      match place
      case AtCwd(path) =>
        C.OpenDirAtCwdSpec(before.fs, start, env.failures, context, path, false, err == 0, handle, err)
      case Member(directory, name) =>
        C.OpenDirAtDirSpec(before.fs, start, env.failures, context, directory, name, false, err == 0, handle, err)
  }

  // One readdir() or closedir() of the open directory `handle`.
  ghost predicate DirectoryStep(
    env: Env, before: State, operation: DirectoryOperation, handle: int, after: State, response: DirectoryResponse)
  {
    after.fs == before.fs &&
    exists ordinal: nat, cursor: nat, context: CwdContext ::
      after.context == Uncounted(context) &&
      C.ContextOperationSpec(
        before.fs, before.context.(ordinal := ordinal), env.directories, operation, handle, 0, "",
        cursor, cursor, response, context)
  }

  ghost predicate Gave(env: Env, before: State, handle: int, name: string, after: State)
  {
    exists response: DirectoryResponse ::
      DirectoryStep(env, before, DirectoryReadNext, handle, after, response) &&
      response.err == 0 && response.read.DirectoryItem? && response.read.name == name
  }

  // The names that reading the open directory gives, in the order of the reads, until it ends (`err` 0)
  // or fails.
  ghost predicate Listed(env: Env, before: State, handle: int, names: seq<string>, err: int, after: State)
  {
    exists states: seq<State> ::
      |states| == |names| + 1 && states[0] == before &&
      (forall k | 0 <= k < |names| :: Gave(env, states[k], handle, names[k], states[k + 1])) &&
      exists response: DirectoryResponse ::
        DirectoryStep(env, states[|names|], DirectoryReadNext, handle, after, response) &&
        err == response.err && (err == 0 ==> response.read == DirectoryEnd)
  }

  ghost predicate Closed(env: Env, before: State, handle: int, after: State)
  {
    exists response: DirectoryResponse :: DirectoryStep(env, before, DirectoryClose, handle, after, response)
  }

  // ===========================================================================
  // One name
  // ===========================================================================

  // What fts finds at a name: its status, a symbolic link whose referent is missing, or nothing.
  datatype Found = Present(status: FileStatus) | Dangling(link: FileStatus) | Unavailable(err: int)

  ghost predicate Examined(env: Env, s: State, place: Place, follow: bool, found: Found)
  {
    exists first: IOResult<FileStatus> ::
      Statted(env, s, place, follow, first) &&
      if first.Ok? then found == Present(first.v)
      else if follow && C.ResultErrno(first) == Errno.ENOENT then
        exists link: IOResult<FileStatus> ::
          Statted(env, s, place, false, link) &&
          found == if link.Ok? then Dangling(link.v) else Unavailable(C.ResultErrno(link))
      else found == Unavailable(C.ResultErrno(first))
  }

  // The identity of "/", if --preserve-root protects it.
  datatype RootGuard = Unprotected | Protected(key: HostInodeKey)

  // What holds for the whole walk: the options, the wanted change, the umask and the guard of "/".
  datatype Job = Job(raw: ChmodCmdRaw, change: Mode.Change, umask: bv32, root: RootGuard)

  // What chmod says about one name, as in GNU's `enum Change_status`.
  datatype Outcome = NoStat | Failed | NotApplied | Unchanged | Changed

  // -c reports only changes; -v reports every name.
  function Description(verbosity: Verbosity, path: Path, outcome: Outcome, was: bv32, wanted: bv32): seq<Part>
  {
    if verbosity == Everything || (verbosity == ChangesOnly && outcome == Changed) then
      [Out(match outcome
           case NoStat => Quoted(path) + " could not be accessed\n"
           case NotApplied => "neither symbolic link " + Quoted(path) + " nor referent has been changed\n"
           case Changed => "mode of " + Quoted(path) + " changed from " + ModeText(was) + " to " + ModeText(wanted) + "\n"
           case Failed =>
             "failed to change mode of " + Quoted(path) + " from " + ModeText(was) + " to " + ModeText(wanted) + "\n"
           case Unchanged => "mode of " + Quoted(path) + " retained as " + ModeText(wanted) + "\n")]
    else []
  }

  // -f drops most diagnostics.
  function Complaint(silent: bool, text: Bytes): seq<Part>
  {
    if silent then [] else [Diag(text)]
  }

  function NotAccessed(job: Job, path: Path, text: Bytes): seq<Part>
  {
    Complaint(job.raw.silent, text) + Description(job.raw.verbosity, path, NoStat, 0, 0)
  }

  // Under -c or -v GNU asks whether the permissions differ now; `answer` says what chmod() did. chmod() may
  // clear set-ID and sticky bits, so GNU reads the mode again if the new mode has one of them.
  ghost predicate Compared(
    job: Job, env: Env, place: Place, path: Path, was: bv32, wanted: bv32, s: State, answer: Outcome,
    outcome: Outcome, complaint: seq<Part>)
  {
    if job.raw.verbosity == Quiet || answer != Changed then outcome == answer && complaint == []
    else if wanted & (Mode.SET_ID | Mode.STICKY) == 0 then
      outcome == (if (was ^ wanted) & Mode.MODE_BITS != 0 then Changed else Unchanged) && complaint == []
    else
      exists again: IOResult<FileStatus> ::
        Statted(env, s, place, true, again) &&
        if again.Err? then
          outcome == Unchanged &&
          complaint == Complaint(job.raw.silent, Cannot("getting new attributes of", path, C.ResultErrno(again)))
        else
          outcome == (if (was ^ again.v.mode) & Mode.MODE_BITS != 0 then Changed else Unchanged) && complaint == []
  }

  function SurpriseText(path: Path, wanted: bv32, naive: bv32): Bytes
  {
    "chmod: " + Quote.SpecQuoteFBytes(Utf8.Encode(path)) + ": new permissions are " + Permissions(wanted) +
    ", not " + Permissions(naive) + "\n"
  }

  // With a mode option such as -w, GNU complains if the umask kept a permission that the words would
  // remove. `naive` are the permissions without a umask.
  predicate Surprising(job: Job, outcome: Outcome, wanted: bv32, naive: bv32)
  {
    job.raw.modeOptions != [] && (outcome == Unchanged || outcome == Changed) && wanted & !naive != 0
  }

  function Surprise(job: Job, path: Path, was: bv32, wanted: bv32, isDir: bool, outcome: Outcome): seq<Part>
  {
    var naive := Mode.Adjusted(job.change, was, isDir, 0);
    if Surprising(job, outcome, wanted, naive) then [Diag(SurpriseText(path, wanted, naive))] else []
  }

  // The part of process_file() that calls chmod(). `status` gives the permissions that are changed, and
  // `top` marks an operand. `err` is what chmod() returned, `outcome` what GNU makes of it, and `reread` the
  // diagnostic of the second status call.
  ghost predicate AppliedAs(
    job: Job, env: Env, place: Place, path: Path, top: bool, status: FileStatus, before: State, after: State,
    parts: seq<Part>, failed: bool, err: int, outcome: Outcome, reread: seq<Part>)
  {
    var was := status.mode & Mode.MODE_BITS;
    var isDir := status.kind == DirectoryKind;
    var wanted := Mode.Adjusted(job.change, was, isDir, job.umask);
    // Without --dereference or -h, chmod() follows a symbolic link only for an operand.
    var follow := Links(job.raw) == Referent || (Links(job.raw) == Unstated && top);
    var answer := if err == 0 then Changed else if err == Errno.EOPNOTSUPP then NotApplied else Failed;
    var surprise := Surprise(job, path, was, wanted, isDir, outcome);
    ModeSet(env, before, place, follow, wanted, after, err) &&
    Compared(job, env, place, path, was, wanted, after, answer, outcome, reread) &&
    parts ==
    (if answer == Failed then Complaint(job.raw.silent, Cannot("changing permissions of", path, err)) else []) +
    reread + Description(job.raw.verbosity, path, outcome, was, wanted) + surprise &&
    failed == (outcome == Failed || surprise != [])
  }

  ghost predicate Applied(
    job: Job, env: Env, place: Place, path: Path, top: bool, status: FileStatus, before: State, after: State,
    parts: seq<Part>, failed: bool)
  {
    exists err: int, outcome: Outcome, reread: seq<Part> ::
      AppliedAs(job, env, place, path, top, status, before, after, parts, failed, err, outcome, reread)
  }

  // "/" is left alone under every name.
  ghost predicate Guarded(
    job: Job, env: Env, place: Place, path: Path, top: bool, status: FileStatus, before: State, after: State,
    parts: seq<Part>, failed: bool)
  {
    if job.root == Protected(status.hostKey) then
      after == before && failed &&
      parts == [Diag(RootText(path)), Diag("chmod: use --no-preserve-root to override this failsafe\n")]
    else Applied(job, env, place, path, top, status, before, after, parts, failed)
  }

  // process_file(): what GNU does with a name according to what fts found. `seen` holds the directories
  // above the name.
  ghost predicate Processed(
    job: Job, env: Env, place: Place, path: Path, top: bool, seen: set<HostInodeKey>, found: Found,
    before: State, after: State, parts: seq<Part>, failed: bool)
  {
    match found
    case Unavailable(err) =>
      after == before && failed && parts == NotAccessed(job, path, Cannot("cannot access", path, err))
    case Dangling(link) =>
      if Links(job.raw) != Link then
        after == before && failed &&
        parts == NotAccessed(job, path, "chmod: cannot operate on dangling symlink " + Quoted(path) + "\n")
      else Guarded(job, env, place, path, top, link, before, after, parts, failed)
    case Present(status) =>
      if status.kind == SymlinkKind && Links(job.raw) == Referent then
        exists target: IOResult<FileStatus> ::
          Statted(env, before, place, true, target) &&
          if target.Err? then
            after == before && failed &&
            parts == NotAccessed(job, path, Cannot("cannot dereference", path, C.ResultErrno(target)))
          else Guarded(job, env, place, path, top, target.v, before, after, parts, failed)
      else if status.kind == DirectoryKind && status.hostKey in seen && Walk(job.raw) != FollowAll then
        after == before && failed && parts == [Diag(CycleText(path))]
      else Guarded(job, env, place, path, top, status, before, after, parts, failed)
  }

  // ===========================================================================
  // The walk
  // ===========================================================================

  // What chmod did with one name and everything below it: the states before and after, what it printed,
  // whether something failed, and the visits below.
  datatype Visit = Visit(before: State, after: State, parts: seq<Part>, failed: bool, children: seq<Visit>)

  // Each visit starts in the state that the one before it left.
  ghost predicate Linked(before: State, after: State, visits: seq<Visit>)
  {
    if visits == [] then after == before
    else
      visits[0].before == before && visits[|visits| - 1].after == after &&
      forall k | 0 < k < |visits| :: visits[k].before == visits[k - 1].after
  }

  function Printouts(visits: seq<Visit>): seq<Part>
  {
    Sequences.Concat(seq(|visits|, i requires 0 <= i < |visits| => visits[i].parts))
  }

  predicate AnyFailed(visits: seq<Visit>)
  {
    exists i | 0 <= i < |visits| :: visits[i].failed
  }

  function ChildPath(parent: Path, name: string): Path
  {
    parent + (if |parent| > 0 && parent[|parent| - 1] == '/' then "" else "/") + name
  }

  // fts keeps a directory open to reach its names. With -L it reaches them by their whole paths.
  function NamePlace(raw: ChmodCmdRaw, directory: int, path: Path, name: string): Place
  {
    if Walk(raw) == FollowAll then AtCwd(ChildPath(path, name)) else Member(directory, name)
  }

  // With -R, fts descends into a directory unless it is one of the directories above it, or "/".
  predicate Descends(job: Job, found: Found, seen: set<HostInodeKey>)
  {
    job.raw.recursive && found.Present? && found.status.kind == DirectoryKind &&
    found.status.hostKey !in seen && job.root != Protected(found.status.hostKey)
  }

  ghost function Unreadable(job: Job, path: Path, err: int): seq<Part>
  {
    NotAccessed(job, path, Cannot("cannot read directory", path, err))
  }

  // A read that fails after some names is reported after them.
  ghost function Unfinished(job: Job, path: Path, err: int): seq<Part>
  {
    NotAccessed(job, path, "chmod: " + Quote.SpecQuoteFBytes(Utf8.Encode(path)) + ": " + Reason(err) + "\n")
  }

  // fts_read() and process_file() for one name. A directory gets its new mode before fts opens it.
  ghost predicate Visited(
    job: Job, env: Env, place: Place, path: Path, top: bool, seen: set<HostInodeKey>, visit: Visit)
    decreases visit, 2
  {
    exists found: Found, applied: State, parts: seq<Part>, failed: bool ::
      Examined(env, visit.before, place, Walk(job.raw) == FollowAll || (Walk(job.raw) == FollowOperands && top),
               found) &&
      Processed(job, env, place, path, top, seen, found, visit.before, applied, parts, failed) &&
      if !Descends(job, found, seen) then visit == Visit(visit.before, applied, parts, failed, [])
      else Entered(job, env, place, path, seen + {found.status.hostKey}, applied, parts, failed, visit)
  }

  // The directory is opened and all its names are read before the first of them is visited. With -L it
  // is closed before the visits, and otherwise after them. `own` is what was printed for the directory
  // itself.
  ghost predicate Entered(
    job: Job, env: Env, place: Place, path: Path, seen: set<HostInodeKey>, applied: State, own: seq<Part>,
    ownFailed: bool, visit: Visit)
    decreases visit, 1
  {
    exists handle: int, err: int, inside: State ::
      Opened(env, applied, place, inside, handle, err) &&
      if err != 0 then
        visit == Visit(visit.before, inside, own + Unreadable(job, path, err), true, [])
      else
        exists names: seq<string>, readError: int, listed: State ::
          Listed(env, inside, handle, names, readError, listed) &&
          if readError != 0 && names == [] then
            Closed(env, listed, handle, visit.after) && visit.children == [] && visit.failed &&
            visit.parts == own + Unreadable(job, path, readError)
          else
            exists entered: State, walked: State ::
              (if Walk(job.raw) == FollowAll then Closed(env, listed, handle, entered) && walked == visit.after
               else entered == listed && Closed(env, walked, handle, visit.after)) &&
              Members(job, env, handle, path, names, seen, entered, walked, visit) &&
              visit.parts ==
              own + Printouts(visit.children) + (if readError != 0 then Unfinished(job, path, readError) else []) &&
              visit.failed == (ownFailed || AnyFailed(visit.children) || readError != 0)
  }

  ghost predicate Members(
    job: Job, env: Env, handle: int, path: Path, names: seq<string>, seen: set<HostInodeKey>, before: State,
    after: State, visit: Visit)
    decreases visit, 0
  {
    |visit.children| == |names| && Linked(before, after, visit.children) &&
    forall i | 0 <= i < |visit.children| ::
      Visited(job, env, NamePlace(job.raw, handle, path, names[i]), ChildPath(path, names[i]), false, seen,
              visit.children[i])
  }

  // ===========================================================================
  // The run
  // ===========================================================================

  // fts drops repeated slashes at the end of an operand, but keeps "//" as it is.
  ghost predicate OperandPath(operand: string, path: Path)
  {
    if |operand| <= 2 then path == operand
    else
      path <= operand && (forall i | |path| <= i < |operand| :: operand[i] == '/') &&
      (path != operand ==> path != "" && path[|path| - 1] == '/') &&
      !(|path| > 1 && path[|path| - 1] == '/' && path[|path| - 2] == '/')
  }

  // The operands are walked one after another; a failure does not stop the next one.
  ghost predicate Walked(job: Job, env: Env, before: State, after: State, report: Report)
  {
    exists visits: seq<Visit> ::
      |visits| == |Files(job.raw)| && Linked(before, after, visits) &&
      (forall i | 0 <= i < |visits| ::
         exists path: Path ::
           OperandPath(Files(job.raw)[i], path) && Visited(job, env, AtCwd(path), path, true, {}, visits[i])) &&
      report == Report(Printouts(visits), if AnyFailed(visits) then 1 else 0)
  }

  // With -R and --preserve-root, GNU reads the identity of "/" before the operands.
  ghost predicate Guard(
    env: Env, raw: ChmodCmdRaw, change: Mode.Change, umask: bv32, before: State, after: State, report: Report)
  {
    if raw.recursive && raw.preserveRoot then
      exists root: IOResult<FileStatus> ::
        Statted(env, before, AtCwd("/"), false, root) &&
        if root.Err? then
          after == before &&
          report == Rejected(Cannot("failed to get attributes of", "/", C.ResultErrno(root)), 1)
        else Walked(Job(raw, change, umask, Protected(root.v.hostKey)), env, before, after, report)
    else Walked(Job(raw, change, umask, Unprotected), env, before, after, report)
  }

  // The change that the --reference file or the MODE asks for, or the diagnostic that rejects it.
  datatype Choice = Chose(change: Mode.Change) | Refused(diagnostic: Bytes)

  ghost predicate Chosen(env: Env, raw: ChmodCmdRaw, s: State, choice: Choice)
    requires raw.reference.Some? || raw.modeOptions != [] || raw.operands != []
  {
    match raw.reference
    case Some(file) =>
      exists status: IOResult<FileStatus> ::
        Statted(env, s, AtCwd(file), true, status) &&
        choice ==
        if status.Err? then Refused(Cannot("failed to get attributes of", file, C.ResultErrno(status)))
        else Chose(Mode.Copied(status.v.mode))
    case None =>
      var text := ModeString(raw);
      (choice == Refused(InvalidModeText(text)) && forall e: Mode.Expression :: Mode.Render(e) != text) ||
      exists e: Mode.Expression :: Mode.Render(e) == text && choice == Chose(Mode.Stated(e))
  }

  // The checks of main() in their order, then the walk.
  ghost predicate Ran(env: Env, raw: ChmodCmdRaw, umask: bv32, before: State, after: State, report: Report)
  {
    match raw.mode
    case ModeHelp => after == before && report == Printed(HelpText(), 0)
    case ModeVersion => after == before && report == Printed(VersionText(), 0)
    case ModeRun =>
      if raw.recursive && Walk(raw) == FollowNone && raw.dereference == Referent then
        after == before && report == Rejected("chmod: -R --dereference requires either -H or -L\n", 1)
      else if raw.reference.Some? && raw.modeOptions != [] then
        after == before &&
        report ==
        Rejected("chmod: cannot combine mode and --reference options\n" + CliText.TryHelpText("chmod"), 1)
      else if Files(raw) == [] then
        after == before && report == Rejected(MissingOperandText(raw), 1)
      else
        exists choice: Choice ::
          Chosen(env, raw, before, choice) &&
          if choice.Refused? then after == before && report == Rejected(choice.diagnostic, 1)
          else Guard(env, raw, choice.change, umask, before, after, report)
  }

  // The effect on the file system and what chmod prints.
  twostate predicate PreparedSpec(raw: ChmodCmdRaw, io: BenchIO.IO, report: Report)
    reads io.fsRegion, io.directoryStateRegion
  {
    Ran(Env(old(io.now()), old(io.trustedNativeFailures()), io.statusObservations(), old(io.directoryObservations())),
        raw, old(io.umask()), State(old(io.fs()), Uncounted(old(io.cwdContext()))),
        State(io.fs(), Uncounted(io.cwdContext())), report)
  }

  twostate predicate Spec(raw: ChmodCmdRaw, io: BenchIO.IO, exit: int)
    reads io.fsRegion, io.directoryStateRegion, io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  }
}
