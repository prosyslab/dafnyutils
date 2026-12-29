include "../../../core/IOContract.dfy"
include "../../../core/Utf8.dfy"

// Which name of the working directory pwd prints, or why it finds none.
module PwdDirectorySpec {
  import W = BenchWorld
  import C = IOContract
  import Errno = Errnos
  import Utf8 = Utf8Semantics

  // What the system holds when pwd starts. Directory operations answer through `answers`, stat calls
  // through `times` and `failures`. `history` holds the states of the file system after the calls that may
  // have changed a directory entry; a listing compares itself with them.
  datatype Machine = Machine(
    ghost fs: W.FileSystem, ghost tree: W.LiveDirectoryTopology, ghost here: W.DirectoryPosition,
    ghost answers: W.DirectoryObservations, ghost times: W.StatusTimeObservations,
    ghost failures: W.NativeFailureRequest -> int, ghost history: seq<W.InodeFileSystemData>)

  // A parent directory is named by its height above the working directory: "..", "../..", and so on.
  type Height = h: nat | h >= 1 witness 1

  function ParentArgumentText(height: Height): string
  {
    seq(3 * height - 1, i => if i % 3 == 2 then '/' else '.')
  }

  datatype ParentCause =
    OpenFailed(err: int) | ChdirFailed(err: int) | StatusFailed(err: int) | ReadFailed(err: int) | EntryMissing

  datatype RecoveryFailure =
    | MemoryExhausted
    | RootAttributesFailed(err: int)
    | CurrentDirectoryStatusFailed(err: int)
    | ParentFailed(height: Height, cause: ParentCause)

  datatype DirectoryOutcome = DirectoryRecovered(directory: string) | DirectoryFailed(failure: RecoveryFailure)

  // ": " and the text of errno end a diagnostic of error(3).
  ghost function CauseText(err: int): W.Bytes
  {
    ": " + Utf8.Encode(C.CLocaleErrnoTextResult(err)) + "\n"
  }

  ghost function DiagnosticText(failure: RecoveryFailure): W.Bytes
  {
    match failure
    case MemoryExhausted => "pwd: memory exhausted\n"
    case RootAttributesFailed(err) => "pwd: failed to get attributes of " + C.QuoteafPathResult("/") + CauseText(err)
    case CurrentDirectoryStatusFailed(err) => "pwd: failed to stat " + C.QuoteafPathResult(".") + CauseText(err)
    case ParentFailed(height, cause) =>
      var parent := C.QuoteArgumentResult(Utf8.Encode(ParentArgumentText(height)));
      match cause
      case OpenFailed(err) => "pwd: cannot open directory " + parent + CauseText(err)
      case ChdirFailed(err) => "pwd: failed to chdir to " + parent + CauseText(err)
      case StatusFailed(err) => "pwd: failed to stat " + parent + CauseText(err)
      case ReadFailed(err) => "pwd: reading directory " + parent + CauseText(err)
      case EntryMissing => "pwd: couldn't find directory entry in " + parent + " with matching i-node\n"
  }

  // `request` fits the state of the process: it is about the files of the machine and it names the working
  // directory as the file system does (or as at the start). pwd changes no entry: opening a listing and reading
  // it see the history of the start, and a listing that is read was opened after the last state in it.
  ghost predicate Fits(machine: Machine, request: W.DirectoryRequest)
  {
    request.fs.namespace == machine.fs.namespace && request.fs.inodes == machine.fs.inodes &&
    (C.WorkingDirectoryAgreesFields(request) ||
     (request.position == machine.here && request.fs.cwd == machine.fs.cwd)) &&
    request.namespaceHistory ==
    (if request.operation == W.DirectoryReadNext || request.operation == W.DirectoryOpenParent
     then machine.history else []) &&
    (request.operation == W.DirectoryReadNext && request.handle in request.capabilities ==>
       request.capabilities[request.handle].openedVersion == |machine.history|)
  }

  // `request` is about the directory `place`, and a handle or descriptor in it belongs to an open listing.
  // Reading, describing and closing a listing are about the listed directory, and fstat is about the directory
  // of its descriptor, wherever pwd stands. fchdir moves from `place` into the listing of its parent. The other
  // calls act at the working directory.
  ghost predicate Concerns(request: W.DirectoryRequest, place: W.DirectoryPosition)
  {
    match request.operation
    case DirectoryReadNext | DirectoryGetDescriptor | DirectoryClose =>
      request.handle in request.capabilities && request.capabilities[request.handle].position == place
    case DirectoryFstat =>
      exists handle | handle in request.capabilities ::
        request.capabilities[handle].descriptor == [request.fd] && request.capabilities[handle].position == place
    case DirectoryFchdir =>
      request.position == place && place in request.topology.nodes &&
      exists handle | handle in request.capabilities ::
        request.capabilities[handle].descriptor == [request.fd] &&
        request.capabilities[handle].position == request.topology.nodes[place].parent
    case _ => request.position == place
  }

  // `request` asks for `operation` on the directory `place`, `name` being the entry that lstat examines,
  // and the system answers it with `response`.
  ghost predicate Answers(machine: Machine, request: W.DirectoryRequest, operation: W.DirectoryOperation,
                          place: W.DirectoryPosition, name: string, response: W.DirectoryResponse)
  {
    request.operation == operation && Concerns(request, place) && request.name == name &&
    request.topology == machine.tree && Fits(machine, request) && machine.answers(request) == response &&
    C.DirectoryResponseFields(request, response)
  }

  // The system gives this answer to such a request. Which request of that kind it was does not matter.
  ghost predicate Answered(machine: Machine, operation: W.DirectoryOperation, place: W.DirectoryPosition,
                           name: string, response: W.DirectoryResponse)
  {
    exists request: W.DirectoryRequest :: Answers(machine, request, operation, place, name, response)
  }

  // The operation fails with the errno `err`.
  ghost predicate Refused(machine: Machine, operation: W.DirectoryOperation, place: W.DirectoryPosition,
                          name: string, err: int)
  {
    err != 0 && exists response: W.DirectoryResponse ::
      Answered(machine, operation, place, name, response) && response.err == err
  }

  // A stat call for `path` gives `result`.
  ghost predicate StatusAnswered(machine: Machine, path: W.Path, follow: bool, result: W.IOResult<W.FileStatus>)
  {
    exists before: nat, after: nat ::
      C.GetFileStatusSpec(machine.times, machine.failures, before, after, machine.fs, path, follow,
                          result.Ok?, C.ResultValue(result, W.DEFAULT_FILE_STATUS), C.ResultErrno(result))
  }

  // An absolute name without "." and ".." components.
  predicate LogicalTextFields(pwd: string)
  {
    W.IsAbsolutePath(pwd) &&
    var components := W.SplitSegments(W.StripLeadingSlash(pwd), 0, 0);
    "." !in components && ".." !in components
  }

  // pwd -L takes the value of PWD (`accepted`) if its text qualifies and stat finds one file for it and ".".
  ghost predicate PwdExamined(machine: Machine, pwd: string, accepted: bool)
  {
    if !LogicalTextFields(pwd) then !accepted
    else
      exists named: W.IOResult<W.FileStatus> ::
        StatusAnswered(machine, pwd, true, named) &&
        if named.Err? then !accepted
        else
          exists dot: W.DirectoryResponse ::
            Answered(machine, W.DirectoryCurrentStatus, machine.here, "", dot) &&
            accepted == (dot.err == 0 && dot.status.hostKey == named.v.hostKey)
  }

  // pwd reads the inode number of an entry from the listing of its directory. It asks lstat when the entry
  // has none or the directory lies on another device than the child.
  predicate NeedsLstat(parent: W.FileStatus, entry: W.LiveDirectoryEntry, child: W.HostInodeKey)
  {
    entry.rawInode == 0 || parent.hostKey.device != child.device
  }

  // The entry of `parent` stands for the directory `child`.
  predicate EntryMatches(parent: W.FileStatus, entry: W.LiveDirectoryEntry, child: W.HostInodeKey)
  {
    if NeedsLstat(parent, entry, child) then
      entry.status.hostKey.inode == child.inode &&
      (parent.hostKey.device == child.device || entry.status.hostKey.device == child.device)
    else entry.rawInode == child.inode
  }

  // `below` is not the root, its parent is `above`, and `name` is an entry of `above` that matches it.
  ghost predicate NamedChild(tree: W.LiveDirectoryTopology, root: W.HostInodeKey,
                             above: W.DirectoryPosition, name: string, below: W.DirectoryPosition)
  {
    above in tree.nodes && below in tree.nodes &&
    tree.nodes[below].status.hostKey != root && tree.nodes[below].parent == above &&
    name in tree.nodes[above].entries &&
    EntryMatches(tree.nodes[above].status, tree.nodes[above].entries[name], tree.nodes[below].status.hostKey)
  }

  // `places` leads from a directory down to the working directory, and `names` are the names on the way.
  // Each level was entered and examined, and a listing of the directory above gave the name and then closed
  // without a failure.
  ghost predicate Ascent(machine: Machine, root: W.HostInodeKey,
                         places: seq<W.DirectoryPosition>, names: seq<string>)
  {
    |places| == |names| + 1 && places[|names|] == machine.here && places[0] in machine.tree.nodes &&
    (forall i: nat {:trigger names[i]} | i < |names| ::
       NamedChild(machine.tree, root, places[i], names[i], places[i + 1]) && Examines(machine, places[i + 1]) &&
       Listed(machine, places[i], machine.tree.nodes[places[i + 1]].status.hostKey, names[i], 0))
  }

  // None of the entries `names` of `above` stands for `child`, apart from entries that lstat cannot examine.
  ghost predicate NoneMatches(machine: Machine, above: W.DirectoryPosition, names: set<string>,
                              child: W.HostInodeKey)
    requires above in machine.tree.nodes
  {
    var parent := machine.tree.nodes[above];
    forall name | name in names && name in parent.entries &&
                  EntryMatches(parent.status, parent.entries[name], child) ::
      NeedsLstat(parent.status, parent.entries[name], child) &&
      exists err: int :: Refused(machine, W.DirectoryEntryLstat, above, name, err)
  }

  // `request` reads on in a listing of `above` that has given no entry for `child` so far: none of the names
  // that it is done with stands for `child`.
  ghost predicate StillSearched(machine: Machine, above: W.DirectoryPosition, child: W.HostInodeKey,
                                request: W.DirectoryRequest)
    requires above in machine.tree.nodes
  {
    request.handle in request.capabilities &&
    NoneMatches(machine, above,
                machine.tree.nodes[above].entries.Keys - request.capabilities[request.handle].remaining, child)
  }

  // The listing `handle` of `above` gives its first entry for `child`, which has the name `found`, or its end,
  // and then `found` is empty.
  ghost predicate ReadUpTo(machine: Machine, above: W.DirectoryPosition, child: W.HostInodeKey, handle: int,
                           found: string)
    requires above in machine.tree.nodes
  {
    var parent := machine.tree.nodes[above];
    exists request: W.DirectoryRequest, response: W.DirectoryResponse ::
      Answers(machine, request, W.DirectoryReadNext, above, "", response) && request.handle == handle &&
      StillSearched(machine, above, child, request) && response.err == 0 &&
      if response.read.DirectoryEnd? then found == ""
      else found == response.read.name && found in parent.entries &&
           EntryMatches(parent.status, parent.entries[found], child)
  }

  // Reading a listing of `above` fails with `err` before it gave an entry for `child`.
  ghost predicate ReadRefused(machine: Machine, above: W.DirectoryPosition, child: W.HostInodeKey, err: int)
    requires above in machine.tree.nodes
  {
    err != 0 &&
    exists request: W.DirectoryRequest, response: W.DirectoryResponse ::
      Answers(machine, request, W.DirectoryReadNext, above, "", response) && response.err == err &&
      StillSearched(machine, above, child, request)
  }

  // A listing of `above` was read up to `found`, and closing it answers with `err`.
  ghost predicate Listed(machine: Machine, above: W.DirectoryPosition, child: W.HostInodeKey, found: string,
                         err: int)
    requires above in machine.tree.nodes
  {
    exists request: W.DirectoryRequest, response: W.DirectoryResponse ::
      Answers(machine, request, W.DirectoryClose, above, "", response) && response.err == err &&
      ReadUpTo(machine, above, child, request.handle, found)
  }

  // The operation succeeds.
  ghost predicate Succeeds(machine: Machine, operation: W.DirectoryOperation, place: W.DirectoryPosition)
  {
    exists response: W.DirectoryResponse :: Answered(machine, operation, place, "", response) && response.err == 0
  }

  // The listing of `above` has no descriptor. Only then pwd calls chdir("..") instead of fchdir and stat(".")
  // instead of fstat.
  ghost predicate WithoutDescriptor(machine: Machine, above: W.DirectoryPosition)
  {
    exists err: int :: Refused(machine, W.DirectoryGetDescriptor, above, "", err)
  }

  // The steps that pwd takes from the directory `below` before it reads the listing of the parent: it opens
  // "..", enters it and examines it. Each is needed for the next one.
  ghost predicate Opens(machine: Machine, below: W.DirectoryPosition)
  {
    Succeeds(machine, W.DirectoryOpenParent, below)
  }

  ghost predicate Enters(machine: Machine, below: W.DirectoryPosition)
    requires below in machine.tree.nodes
  {
    var above := machine.tree.nodes[below].parent;
    Opens(machine, below) &&
    (Succeeds(machine, W.DirectoryFchdir, below) ||
     (WithoutDescriptor(machine, above) && Succeeds(machine, W.DirectoryChdirParent, below)))
  }

  ghost predicate Examines(machine: Machine, below: W.DirectoryPosition)
    requires below in machine.tree.nodes
  {
    var above := machine.tree.nodes[below].parent;
    Enters(machine, below) &&
    (Succeeds(machine, W.DirectoryFstat, above) ||
     (WithoutDescriptor(machine, above) && Succeeds(machine, W.DirectoryCurrentStatus, above)))
  }

  // The search stops between the directory `below` and its parent. The cause is the first step that fails. A
  // failed read counts only before the listing gave the entry, and a failed close only after the listing was
  // read up to the entry or to its end.
  ghost predicate ParentStops(machine: Machine, below: W.DirectoryPosition, cause: ParentCause)
    requires below in machine.tree.nodes
  {
    var above := machine.tree.nodes[below].parent;
    var child := machine.tree.nodes[below].status.hostKey;
    match cause
    case OpenFailed(err) => Refused(machine, W.DirectoryOpenParent, below, "", err)
    case ChdirFailed(err) =>
      Opens(machine, below) &&
      (Refused(machine, W.DirectoryFchdir, below, "", err) ||
       (WithoutDescriptor(machine, above) && Refused(machine, W.DirectoryChdirParent, below, "", err)))
    case StatusFailed(err) =>
      Enters(machine, below) &&
      (Refused(machine, W.DirectoryFstat, above, "", err) ||
       (WithoutDescriptor(machine, above) && Refused(machine, W.DirectoryCurrentStatus, above, "", err)))
    case ReadFailed(err) =>
      Examines(machine, below) && above in machine.tree.nodes &&
      (ReadRefused(machine, above, child, err) ||
       (err != 0 && exists found: string :: Listed(machine, above, child, found, err)))
    case EntryMissing =>
      Examines(machine, below) && above in machine.tree.nodes && Listed(machine, above, child, "", 0) &&
      NoneMatches(machine, above, machine.tree.nodes[above].entries.Keys, child)
  }

  // The search needs the identity of "/", which is `root`, and that of the working directory.
  ghost predicate SearchStarted(machine: Machine, root: W.HostInodeKey)
  {
    (exists status: W.IOResult<W.FileStatus> ::
       StatusAnswered(machine, "/", false, status) && status.Ok? && status.v.hostKey == root) &&
    exists dot: W.DirectoryResponse ::
      Answered(machine, W.DirectoryCurrentStatus, machine.here, "", dot) && dot.err == 0
  }

  // The search of pwd after getcwd has failed: from the working directory up to the root, taking each name
  // from the listing of the parent.
  ghost predicate Searched(machine: Machine, outcome: DirectoryOutcome)
  {
    match outcome
    case DirectoryRecovered(directory) =>
      exists root: W.HostInodeKey, places: seq<W.DirectoryPosition>, names: seq<string> ::
        SearchStarted(machine, root) && Ascent(machine, root, places, names) &&
        machine.tree.nodes[places[0]].status.hostKey == root && directory == W.BuildPath(true, names)
    case DirectoryFailed(failure) =>
      match failure
      case MemoryExhausted => false
      case RootAttributesFailed(err) =>
        exists status: W.IOResult<W.FileStatus> ::
          StatusAnswered(machine, "/", false, status) && status.Err? && C.ResultErrno(status) == err
      case CurrentDirectoryStatusFailed(err) =>
        (exists status: W.IOResult<W.FileStatus> ::
           StatusAnswered(machine, "/", false, status) && status.Ok?) &&
        Refused(machine, W.DirectoryCurrentStatus, machine.here, "", err)
      case ParentFailed(height, cause) =>
        exists root: W.HostInodeKey, places: seq<W.DirectoryPosition>, names: seq<string> ::
          SearchStarted(machine, root) && Ascent(machine, root, places, names) && |names| + 1 == height &&
          machine.tree.nodes[places[0]].status.hostKey != root && ParentStops(machine, places[0], cause)
  }

  // The name that pwd -P prints: what getcwd returns or, if getcwd fails for another reason than memory,
  // what the search finds.
  ghost predicate PhysicalOutcome(machine: Machine, outcome: DirectoryOutcome)
  {
    exists direct: W.DirectoryResponse ::
      Answered(machine, W.DirectoryGetCwd, machine.here, "", direct) &&
      if direct.err == 0 then direct.path == machine.fs.cwd && outcome == DirectoryRecovered(direct.path)
      else if direct.err == Errno.ENOMEM then outcome == DirectoryFailed(MemoryExhausted)
      else Searched(machine, outcome)
  }

  // With -L the accepted value of PWD is the answer. Otherwise the directory is the physical one.
  ghost predicate DirectorySelected(machine: Machine, logical: bool, env: map<string, string>,
                                    outcome: DirectoryOutcome)
  {
    (logical && "PWD" in env && PwdExamined(machine, env["PWD"], true) && outcome == DirectoryRecovered(env["PWD"]))
    || ((logical && "PWD" in env ==> PwdExamined(machine, env["PWD"], false)) && PhysicalOutcome(machine, outcome))
  }
}
