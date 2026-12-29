include "Result.dfy"

module BenchWorld {
  import opened R = Results
  type Path = string
  type Bytes = RawBytes

  // Utility-visible file contents, stdin and stdout are binary. Paths and arguments retain text.
  type RawByte = value: char | (value as int) < 256 witness '\0'
  type RawBytes = seq<RawByte>

  /** What standard input still holds and the moment of the next input call. Every
    *  read of standard input or of a file advances `moment`, so two calls never
    *  share one request: a pipe, a terminal or a device may answer differently. */
  datatype InputState = InputState(bytes: Bytes, moment: nat)

  // Request-bound logical stream results. Library adapters may perform several
  // native reads or writes, but successful prefixes and the terminal errno stay
  // observable to utility code.
  datatype StandardStream = StandardInput | StandardOutput

  // The file behind a standard descriptor. `position` is the offset of the next
  // byte read from standard input or written to standard output: the end of the
  // file in append mode.
  datatype StreamPosition = Unseekable | AtOffset(offset: nat)
  datatype StandardFile = StandardFile(kind: FileKind, hostKey: HostInodeKey, position: StreamPosition)

  datatype TrustedStreamRequest =
    | StreamReadFile(preFs: FileSystem, preInput: InputState, path: Path)
    | StreamOpenReadFile(preFs: FileSystem, preInput: InputState, path: Path)
    | StreamReadStdinChunk(preInput: InputState, limit: nat)
    | StreamStandardFile(preInput: InputState, preStdout: Bytes, preStderr: Bytes, stream: StandardStream)
    | StreamWriteStdout(preStdout: Bytes, requested: Bytes)
    | StreamWriteStderr(preStderr: Bytes, requested: Bytes)

  datatype TrustedStreamResult =
    | StreamReadFileResult(data: Bytes, err: int, stage: FileReadStage)
    | StreamReadStdinResult(data: Bytes, postInput: InputState, err: int)
    | StreamWriteResult(committed: nat, postOutput: Bytes, err: int)
    | StreamStandardFileResult(file: StandardFile, err: int)

  datatype FileReadStage = ReadSucceeded | OpenFailed | ReadFailed | CloseFailed
  datatype FileWriteStage = WriteSucceeded | WriteOpenFailed | WriteFailed | WriteCloseFailed
  datatype FileTimes = FileTimes(
    atimeSec: int,
    atimeNsec: int,
    mtimeSec: int,
    mtimeNsec: int,
    ctimeSec: int,
    ctimeNsec: int
  )

  // What one status call may report differently from the next: the times, the
  // allocated blocks, and for a directory its link count and size. It also gives
  // the device number, which no inode record holds.
  datatype StatusSample = StatusSample(
    times: FileTimes, allocatedBlocks: nat, linkCount: nat, size: nat, deviceNumber: nat)

  // Every status operation has its own ordinal, including failed operations.
  // The immutable provider contains the sample of that occurrence; equal path
  // requests need not observe equal samples.
  type StatusTimeObservations = (nat, FileSystem, Path, bool) -> StatusSample

  // Parsed commands are unbound until execution supplies its observation input.
  // This ghost context is never an alternative executable status API.
  datatype StatusObservationContext =
    | UnboundStatusObservations
    | BoundStatusObservations(observations: StatusTimeObservations, firstStatus: nat, failures: (NativeFailureRequest) -> int)

  datatype TimestampUpdate =
    | Current
    | Keep
    | Exact(sec: int, nsec: int)

  datatype TimeParseRequest =
    | TimestampParseRequest(text: string, referenceSec: int, referenceNsec: int)
    | DateParseRequest(text: string, referenceSec: int, referenceNsec: int)

  datatype ParsedTimeResult = ParsedTimeResult(ok: bool, sec: int, nsec: int)

  datatype AccessModificationTimes = AccessModificationTimes(
    atimeSec: int,
    atimeNsec: int,
    mtimeSec: int,
    mtimeNsec: int
  )

  datatype StdoutTimestampState =
    | StdoutTimestampAvailable(times: AccessModificationTimes)
    | StdoutTimestampUnavailable(err: int)

  datatype Ownership = Ownership(uid: nat, gid: nat)

  // High-level storage projection used by utilities such as du and stat.
  datatype StorageInfo = StorageInfo(
    size: nat,
    allocatedBlocks: nat,
    preferredIoBlockBytes: nat
  )

  datatype ProcessCredentials = ProcessCredentials(
    effectiveUid: nat,
    effectiveGid: nat
  )

  datatype SpecialNodeKind =
    | FifoNode
    | BlockDeviceNode
    | CharacterDeviceNode

  datatype SyncMode =
    | SyncDataOnly
    | SyncDataAndMetadata
    | SyncContainingFilesystem
    | SyncAllFilesystems

  datatype SyncTarget =
    | AllSyncTargets
    | PathSyncTarget(path: Path)

  datatype FsNode =
    | Regular(data: Bytes, mode: bv32, times: FileTimes, ext: map<string, string>)
    | Directory(mode: bv32, times: FileTimes, ext: map<string, string>)
    | Symlink(target: Path, mode: bv32, times: FileTimes, ext: map<string, string>)
    | Inaccessible(ext: map<string, string>)

  type FileSystem = InodeFileSystem

  // Request-bound observations supplied by the trusted filesystem boundary.
  // Every request contains its complete prestate and every result contains the
  // complete poststate, including read-only queries whose poststate is unchanged.
  datatype TrustedFilesystemRequest =
    | FilesystemQuery(preFs: FileSystem, path: Path, followSymlink: bool)
    | FilesystemCreate(preFs: FileSystem, path: Path, now: int)
    | FilesystemSetTimes(
        preFs: FileSystem,
        path: Path,
        followSymlink: bool,
        now: int,
        atime: TimestampUpdate,
        mtime: TimestampUpdate
      )
    | FilesystemCreateDirectory(
        preFs: FileSystem,
        path: Path,
        requestedMode: bv32,
        umask: bv32,
        now: int
      )
    | FilesystemRemoveDirectory(preFs: FileSystem, path: Path, now: int)
    | FilesystemCreateHardLink(
        preFs: FileSystem,
        source: Path,
        hardLinkTarget: Path,
        now: int,
        followSource: bool
      )
    | FilesystemUnlink(preFs: FileSystem, path: Path, now: int)
    | FilesystemTruncate(preFs: FileSystem, path: Path, size: nat, now: int)
    | FilesystemWrite(
        preFs: FileSystem, path: Path, data: Bytes, now: int,
        umask: bv32, credentials: ProcessCredentials,
        requestedCreateMode: bv32
      )
    | FilesystemAppend(
        preFs: FileSystem, path: Path, data: Bytes, now: int,
        umask: bv32, credentials: ProcessCredentials
      )
    | FilesystemCreateSpecialNode(
        preFs: FileSystem,
        path: Path,
        kind: SpecialNodeKind,
        requestedMode: bv32,
        major: nat,
        minor: nat,
        umask: bv32,
        now: int
      )
    | FilesystemSync(preFs: FileSystem, syncTarget: SyncTarget, mode: SyncMode)

  datatype TrustedFilesystemResult = TrustedFilesystemResult(
    ok: bool,
    err: int,
    postFs: FileSystem,
    writeCommitted: nat,
    writeStage: FileWriteStage
  )

  datatype MetadataQueryKind = ModeQuery | DirectoryQuery | SymlinkQuery
  datatype NativeFailureRequest =
    | StatusAtDirRequest(ordinal: nat, preFs: FileSystem, context: CwdContext, handle: int, path: Path, follow: bool)
    | SetModeAtDirRequest(preFs: FileSystem, now: int, context: CwdContext, handle: int, path: Path, follow: bool, mode: bv32)
    | OpenDirectoryAtDirRequest(preFs: FileSystem, context: CwdContext, handle: int, path: Path, includeDots: bool)
    | StatusAtCwdRequest(ordinal: nat, preFs: FileSystem, context: CwdContext, path: Path, follow: bool)
    | ReadLinkAtCwdRequest(preFs: FileSystem, context: CwdContext, path: Path)
    | SetModeAtCwdRequest(preFs: FileSystem, context: CwdContext, now: int, path: Path, follow: bool, mode: bv32)
    | OpenDirectoryAtCwdRequest(preFs: FileSystem, context: CwdContext, path: Path, includeDots: bool)
    | CapabilityStatusRequest(ordinal: nat, preFs: FileSystem, context: CwdContext, handle: int)
    | StatusRequest(ordinal: nat, preFs: FileSystem, path: Path, follow: bool)
    | MetadataQueryRequest(preFs: FileSystem, path: Path, follow: bool, kind: MetadataQueryKind)
    | ReadLinkRequest(preFs: FileSystem, path: Path)
    | ResolveIdentityRequest(preFs: FileSystem, path: Path)
    | CreateSymlinkRequest(preFs: FileSystem, now: int, path: Path, target: Path)
    | DeletePathRequest(preFs: FileSystem, path: Path)
    | SetModeRequest(preFs: FileSystem, now: int, path: Path, follow: bool, mode: bv32)
    | RenameRequest(preFs: FileSystem, now: int, source: Path, target: Path)
    | StdoutTimesRequest(before: StdoutTimestampState, now: int, atime: TimestampUpdate, mtime: TimestampUpdate)
    | OpenDirectoryStatusRequest(ordinal: nat, preFs: FileSystem, handles: map<int, DirHandleState>, handle: int)
    | OpenDirectoryRequest(preFs: FileSystem, handles: map<int, DirHandleState>, path: Path, includeDots: bool)
    | ReadDirectoryRequest(preFs: FileSystem, handles: map<int, DirHandleState>, handle: int)
    | CloseDirectoryRequest(handles: map<int, DirHandleState>, handle: int)
      // Not a failure: the observed value for the successful mode change `call` is 0 when
      // the requested mode was applied, and another number when set-group-ID was dropped.
    | AppliedModeRequest(call: NativeFailureRequest)

  datatype DirEntry =
    | DirEntry(name: string, isDir: bool, isSymlink: bool)

  // Native directory entry type, including an explicit value for DT_UNKNOWN
  // and host types that have no corresponding FileKind in this model.
  datatype DirectoryEntryKind =
    UnknownDirentKind |
    RegularDirentKind |
    DirectoryDirentKind |
    SymlinkDirentKind |
    FifoDirentKind |
    BlockDeviceDirentKind |
    CharacterDeviceDirentKind |
    SocketDirentKind

  datatype DirHandleState =
    | DirHandleState(path: Path, remaining: set<DirEntry>)
    | DotDirHandleState(path: Path, remaining: set<DirEntry>)

  const ALL_MODE_BITS: bv32 := 4095 as bv32
  const DEFAULT_FILE_MODE: bv32 := 420 as bv32
  const CREATE_FILE_MODE: bv32 := 438 as bv32
  const DEFAULT_SYMLINK_MODE: bv32 := 511 as bv32
  const OWNER_EXECUTE_MODE_BIT: bv32 := 64 as bv32
  const SET_GROUP_ID_MODE_BIT: bv32 := 1024 as bv32
  const SYMLINK_MAX_DEPTH: nat := 40
  const BV32_MOD: int := 4294967296
  const DEFAULT_FILE_TIMES: FileTimes := FileTimes(0, 0, 0, 0, 0, 0)
  const DEFAULT_OWNERSHIP: Ownership := Ownership(0, 0)
  const DEFAULT_IO_BLOCK_BYTES: nat := 4096
  const STAT_BLOCK_BYTES: nat := 512
  function NodeMode(node: FsNode): bv32
  {
    match node
    case Regular(_, mode, _, _) => NormalizeMode(mode)
    case Directory(mode, _, _) => NormalizeMode(mode)
    case Symlink(_, mode, _, _) => NormalizeMode(mode)
    case Inaccessible(_) => 0 as bv32
  }

  function NodeTimes(node: FsNode): FileTimes
  {
    match node
    case Regular(_, _, times, _) => times
    case Directory(_, times, _) => times
    case Symlink(_, _, times, _) => times
    case Inaccessible(_) => DEFAULT_FILE_TIMES
  }

  function NormalizeMode(mode: bv32): bv32
  {
    mode & ALL_MODE_BITS
  }

  function WithNodeMode(node: FsNode, mode: bv32): FsNode
  {
    var next := NormalizeMode(mode);
    match node
    case Regular(data, _, times, ext) => Regular(data, next, times, ext)
    case Directory(_, times, ext) => Directory(next, times, ext)
    case Symlink(target, _, times, ext) => Symlink(target, next, times, ext)
    case Inaccessible(ext) => Inaccessible(ext)
  }

  function WithNodeTimes(node: FsNode, times: FileTimes): FsNode
  {
    match node
    case Regular(data, mode, _, ext) => Regular(data, mode, times, ext)
    case Directory(mode, _, ext) => Directory(mode, times, ext)
    case Symlink(target, mode, _, ext) => Symlink(target, mode, times, ext)
    case Inaccessible(ext) => Inaccessible(ext)
  }

  function WithNodeChangeTime(node: FsNode, sec: int, nsec: int): FsNode
  {
    var before := NodeTimes(node);
    WithNodeTimes(node, FileTimes(
                    before.atimeSec, before.atimeNsec,
                    before.mtimeSec, before.mtimeNsec,
                    sec, nsec
                  ))
  }

  function WithNodeModificationAndChangeTime(
    node: FsNode,
    sec: int,
    nsec: int
  ): FsNode
  {
    var before := NodeTimes(node);
    WithNodeTimes(node, FileTimes(
                    before.atimeSec, before.atimeNsec,
                    sec, nsec,
                    sec, nsec
                  ))
  }

  function ToRegularNode(node: FsNode, data: Bytes): FsNode
  {
    match node
    case Regular(_, mode, times, ext) => Regular(data, mode, times, ext)
    case Directory(mode, times, ext) => Regular(data, mode, times, ext)
    case Symlink(_, mode, times, ext) => Regular(data, mode, times, ext)
    case Inaccessible(ext) => Regular(data, 0 as bv32, DEFAULT_FILE_TIMES, ext)
  }

  function IsOctalDigit(c: char): bool
  {
    '0' <= c <= '7'
  }

  function CharToDigit(c: char): int
    requires '0' <= c <= '7'
  {
    (c as int) - ('0' as int)
  }

  function AllOctalDigits(text: string, i: nat): bool
    decreases |text| - i
  {
    if i >= |text| then
      true
    else if !IsOctalDigit(text[i]) then
      false
    else
      AllOctalDigits(text, i + 1)
  }

  function OctalValue(text: string, i: nat, acc: int): int
    requires i <= |text|
    requires AllOctalDigits(text, i)
    decreases |text| - i
  {
    if i >= |text| then
      acc
    else
      OctalValue(text, i + 1, acc * 8 + CharToDigit(text[i]))
  }

  function ToBv32(x: int): bv32
  {
    ((x % BV32_MOD + BV32_MOD) % BV32_MOD) as bv32
  }

  predicate NodeShapeUnchangedExceptMode(before: FsNode, after: FsNode)
  {
    match (before, after)
    case (Regular(data, _, times, ext), Regular(data2, _, times2, ext2)) =>
      data == data2 &&
      times.atimeSec == times2.atimeSec &&
      times.atimeNsec == times2.atimeNsec &&
      times.mtimeSec == times2.mtimeSec &&
      times.mtimeNsec == times2.mtimeNsec &&
      ext == ext2
    case (Directory(_, times, ext), Directory(_, times2, ext2)) =>
      times.atimeSec == times2.atimeSec &&
      times.atimeNsec == times2.atimeNsec &&
      times.mtimeSec == times2.mtimeSec &&
      times.mtimeNsec == times2.mtimeNsec &&
      ext == ext2
    case (Symlink(target, _, times, ext), Symlink(target2, _, times2, ext2)) =>
      target == target2 &&
      times.atimeSec == times2.atimeSec &&
      times.atimeNsec == times2.atimeNsec &&
      times.mtimeSec == times2.mtimeSec &&
      times.mtimeNsec == times2.mtimeNsec &&
      ext == ext2
    case (Inaccessible(ext), Inaccessible(ext2)) =>
      ext == ext2
    case _ => false
  }

  ghost predicate FileSystemTopologyUnchangedExceptMode(
    before: FileSystem,
    after: FileSystem
  )
  {
    before.namespace == after.namespace &&
    before.cwd == after.cwd &&
    before.removedChain == after.removedChain &&
    before.inodes.Keys == after.inodes.Keys &&
    forall id | id in before.inodes.Keys ::
      before.inodes[id].hostKey == after.inodes[id].hostKey &&
      before.inodes[id].links == after.inodes[id].links &&
      before.inodes[id].ownership == after.inodes[id].ownership &&
      before.inodes[id].storage == after.inodes[id].storage &&
      NodeShapeUnchangedExceptMode(
        before.inodes[id].node,
        after.inodes[id].node
      )
  }

  predicate NodeShapeUnchangedExceptTimes(before: FsNode, after: FsNode)
  {
    match (before, after)
    case (Regular(data, mode, _, ext), Regular(data2, mode2, _, ext2)) =>
      data == data2 && mode == mode2 && ext == ext2
    case (Directory(mode, _, ext), Directory(mode2, _, ext2)) =>
      mode == mode2 && ext == ext2
    case (Symlink(target, mode, _, ext), Symlink(target2, mode2, _, ext2)) =>
      target == target2 && mode == mode2 && ext == ext2
    case (Inaccessible(ext), Inaccessible(ext2)) =>
      ext == ext2
    case _ => false
  }

  ghost predicate FileSystemTopologyUnchangedExceptTimes(
    before: FileSystem,
    after: FileSystem
  )
  {
    before.namespace == after.namespace &&
    before.cwd == after.cwd &&
    before.removedChain == after.removedChain &&
    before.inodes.Keys == after.inodes.Keys &&
    forall id | id in before.inodes.Keys ::
      before.inodes[id].hostKey == after.inodes[id].hostKey &&
      before.inodes[id].links == after.inodes[id].links &&
      before.inodes[id].ownership == after.inodes[id].ownership &&
      before.inodes[id].storage == after.inodes[id].storage &&
      NodeShapeUnchangedExceptTimes(
        before.inodes[id].node,
        after.inodes[id].node
      )
  }

  function IsAbsolutePath(path: string): bool
  {
    |path| > 0 && path[0] == '/'
  }

  // Lexical path transformations operate only on the supplied strings. They do
  // not observe the filesystem or implement native symlink resolution.
  function StripLeadingSlash(path: string): string
  {
    if IsAbsolutePath(path) then
      path[1..]
    else
      path
  }

  function SplitSegments(path: string, i: int, start: int): seq<string>
    requires 0 <= start <= i <= |path|
    decreases |path| - i
  {
    if i >= |path| then
      if start >= |path| then
        []
      else
        [path[start..i]]
    else if path[i] == '/' then
      var head := if i == start then [] else [path[start..i]];
      head + SplitSegments(path, i + 1, i + 1)
    else
      SplitSegments(path, i + 1, start)
  }

  function NormalizeSegments(segs: seq<string>, i: int, acc: seq<string>): seq<string>
    requires 0 <= i <= |segs|
    decreases |segs| - i
  {
    if i >= |segs| then
      acc
    else if segs[i] == "" || segs[i] == "." then
      NormalizeSegments(segs, i + 1, acc)
    else if segs[i] == ".." then
      if |acc| == 0 then
        NormalizeSegments(segs, i + 1, acc)
      else
        NormalizeSegments(segs, i + 1, acc[..|acc| - 1])
    else
      NormalizeSegments(segs, i + 1, acc + [segs[i]])
  }

  function JoinSegments(segs: seq<string>): string
    decreases |segs|
  {
    if |segs| == 0 then
      ""
    else if |segs| == 1 then
      segs[0]
    else
      segs[0] + "/" + JoinSegments(segs[1..])
  }

  function NormalizePath(path: string): string
  {
    BuildPath(IsAbsolutePath(path), PathSegments(path))
  }

  function ParentSegments(path: string): seq<string>
  {
    var segs := PathSegments(path);
    if |segs| == 0 then [] else segs[..|segs| - 1]
  }

  function PathSegments(path: string): seq<string>
  {
    NormalizeSegments(SplitSegments(StripLeadingSlash(path), 0, 0), 0, [])
  }

  function BuildPath(abs: bool, segs: seq<string>): string
  {
    var joined := JoinSegments(segs);
    if abs && joined != "" then
      "/" + joined
    else if abs then
      "/"
    else
      joined
  }

  function ParentPath(path: string): string
  {
    BuildPath(IsAbsolutePath(path), ParentSegments(path))
  }

  function LeafName(path: string): string
  {
    var segs := PathSegments(path);
    if |segs| == 0 then "" else segs[|segs| - 1]
  }

  function AppendPath(parent: string, child: string): string
  {
    if parent == "" then
      child
    else if parent == "/" then
      "/" + child
    else
      parent + "/" + child
  }

  function ResolveSymlinkTarget(basePath: string, target: string): string
  {
    if IsAbsolutePath(target) then
      NormalizePath(target)
    else
      var combined := ParentSegments(basePath) + SplitSegments(StripLeadingSlash(target), 0, 0);
      var joined := JoinSegments(NormalizeSegments(combined, 0, []));
      if IsAbsolutePath(basePath) && joined != "" then
        "/" + joined
      else if IsAbsolutePath(basePath) then
        "/"
      else
        joined
  }

  datatype IOError =
    | NoSuchFile
    | IsDirectory
    | NotDirectory
    | PermissionDenied
    | InvalidPath
    | Other(msg: string)
    | ReadFailure(errno: int, message: string, partial: Bytes, readStage: FileReadStage)
    | NativeFailure(errno: int, message: string)
    | WriteFailure(errno: int, message: string, committed: nat, writeStage: FileWriteStage)
    | StreamFailure(errno: int, message: string, partial: Bytes, committed: nat)
    | TimeParseFailure(message: string, sec: int, nsec: int)

  datatype Unit = Unit
  datatype WriteReceipt = WriteReceipt(committed: nat)
  datatype ParsedInstant = ParsedInstant(sec: int, nsec: int)
  datatype FileTimeStatus = FileTimeStatus(
    atimeSec: int, atimeNsec: int, mtimeSec: int, mtimeNsec: int,
    isDir: bool, isSymlink: bool, device: int, inode: int, linkCount: int
  )
  datatype DirectoryRead = DirectoryEnd | DirectoryItem(name: string, kind: DirectoryEntryKind, inode: int)

  type IOResult<T> = R.Result<T, IOError>

  function FsNodeCanHaveChildren(node: FsNode): bool
  {
    match node
    case Directory(_, _, _) => true
    case _ => false
  }

  function FsLookupSegments(
    fs: FileSystem,
    segs: seq<string>
  ): IOResult<InodeTree>
  {
    InodeFsLookupTreeSegments(fs.inodes, fs.namespace, segs)
  }

  function FsLookupNode(fs: FileSystem, path: Path): IOResult<FsNode>
  {
    InodeFsLookupNode(fs, path)
  }

  predicate FsContainsPath(fs: FileSystem, path: Path)
  {
    InodeFsContainsPath(fs, path)
  }

  function FsNodeAt(fs: FileSystem, path: Path): FsNode
    requires FsContainsPath(fs, path)
  {
    InodeFsNodeAt(fs, path)
  }

  function FsIdAt(fs: FileSystem, path: Path): InodeId
    requires FsContainsPath(fs, path)
  {
    InodeFsLookupId(fs, path).v
  }

  function InodeLinkCountAt(
    fs: FileSystem,
    path: Path
  ): LinkCountObservation
    requires FsContainsPath(fs, path)
  {
    fs.inodes[FsIdAt(fs, path)].links
  }

  function FsCanSetSegments(fs: FileSystem, segs: seq<string>): bool
  {
    FsLookupSegments(fs, segs).Ok?
  }

  ghost function FsSetPath(
    fs: FileSystem,
    path: Path,
    node: FsNode
  ): FileSystem
  {
    var candidate := InodeFsUpdateNode(fs, path, node);
    if ValidInodeFileSystemData(candidate) then candidate else fs
  }

  ghost function FsRemovePath(fs: FileSystem, path: Path): FileSystem
  {
    var candidate := InodeFsRemovePath(fs, path);
    if ValidInodeFileSystemData(candidate) then candidate else fs
  }

  ghost function SetNodeMode(fs: FileSystem, path: Path, mode: bv32): FileSystem
  {
    if FsContainsPath(fs, path) then
      FsSetPath(fs, path, WithNodeMode(FsNodeAt(fs, path), mode))
    else
      fs
  }

  function FsPathSegments(fs: FileSystem): set<seq<string>>
  {
    set id: InodeId, path: seq<string> |
      id in fs.inodes.Keys &&
      path in InodeNamespaceIdPaths(fs.namespace, id) ::
      path
  }

  datatype HostInodeKey = HostInodeKey(device: int, inode: int)

  datatype FileKind =
    RegularKind |
    DirectoryKind |
    SymlinkKind |
    BlockDeviceKind |
    CharacterDeviceKind |
    FifoKind |
    SocketKind

  datatype FileStatus = FileStatus(
    kind: FileKind,
    mode: bv32,
    ownership: Ownership,
    storage: StorageInfo,
    times: FileTimes,
    hostKey: HostInodeKey,
    linkCount: nat,
    // st_rdev: the device that a device file stands for, as Linux makedev encodes it.
    deviceNumber: nat
  )

  const DEFAULT_FILE_STATUS: FileStatus := FileStatus(
                                             RegularKind,
                                             0 as bv32,
                                             DEFAULT_OWNERSHIP,
                                             StorageInfo(0, 0, DEFAULT_IO_BLOCK_BYTES),
                                             DEFAULT_FILE_TIMES,
                                             HostInodeKey(0, 0),
                                             0,
                                             0
                                           )

  function FileKindForNode(node: FsNode): FileKind
  {
    match node
    case Directory(_, _, _) => DirectoryKind
    case Symlink(_, _, _, _) => SymlinkKind
    case _ => RegularKind
  }

  function FileStatusForRecord(record: InodeRecord): FileStatus
  {
    FileStatus(
      record.kind,
      NodeMode(record.node),
      record.ownership,
      record.storage,
      NodeTimes(record.node),
      record.hostKey,
      match record.links
      case LinkCountKnown(count) => count
      case LinkCountUnknown => 0,
      0
    )
  }

  datatype InodeId = InodeId(token: nat)

  datatype LinkCountObservation =
    | LinkCountUnknown
    | LinkCountKnown(count: nat)

  datatype InodeRecord = InodeRecord(
    hostKey: HostInodeKey,
    node: FsNode,
    links: LinkCountObservation,
    ownership: Ownership,
    storage: StorageInfo,
    kind: FileKind
  )

  function Utf8ByteWidth(c: char): nat
  {
    var value := c as int;
    if value <= 127 then 1
    else if value <= 2047 then 2
    else if value <= 65535 then 3
    else 4
  }

  function Utf8ByteLength(text: string): nat
    decreases |text|
  {
    if |text| == 0 then 0
    else Utf8ByteWidth(text[0]) + Utf8ByteLength(text[1..])
  }

  function NodeStorageSize(node: FsNode): nat
  {
    match node
    case Regular(data, _, _, _) => |data|
    case Symlink(target, _, _, _) => Utf8ByteLength(target)
    case _ => 0
  }

  function DefaultStorageInfo(node: FsNode): StorageInfo
  {
    StorageInfo(NodeStorageSize(node), 0, DEFAULT_IO_BLOCK_BYTES)
  }

  // The reported size is not tied to the content: files and links of a kernel
  // file system such as /proc report size zero. Each write states the new size.
  predicate InodeStorageConsistent(record: InodeRecord)
  {
    0 < record.storage.preferredIoBlockBytes
  }

  predicate InodeKindConsistent(record: InodeRecord)
  {
    match record.node
    case Directory(_, _, _) => record.kind == DirectoryKind
    case Symlink(_, _, _, _) => record.kind == SymlinkKind
    case Regular(_, _, _, _) =>
      record.kind != DirectoryKind && record.kind != SymlinkKind
    case Inaccessible(_) =>
      record.kind != DirectoryKind && record.kind != SymlinkKind
  }

  // Changes of mode or times. The size stays as reported.
  function InodeRecordWithNode(
    record: InodeRecord,
    node: FsNode
  ): InodeRecord
  {
    record.(node := node)
  }

  function FreshInodeRecord(
    key: HostInodeKey,
    node: FsNode,
    ownership: Ownership,
    storage: StorageInfo
  ): InodeRecord
  {
    InodeRecord(
      key,
      node,
      InodeInitialLinks(node),
      ownership,
      storage,
      FileKindForNode(node)
    )
  }

  function InodeRecordWithStorage(
    record: InodeRecord,
    storage: StorageInfo
  ): InodeRecord
  {
    InodeRecord(
      record.hostKey,
      record.node,
      record.links,
      record.ownership,
      storage,
      record.kind
    )
  }

  function InodeRecordWithLinks(
    record: InodeRecord,
    links: LinkCountObservation
  ): InodeRecord
  {
    InodeRecord(
      record.hostKey,
      record.node,
      links,
      record.ownership,
      record.storage,
      record.kind
    )
  }

  datatype InodeTree = InodeTreeNode(
    id: InodeId,
    children: map<string, InodeTree>
  )

  // Where a relative operand continues when the working directory has no name:
  // `levels` removed directories lie between it and `survivor`, the first
  // directory above them that still has a name. levels == 0 stands for a
  // directory about which the model claims nothing; the adapter rejects every
  // relative operand of an unreachable working directory.
  datatype RemovedDirectoryChain = RemovedDirectoryChain(survivor: Path, levels: nat)

  // `cwd` is the absolute, normalized path of the process working directory.
  // It is "" when that directory has no name, for example after its removal.
  // `removedChain` has a meaning only while `cwd` is "".
  datatype InodeFileSystemData = InodeFileSystemData(
    namespace: InodeTree,
    inodes: map<InodeId, InodeRecord>,
    cwd: Path,
    removedChain: RemovedDirectoryChain
  )

  // The absolute spelling of a path operand. A relative operand starts at the
  // working directory, and "" names that directory itself. The result is not
  // absolute when the working directory has no name.
  function FsAbsolutePath(fs: InodeFileSystemData, path: Path): Path
  {
    if IsAbsolutePath(path) then path
    else if path == "" then fs.cwd
    else AppendPath(fs.cwd, path)
  }

  // Components of an operand from the root, with "." and ".." removed lexically.
  function FsSegments(fs: InodeFileSystemData, path: Path): seq<string>
  {
    PathSegments(FsAbsolutePath(fs, path))
  }

  // The working directory follows its own object. Renaming the directory or one
  // of its ancestors changes the name of the working directory.
  function RenamedWorkingDirectory(
    cwd: Path, source: seq<string>, target: seq<string>
  ): Path
  {
    var segments := PathSegments(cwd);
    if IsAbsolutePath(cwd) && |source| <= |segments| && segments[..|source|] == source then
      BuildPath(true, target + segments[|source|..])
    else
      cwd
  }

  // A removed working directory has no name.
  function RemainingWorkingDirectory(cwd: Path, removed: seq<string>): Path
  {
    if PathSegments(cwd) == removed then "" else cwd
  }

  // Removing the working directory, or the survivor above it, makes the chain of
  // removed directories one longer. ".." of a removed directory stays its old parent.
  function RemainingRemovedChain(
    cwd: Path, chain: RemovedDirectoryChain, removed: seq<string>
  ): RemovedDirectoryChain
  {
    if cwd != "" && PathSegments(cwd) == removed then
      RemovedDirectoryChain(ParentPath(cwd), 1)
    else if cwd == "" && chain.levels > 0 && PathSegments(chain.survivor) == removed then
      RemovedDirectoryChain(ParentPath(chain.survivor), chain.levels + 1)
    else
      chain
  }

  function RenamedRemovedChain(
    chain: RemovedDirectoryChain, source: seq<string>, target: seq<string>
  ): RemovedDirectoryChain
  {
    chain.(survivor := RenamedWorkingDirectory(chain.survivor, source, target))
  }

  function InodeTreeId(tree: InodeTree): InodeId
  {
    tree.id
  }

  function InodeTreeChildren(tree: InodeTree): map<string, InodeTree>
  {
    tree.children
  }

  function InodeNamespaceIds(tree: InodeTree): set<InodeId>
    decreases tree
  {
    {tree.id} +
    set name: string, childId: InodeId |
      name in tree.children &&
      childId in InodeNamespaceIds(tree.children[name]) ::
      childId
  }

  function InodeNamespaceIdPaths(
    tree: InodeTree,
    id: InodeId
  ): set<seq<string>>
    decreases tree
  {
    (if tree.id == id then {[]} else {}) +
    set name: string, suffix: seq<string> |
      name in tree.children &&
      suffix in InodeNamespaceIdPaths(tree.children[name], id) ::
      [name] + suffix
  }

  function InodeNamespaceRefCount(tree: InodeTree, id: InodeId): nat
  {
    |InodeNamespaceIdPaths(tree, id)|
  }

  function InodeNamespacePaths(tree: InodeTree): set<Path>
    decreases tree
  {
    {""} +
    set name: string, suffix: Path |
      name in tree.children &&
      suffix in InodeNamespacePaths(tree.children[name]) ::
      (if suffix == "" then name else AppendPath(name, suffix))
  }

  predicate InodeChildNameValid(name: string)
  {
    name != "" && name != "." && name != ".." && '/' !in name
  }

  predicate InodeTreeWellFormed(
    tree: InodeTree,
    inodes: map<InodeId, InodeRecord>
  )
    decreases tree
  {
    tree.id in inodes &&
    (FsNodeCanHaveChildren(inodes[tree.id].node) || |tree.children| == 0) &&
    (forall name :: name in tree.children ==>
                      InodeChildNameValid(name) &&
                      InodeTreeWellFormed(tree.children[name], inodes))
  }

  predicate InodeNamespaceWellFormed(data: InodeFileSystemData)
  {
    InodeTreeWellFormed(data.namespace, data.inodes) &&
    data.inodes.Keys == InodeNamespaceIds(data.namespace) &&
    (forall id :: (id in data.inodes &&
                   FsNodeCanHaveChildren(data.inodes[id].node)) ==>
                    InodeNamespaceRefCount(data.namespace, id) == 1)
  }

  predicate InodeUniqueHostKeys(data: InodeFileSystemData)
  {
    forall left, right ::
      left in data.inodes && right in data.inodes &&
      data.inodes[left].hostKey == data.inodes[right].hostKey ==>
        left == right
  }

  // A directory appears once and counts that name. A mount can show a file at a
  // second name that its link count does not include, and the file stays there
  // with the count zero when its own name is removed.
  predicate InodeValidLinkObservations(data: InodeFileSystemData)
  {
    forall id :: id in data.inodes ==>
                   data.inodes[id].links.LinkCountKnown? &&
                   (data.inodes[id].node.Directory? ==>
                      0 < data.inodes[id].links.count &&
                      InodeNamespaceRefCount(data.namespace, id) <= data.inodes[id].links.count)
  }

  predicate ValidInodeFileSystemData(data: InodeFileSystemData)
  {
    data.namespace.id in data.inodes &&
    data.inodes[data.namespace.id].node.Directory? &&
    InodeNamespaceWellFormed(data) &&
    InodeUniqueHostKeys(data) &&
    (forall id :: id in data.inodes ==>
                    InodeStorageConsistent(data.inodes[id]) &&
                    InodeKindConsistent(data.inodes[id])) &&
    InodeValidLinkObservations(data) &&
    WorkingDirectoryValid(data)
  }

  opaque predicate WorkingDirectoryValid(data: InodeFileSystemData)
  {
    data.cwd != "" ==>
      IsAbsolutePath(data.cwd) && NormalizePath(data.cwd) == data.cwd &&
      var found := InodeFsLookupTreeSegments(
                     data.inodes, data.namespace, PathSegments(data.cwd)
                   );
      found.Ok? && data.inodes[found.v.id].node.Directory?
  }

  function DefaultInodeFileSystemData(): (data: InodeFileSystemData)
    ensures ValidInodeFileSystemData(data)
  {
    reveal WorkingDirectoryValid();
    var id := InodeId(0);
    InodeFileSystemData(
      InodeTreeNode(id, map[]),
      map[id := InodeRecord(
            HostInodeKey(0, 0),
            Directory(493 as bv32, DEFAULT_FILE_TIMES, map[]),
            LinkCountKnown(2),
            DEFAULT_OWNERSHIP,
            DefaultStorageInfo(
              Directory(493 as bv32, DEFAULT_FILE_TIMES, map[])
            ),
            DirectoryKind
          )],
      "/",
      RemovedDirectoryChain("", 0)
    )
  }

  type InodeFileSystem =
    fs: InodeFileSystemData | ValidInodeFileSystemData(fs)
    witness DefaultInodeFileSystemData()

  function InodeFsLookupTreeSegments(
    inodes: map<InodeId, InodeRecord>,
    tree: InodeTree,
    segs: seq<string>
  ): IOResult<InodeTree>
    ensures InodeFsLookupTreeSegments(inodes, tree, segs).Ok? ==>
              InodeFsLookupTreeSegments(inodes, tree, segs).v.id in inodes
    decreases |segs|
  {
    if tree.id !in inodes then
      Err(NoSuchFile)
    else if |segs| == 0 then
      Ok(tree)
    else
      match inodes[tree.id].node
      case Directory(_, _, _) =>
        if segs[0] in tree.children then
          InodeFsLookupTreeSegments(
            inodes, tree.children[segs[0]], segs[1..]
          )
        else
          Err(NoSuchFile)
      case Inaccessible(_) => Err(PermissionDenied)
      case _ => Err(NotDirectory)
  }

  function InodeFsLookupId(
    fs: InodeFileSystemData,
    path: Path
  ): IOResult<InodeId>
    ensures InodeFsLookupId(fs, path).Ok? ==>
              InodeFsLookupId(fs, path).v in fs.inodes
  {
    if !IsAbsolutePath(FsAbsolutePath(fs, path)) then
      Err(NoSuchFile)
    else
      match InodeFsLookupTreeSegments(fs.inodes, fs.namespace, FsSegments(fs, path))
      case Ok(tree) => Ok(tree.id)
      case Err(e) => Err(e)
  }

  function InodeFsLookupNode(
    fs: InodeFileSystemData,
    path: Path
  ): IOResult<FsNode>
  {
    match InodeFsLookupId(fs, path)
    case Ok(id) => Ok(fs.inodes[id].node)
    case Err(e) => Err(e)
  }

  predicate InodeFsContainsPath(fs: InodeFileSystemData, path: Path)
  {
    InodeFsLookupId(fs, path).Ok?
  }

  function InodeFsNodeAt(fs: InodeFileSystemData, path: Path): FsNode
    requires InodeFsContainsPath(fs, path)
  {
    match InodeFsLookupNode(fs, path)
    case Ok(node) => node
    case Err(_) => Inaccessible(map[])
  }

  function InodeTreeSetSubtreeSegments(
    tree: InodeTree,
    segs: seq<string>,
    subtree: InodeTree
  ): InodeTree
    decreases |segs|
  {
    if |segs| == 0 then
      subtree
    else if segs[0] in tree.children then
      InodeTreeNode(
        tree.id,
        tree.children[segs[0] :=
        InodeTreeSetSubtreeSegments(
          tree.children[segs[0]], segs[1..], subtree
        )]
      )
    else if |segs| == 1 then
      InodeTreeNode(tree.id, tree.children[segs[0] := subtree])
    else
      tree
  }

  function InodeTreeRemoveSegments(
    tree: InodeTree,
    segs: seq<string>
  ): InodeTree
    decreases |segs|
  {
    if |segs| == 0 || segs[0] !in tree.children then
      tree
    else if |segs| == 1 then
      InodeTreeNode(tree.id, tree.children - {segs[0]})
    else
      InodeTreeNode(
        tree.id,
        tree.children[segs[0] :=
        InodeTreeRemoveSegments(tree.children[segs[0]], segs[1..])]
      )
  }

  function InodePrefixPaths(
    prefix: seq<string>,
    paths: set<seq<string>>
  ): set<seq<string>>
  {
    set suffix | suffix in paths :: prefix + suffix
  }

  function InodeInitialLinks(node: FsNode): LinkCountObservation
  {
    LinkCountKnown(1)
  }

  predicate InodeTreeCanInsert(
    inodes: map<InodeId, InodeRecord>,
    tree: InodeTree,
    segs: seq<string>
  )
    decreases |segs|
  {
    |segs| > 0 &&
    tree.id in inodes &&
    inodes[tree.id].node.Directory? &&
    if |segs| == 1 then
      InodeChildNameValid(segs[0]) && segs[0] !in tree.children
    else
      segs[0] in tree.children &&
      InodeTreeCanInsert(
        inodes, tree.children[segs[0]], segs[1..]
      )
  }

  predicate InodeSegmentsDisjoint(
    left: seq<string>,
    right: seq<string>
  )
  {
    |left| > 0 &&
    |right| > 0 &&
    !(|left| <= |right| && right[..|left|] == left) &&
    !(|right| <= |left| && left[..|right|] == right)
  }

  predicate InodeSameNodeKind(left: FsNode, right: FsNode)
  {
    (left.Regular? && right.Regular?) ||
    (left.Directory? && right.Directory?) ||
    (left.Symlink? && right.Symlink?) ||
    (left.Inaccessible? && right.Inaccessible?)
  }

  ghost function InodeFsUpdateNode(
    fs: InodeFileSystemData,
    path: Path,
    node: FsNode
  ): InodeFileSystemData
  {
    if !InodeFsContainsPath(fs, path) then
      fs
    else if !InodeSameNodeKind(InodeFsNodeAt(fs, path), node) then
      fs
    else
      var id := InodeFsLookupId(fs, path).v;
      var priorRecord := fs.inodes[id];
      fs.(inodes := fs.inodes[id := InodeRecordWithNode(priorRecord, node)])
  }

  function InodeFsRefreshDirectoryStorage(
    fs: InodeFileSystemData,
    id: InodeId,
    storage: StorageInfo
  ): InodeFileSystemData
  {
    if id !in fs.inodes || !fs.inodes[id].node.Directory? then
      fs
    else
      fs.(inodes :=
      fs.inodes[id := InodeRecordWithStorage(
        fs.inodes[id], storage
      )])
  }

  function InodeFsSetRecordLinks(
    fs: InodeFileSystemData,
    id: InodeId,
    links: LinkCountObservation
  ): InodeFileSystemData
  {
    if id !in fs.inodes then
      fs
    else
      fs.(inodes := fs.inodes[id := InodeRecordWithLinks(fs.inodes[id], links)])
  }

  ghost function InodeFsTouchPathModificationAndChangeTimestamp(
    fs: InodeFileSystemData,
    path: Path,
    sec: int,
    nsec: int
  ): InodeFileSystemData
  {
    if !InodeFsContainsPath(fs, path) then
      fs
    else
      InodeFsUpdateNode(
        fs,
        path,
        WithNodeModificationAndChangeTime(
          InodeFsNodeAt(fs, path), sec, nsec
        )
      )
  }

  ghost function InodeFsTouchPathModificationAndChangeTime(
    fs: InodeFileSystemData,
    path: Path,
    now: int
  ): InodeFileSystemData
  {
    InodeFsTouchPathModificationAndChangeTimestamp(fs, path, now, 0)
  }

  function InodeFsTouchRecordChangeTime(
    fs: InodeFileSystemData,
    id: InodeId,
    now: int
  ): InodeFileSystemData
  {
    if id !in fs.inodes then
      fs
    else
      fs.(inodes :=
      fs.inodes[id := InodeRecordWithNode(
        fs.inodes[id],
        WithNodeChangeTime(fs.inodes[id].node, now, 0)
      )])
  }

  ghost function InodeFsTouchParentModificationAndChangeTimestamp(
    fs: InodeFileSystemData,
    path: Path,
    sec: int,
    nsec: int
  ): InodeFileSystemData
  {
    InodeFsTouchPathModificationAndChangeTimestamp(
      fs, ParentPath(path), sec, nsec
    )
  }

  ghost function InodeFsTouchParentModificationAndChangeTime(
    fs: InodeFileSystemData,
    path: Path,
    now: int
  ): InodeFileSystemData
  {
    InodeFsTouchParentModificationAndChangeTimestamp(
      fs, path, now, 0
    )
  }

  predicate InodeCanCreateFresh(
    fs: InodeFileSystem,
    path: Path,
    id: InodeId,
    key: HostInodeKey,
    node: FsNode
  )
  {
    IsAbsolutePath(FsAbsolutePath(fs, path)) &&
    InodeTreeCanInsert(fs.inodes, fs.namespace, FsSegments(fs, path))
  }

  ghost function InodeFsInsertFreshData(
    fs: InodeFileSystem,
    path: Path,
    id: InodeId,
    key: HostInodeKey,
    node: FsNode,
    ownership: Ownership,
    storage: StorageInfo
  ): InodeFileSystemData
  {
    InodeFileSystemData(
      InodeTreeSetSubtreeSegments(
        fs.namespace,
        FsSegments(fs, path),
        InodeTreeNode(id, map[])
      ),
      fs.inodes[id := FreshInodeRecord(
        key, node, ownership, storage
      )],
      fs.cwd,
      fs.removedChain
    )
  }

  function InodeRecordAfterUnlink(
    record: InodeRecord
  ): InodeRecord
  {
    match record.links
    case LinkCountKnown(count) =>
      if count == 0 then record
      else InodeRecord(
             record.hostKey,
             record.node,
             LinkCountKnown(count - 1),
             record.ownership,
             record.storage,
             record.kind
           )
    case LinkCountUnknown => record
  }

  predicate InodeTreeCanRemove(
    inodes: map<InodeId, InodeRecord>,
    tree: InodeTree,
    segs: seq<string>
  )
    decreases |segs|
  {
    |segs| > 0 &&
    InodeFsLookupTreeSegments(inodes, tree, segs).Ok? &&
    tree.id in inodes &&
    inodes[tree.id].node.Directory? &&
    segs[0] in tree.children &&
    if |segs| == 1 then
      |tree.children[segs[0]].children| == 0
    else
      InodeTreeCanRemove(
        inodes, tree.children[segs[0]], segs[1..]
      )
  }

  ghost function InodeFsRemovePath(
    fs: InodeFileSystem,
    path: Path
  ): InodeFileSystemData
  {
    var segments := FsSegments(fs, path);
    if !IsAbsolutePath(FsAbsolutePath(fs, path)) ||
       !InodeTreeCanRemove(fs.inodes, fs.namespace, segments)
    then
      fs
    else
      var lookup := InodeFsLookupTreeSegments(
                      fs.inodes, fs.namespace, segments
                    );
      var removedTree :=
        match lookup
        case Ok(tree) => tree
        case Err(_) => fs.namespace;
      var id := removedTree.id;
      var namespace :=
        InodeTreeRemoveSegments(fs.namespace, segments);
      var inodes :=
        if InodeNamespaceRefCount(fs.namespace, id) == 1 then
          fs.inodes - {id}
        else
          fs.inodes[id := InodeRecordAfterUnlink(fs.inodes[id])];
      InodeFileSystemData(
        namespace, inodes, RemainingWorkingDirectory(fs.cwd, segments),
        RemainingRemovedChain(fs.cwd, fs.removedChain, segments)
      )
  }

  predicate InodeSameObject(
    fs: InodeFileSystemData,
    left: Path,
    right: Path
  )
  {
    InodeFsContainsPath(fs, left) &&
    InodeFsContainsPath(fs, right) &&
    InodeFsLookupId(fs, left) == InodeFsLookupId(fs, right)
  }

  ghost function InodeFsRename(
    fs: InodeFileSystem,
    source: Path,
    target: Path
  ): InodeFileSystemData
  {
    var sourceSegments := FsSegments(fs, source);
    var targetSegments := FsSegments(fs, target);
    if InodeSameObject(fs, source, target) then
      fs
    else if |sourceSegments| == 0 ||
            |targetSegments| == 0 ||
            !IsAbsolutePath(FsAbsolutePath(fs, target)) ||
            !InodeFsContainsPath(fs, source) ||
            !InodeFsContainsPath(fs, ParentPath(target)) ||
            !InodeFsNodeAt(fs, ParentPath(target)).Directory?
    then
      fs
    else if |sourceSegments| < |targetSegments| &&
            targetSegments[..|sourceSegments|] ==
            sourceSegments
      then
        fs
      else if |targetSegments| < |sourceSegments| &&
              sourceSegments[..|targetSegments|] ==
              targetSegments
        then
          fs
        else if InodeFsContainsPath(fs, target) &&
                |InodeFsLookupTreeSegments(
                  fs.inodes, fs.namespace, targetSegments
                ).v.children| > 0
          then
            fs
          else if InodeFsContainsPath(fs, target) &&
                  (InodeFsNodeAt(fs, source).Directory? !=
                   InodeFsNodeAt(fs, target).Directory?)
            then
              fs
            else
              var sourceTree :=
                InodeFsLookupTreeSegments(
                  fs.inodes, fs.namespace, sourceSegments
                ).v;
              var withoutTarget :=
                if InodeFsContainsPath(fs, target) then
                  InodeFsRemovePath(fs, target)
                else
                  fs;
              if !InodeTreeCanInsert(
                   withoutTarget.inodes,
                   withoutTarget.namespace,
                   targetSegments
                 ) then
                fs
              else if InodeFsLookupTreeSegments(
                        withoutTarget.inodes,
                        withoutTarget.namespace,
                        sourceSegments
                      ) != Ok(sourceTree) then
                fs
              else
                var movedNamespace :=
                  InodeTreeSetSubtreeSegments(
                    withoutTarget.namespace,
                    targetSegments,
                    sourceTree
                  );
                if InodeFsLookupTreeSegments(
                     withoutTarget.inodes,
                     movedNamespace,
                     sourceSegments
                   ) != Ok(sourceTree) then
                  fs
                else
                  var resultNamespace :=
                    InodeTreeRemoveSegments(
                      movedNamespace, sourceSegments
                    );
                  InodeFileSystemData(
                    resultNamespace,
                    withoutTarget.inodes,
                    RenamedWorkingDirectory(
                      withoutTarget.cwd, sourceSegments, targetSegments
                    ),
                    RenamedRemovedChain(
                      withoutTarget.removedChain, sourceSegments, targetSegments
                    )
                  )
  }

  // A directory position is a mount-aware location, independent of st_dev/st_ino.
  datatype DirectoryPosition = DirectoryPosition(token: nat)
  datatype LiveDirectoryEntry = LiveDirectoryEntry(
    rawInode: int, kind: DirectoryEntryKind, status: FileStatus,
    directory: seq<DirectoryPosition>, ghost mountBoundary: bool := false)
  datatype LiveDirectoryNode = LiveDirectoryNode(
    status: FileStatus, parent: DirectoryPosition,
    entries: map<string, LiveDirectoryEntry>, pathname: seq<Path>,
    ghost selfRawInode: nat := 0, ghost parentRawInode: nat := 0,
    ghost parentMountBoundary: bool := false,
    // A measure that shrinks on each step to the parent, such as the distance to
    // the root. This assumes that climbing from any live directory reaches the
    // root, which excludes a detached directory whose parent is itself.
    ghost depth: nat := 0)
  datatype LiveDirectoryTopology = LiveDirectoryTopology(
    root: DirectoryPosition, nodes: map<DirectoryPosition, LiveDirectoryNode>,
    ghost objects: map<HostInodeKey, InodeRecord>)
  // The position of the working directory in the live topology. Operations use it
  // for a directory without a name, and for descriptor-relative movement.
  // `namespaceHistory` holds, in call order, the file system after each call that
  // may have added, removed or renamed a directory entry. Its element type has no
  // validity constraint: a sequence of `FileSystem` costs the solver much more.
  datatype CwdContext = CwdContext(
    topology: LiveDirectoryTopology, position: DirectoryPosition,
    ordinal: nat, ghost capabilities: map<int,DirectoryCapabilityState> := map[],
    ghost legacyHandles: map<int,DirHandleState> := map[],
    ghost legacyOrigins: map<int,FileSystem> := map[],
    ghost namespaceHistory: seq<InodeFileSystemData> := [])
  datatype CwdTarget =
    CwdNamedTarget(path: Path) |
    CwdDirectoryTarget(position: DirectoryPosition) |
    CwdEntryTarget(parent: DirectoryPosition, name: string)

  // Each filesystem snapshot has its own additive live view. Namespace mutation
  // therefore does not require weakening or rewriting the old filesystem type.
  type LiveDirectoryViews = (FileSystem) -> LiveDirectoryTopology
  // `openedVersion` is the length of the namespace history at the open.
  datatype DirectoryCapabilityState = DirectoryCapabilityState(
    position: DirectoryPosition, remaining: set<string>, descriptor: seq<int>,
    anchorFs: FileSystem, anchorTopology: LiveDirectoryTopology,
    ghost includeDots: bool := false, ghost openedVersion: nat := 0)
  datatype DirectoryOperation =
    DirectoryGetCwd | DirectoryCurrentStatus | DirectoryOpenParent |
    DirectoryGetDescriptor | DirectoryFchdir | DirectoryChdirParent |
    DirectoryFstat | DirectoryReadNext | DirectoryEntryLstat | DirectoryClose
  datatype DirectoryRequest = DirectoryRequest(
    operation: DirectoryOperation, ordinal: nat, fs: FileSystem,
    topology: LiveDirectoryTopology, position: DirectoryPosition,
    capabilities: map<int, DirectoryCapabilityState>, handle: int,
    fd: int, name: string, statusOrdinal: nat,
    ghost occupiedLegacyHandles: set<int> := {}, ghost namespaceHistory: seq<InodeFileSystemData> := [])
  datatype DirectoryResponse = DirectoryResponse(
    err: int, path: Path, status: FileStatus, handle: int, fd: int,
    read: DirectoryRead, ghost remainingAfterReadError: set<string>)
  type DirectoryObservations = (DirectoryRequest) -> DirectoryResponse
  datatype DirectoryModel = DirectoryModel(
    positions: set<DirectoryPosition>, views: LiveDirectoryViews,
    observations: DirectoryObservations)
  datatype DirectoryState = DirectoryState(
    model: DirectoryModel, position: DirectoryPosition,
    capabilities: map<int, DirectoryCapabilityState>, ordinal: nat)

}
