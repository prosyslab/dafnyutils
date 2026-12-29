include "../../../core/IO.dfy"
include "../Spec/PwdSpec.dfy"
include "../Proof/PwdRecoveryIOProof.dfy"
include "../Proof/PwdProof.dfy"

module PwdRecoveryCore {
  import BenchIO
  import W = BenchWorld
  import C = IOContract
  import Errno = Errnos
  import Utf8 = Utf8Semantics
  import opened PwdDirectorySpec
  import PwdSpec
  import Native = PwdRecoveryIOProof
  import Proof = PwdProof

  // The request that the next directory call of `io` makes.
  ghost function NextRequest(io: BenchIO.IO, operation: W.DirectoryOperation, handle: int, fd: int, name: string):
    W.DirectoryRequest
    reads io.directoryStateRegion, io.fsRegion, io.statusObservationsRegion, io.dirHandlesRegion
  {
    W.DirectoryRequest(operation, io.directoryOrdinal(), io.fs(), io.directoryTopology(), io.directoryPosition(),
                       io.directoryCapabilities(), handle, fd, name, io.statusCursor(), io.dirHandles().Keys,
                       if operation == W.DirectoryReadNext || operation == W.DirectoryOpenParent
                       then io.namespaceHistory() else [])
  }

  // The working directory of `io` has the name of its place, or is still the one of the start.
  ghost predicate CwdNamed(io: BenchIO.IO, machine: Machine)
    reads io.fsRegion, io.directoryStateRegion
  {
    (io.directoryPosition() == machine.here && io.fs().cwd == machine.fs.cwd) ||
    (io.directoryPosition() in machine.tree.nodes &&
     machine.tree.nodes[io.directoryPosition()].pathname == (if io.fs().cwd == "" then [] else [io.fs().cwd]))
  }

  // `io` still answers as `machine` did at the start. Only the working directory may have moved.
  ghost predicate Shows(io: BenchIO.IO, machine: Machine)
    reads io.fsRegion, io.directoryStateRegion, io.trustedNativeFailuresRegion
  {
    machine.tree == io.directoryTopology() && machine.answers == io.directoryObservations() &&
    machine.times == io.statusObservations() && machine.failures == io.trustedNativeFailures() &&
    machine.fs.namespace == io.fs().namespace && machine.fs.inodes == io.fs().inodes &&
    machine.history == io.namespaceHistory() &&
    io.directoryPosition() in machine.tree.nodes && CwdNamed(io, machine)
  }

  // The request that `io` makes next fits its state.
  lemma NextFits(io: BenchIO.IO, machine: Machine, operation: W.DirectoryOperation, handle: int, fd: int,
                 name: string)
    requires io.directoryTopology() == machine.tree
    requires io.fs().namespace == machine.fs.namespace && io.fs().inodes == machine.fs.inodes
    requires CwdNamed(io, machine) && machine.history == io.namespaceHistory()
    requires operation == W.DirectoryReadNext && handle in io.directoryCapabilities() ==>
               io.directoryCapabilities()[handle].openedVersion == |io.namespaceHistory()|
    ensures Fits(machine, NextRequest(io, operation, handle, fd, name))
  {
    hide *;
    reveal Fits(), CwdNamed(), NextRequest(), C.WorkingDirectoryAgreesFields();
  }

  method FormatRecoveryFailure(failure: RecoveryFailure, io: BenchIO.IO) returns (diagnostic: W.Bytes)
    ensures diagnostic == DiagnosticText(failure)
  {
    match failure {
      case MemoryExhausted =>
        diagnostic := "pwd: memory exhausted\n";
      case RootAttributesFailed(err) =>
        var quoted := io.QuoteafPath("/");
        var reason := io.GetCLocaleErrnoText(err);
        diagnostic := "pwd: failed to get attributes of " + quoted + (": " + Utf8.Encode(reason) + "\n");
      case CurrentDirectoryStatusFailed(err) =>
        var quoted := io.QuoteafPath(".");
        var reason := io.GetCLocaleErrnoText(err);
        diagnostic := "pwd: failed to stat " + quoted + (": " + Utf8.Encode(reason) + "\n");
      case ParentFailed(height, cause) =>
        var parent := io.QuoteArgument(Utf8.Encode(ParentArgumentText(height)));
        if cause.EntryMissing? {
          diagnostic := "pwd: couldn't find directory entry in " + parent + " with matching i-node\n";
        } else {
          var reason := io.GetCLocaleErrnoText(cause.err);
          var tail := parent + (": " + Utf8.Encode(reason) + "\n");
          if cause.OpenFailed? {
            diagnostic := "pwd: cannot open directory " + tail;
          } else if cause.ChdirFailed? {
            diagnostic := "pwd: failed to chdir to " + tail;
          } else if cause.StatusFailed? {
            diagnostic := "pwd: failed to stat " + tail;
          } else {
            diagnostic := "pwd: reading directory " + tail;
          }
        }
    }
  }

  // Reads the listing until an entry stands for `child`.
  method FindParentName(child: W.FileStatus, parent: W.FileStatus, handle: int, ghost machine: Machine,
                        io: BenchIO.IO)
    returns (name: string, readErr: int)
    requires Shows(io, machine)
    requires parent.hostKey == machine.tree.nodes[io.directoryPosition()].status.hostKey
    requires Native.Listing(machine.tree, io.directoryCapabilities(), handle, io.directoryPosition(),
                            machine.tree.nodes[io.directoryPosition()].entries.Keys, |machine.history|)
    modifies io.directoryStateRegion, io.statusObservationsRegion
    ensures Shows(io, machine) && io.directoryPosition() == old(io.directoryPosition())
    ensures handle in io.directoryCapabilities() &&
            io.directoryCapabilities()[handle].position == io.directoryPosition()
    ensures readErr != 0 ==> ReadRefused(machine, io.directoryPosition(), child.hostKey, readErr)
    ensures readErr == 0 ==> ReadUpTo(machine, io.directoryPosition(), child.hostKey, handle, name)
    ensures var above := io.directoryPosition();
            readErr == 0 && name != "" ==>
              name in machine.tree.nodes[above].entries &&
              EntryMatches(parent, machine.tree.nodes[above].entries[name], child.hostKey)
    ensures readErr == 0 && name == "" ==>
              var above := io.directoryPosition();
              NoneMatches(machine, above, machine.tree.nodes[above].entries.Keys, child.hostKey)
  {
    hide *;
    reveal Shows(), CwdNamed(), NextRequest(), W.InodeChildNameValid();
    assert handle in io.directoryCapabilities() &&
           io.directoryCapabilities()[handle].position == io.directoryPosition() by {
      reveal Native.Listing();
    }
    name, readErr := "", 0;
    ghost var above := io.directoryPosition();
    ghost var entries := machine.tree.nodes[above].entries;
    ghost var remaining := entries.Keys;
    assert NoneMatches(machine, above, entries.Keys - remaining, child.hostKey) by {
      reveal NoneMatches();
    }
    while true
      invariant Shows(io, machine) && io.directoryPosition() == above
      invariant name == "" && readErr == 0
      invariant entries == machine.tree.nodes[above].entries
      invariant Native.Listing(machine.tree, io.directoryCapabilities(), handle, above, remaining, |machine.history|)
      invariant remaining <= entries.Keys
      invariant NoneMatches(machine, above, entries.Keys - remaining, child.hostKey)
      decreases remaining
    {
      Native.ListingIsCurrent(machine.tree, io.directoryCapabilities(), handle, above, remaining,
                              |machine.history|);
      Native.ViewsOfModel(io);
      assert handle in io.directoryCapabilities() &&
             io.directoryCapabilities()[handle].position == above &&
             io.directoryCapabilities()[handle].openedVersion == |machine.history| by {
        reveal Native.Listing();
      }
      NextFits(io, machine, W.DirectoryReadNext, handle, 0, "");
      ghost var request := NextRequest(io, W.DirectoryReadNext, handle, 0, "");
      assert StillSearched(machine, above, child.hostKey, request) by {
        reveal StillSearched(), Native.Listing();
      }
      var read := io.ReadDirectoryCapability(handle);
      Native.ViewsOfModel(io);
      ghost var response := machine.answers(request);
      assert C.DirectoryResponseFields(request, response) by {
        reveal C.DirectoryOperationSpec();
      }
      Native.ResponseErrnos(request, response);
      Native.OperationPosition(request, machine.answers, response, io.directoryPosition(),
                               io.directoryCapabilities(), io.directoryOrdinal(), io.statusCursor());
      Native.OperationCapabilities(request, machine.answers, response, io.directoryPosition(),
                                   io.directoryCapabilities(), io.directoryOrdinal(), io.statusCursor());
      assert Concerns(request, above) by {
        reveal Concerns();
      }
      Proof.Called(machine, above, request, response);
      if read.Err? {
        readErr := C.ResultErrno(read);
        assert ReadRefused(machine, above, child.hostKey, readErr) by {
          assert Answers(machine, request, W.DirectoryReadNext, above, "", response);
          reveal ReadRefused();
        }
        return;
      }
      Native.ReadListing(request, machine.answers, response, io.directoryPosition(), io.directoryCapabilities(),
                         io.directoryOrdinal(), io.statusCursor(), above, remaining, |machine.history|);
      assert read.v == response.read by {
        reveal C.DirectoryReadResultFields();
      }
      if read.v.DirectoryEnd? {
        assert entries.Keys - remaining == entries.Keys;
        assert ReadUpTo(machine, above, child.hostKey, handle, "") by {
          assert Answers(machine, request, W.DirectoryReadNext, above, "", response);
          reveal ReadUpTo();
        }
        return;
      }
      var found := read.v.name;
      var inode := read.v.inode;
      remaining := remaining - {found};
      var crossDevice := parent.hostKey.device != child.hostKey.device;
      assert (inode == 0 || crossDevice) <==> NeedsLstat(parent, entries[found], child.hostKey) by {
        reveal NeedsLstat();
      }
      if inode == 0 || crossDevice {
        Native.ViewsOfModel(io);
        NextFits(io, machine, W.DirectoryEntryLstat, 0, 0, found);
        ghost var lstatRequest := NextRequest(io, W.DirectoryEntryLstat, 0, 0, found);
        var status := io.LstatCwdEntry(found);
        Native.ViewsOfModel(io);
        ghost var lstat := machine.answers(lstatRequest);
        assert C.DirectoryResponseFields(lstatRequest, lstat) by {
          reveal C.DirectoryOperationSpec();
        }
        Native.ResponseErrnos(lstatRequest, lstat);
        Native.OperationPosition(lstatRequest, machine.answers, lstat, io.directoryPosition(),
                                 io.directoryCapabilities(), io.directoryOrdinal(), io.statusCursor());
        Native.OperationCapabilities(lstatRequest, machine.answers, lstat, io.directoryPosition(),
                                     io.directoryCapabilities(), io.directoryOrdinal(), io.statusCursor());
        assert Concerns(lstatRequest, above) by {
          reveal Concerns();
        }
        Proof.Called(machine, above, lstatRequest, lstat);
        if status.Err? {
          assert NoneMatches(machine, above, entries.Keys - remaining, child.hostKey) by {
            reveal NoneMatches(), EntryMatches(), NeedsLstat();
          }
          continue;
        }
        Native.LstatEntry(lstatRequest, lstat);
        assert status.v == lstat.status by {
          reveal C.DirectoryStatusResultFields();
        }
        if status.v.hostKey.inode != child.hostKey.inode ||
           (crossDevice && status.v.hostKey.device != child.hostKey.device) {
          assert NoneMatches(machine, above, entries.Keys - remaining, child.hostKey) by {
            reveal NoneMatches(), EntryMatches(), NeedsLstat();
          }
          continue;
        }
        assert EntryMatches(parent, entries[found], child.hostKey) by {
          reveal EntryMatches(), NeedsLstat();
        }
        assert ReadUpTo(machine, above, child.hostKey, handle, found) by {
          assert Answers(machine, request, W.DirectoryReadNext, above, "", response);
          reveal ReadUpTo(), EntryMatches(), NeedsLstat();
        }
        name := found;
        return;
      }
      if inode == child.hostKey.inode {
        assert EntryMatches(parent, entries[found], child.hostKey) by {
          reveal EntryMatches(), NeedsLstat();
        }
        assert ReadUpTo(machine, above, child.hostKey, handle, found) by {
          assert Answers(machine, request, W.DirectoryReadNext, above, "", response);
          reveal ReadUpTo(), EntryMatches(), NeedsLstat();
        }
        name := found;
        return;
      }
      assert NoneMatches(machine, above, entries.Keys - remaining, child.hostKey) by {
        reveal NoneMatches(), EntryMatches(), NeedsLstat();
      }
    }
  }

  // Opens "..", enters that directory and examines it.
  method AccessParent(height: Height, ghost machine: Machine, io: BenchIO.IO)
    returns (parent: W.FileStatus, handle: int, stopped: seq<ParentCause>)
    requires Shows(io, machine)
    modifies io.directoryStateRegion, io.fsRegion, io.statusObservationsRegion
    ensures Shows(io, machine)
    ensures |stopped| <= 1
    ensures |stopped| == 1 ==> ParentStops(machine, old(io.directoryPosition()), stopped[0])
    ensures |stopped| == 0 ==>
              Examines(machine, old(io.directoryPosition())) &&
              io.directoryPosition() == machine.tree.nodes[old(io.directoryPosition())].parent &&
              parent.hostKey == machine.tree.nodes[io.directoryPosition()].status.hostKey &&
              Native.Listing(machine.tree, io.directoryCapabilities(), handle, io.directoryPosition(),
                             machine.tree.nodes[io.directoryPosition()].entries.Keys, |machine.history|)
  {
    hide *;
    reveal Shows(), NextRequest(), CwdNamed();
    parent, handle, stopped := W.DEFAULT_FILE_STATUS, 0, [];
    ghost var below := io.directoryPosition();
    Native.ViewsOfModel(io);
    NextFits(io, machine, W.DirectoryOpenParent, 0, 0, "");
    ghost var open := NextRequest(io, W.DirectoryOpenParent, 0, 0, "");
    var openResult := io.OpenParentDirectory();
    Native.ViewsOfModel(io);
    ghost var response := machine.answers(open);
    assert C.DirectoryResponseFields(open, response) by {
      reveal C.DirectoryOperationSpec();
    }
    Native.ResponseErrnos(open, response);
    Native.OperationPosition(open, machine.answers, response, io.directoryPosition(),
                             io.directoryCapabilities(), io.directoryOrdinal(), io.statusCursor());
    assert Concerns(open, below) by {
      reveal Concerns();
    }
    Proof.Called(machine, below, open, response);
    if openResult.Err? {
      stopped := [OpenFailed(C.ResultErrno(openResult))];
      assert ParentStops(machine, below, stopped[0]) by {
        reveal ParentStops();
      }
      return;
    }
    Native.OpenedListing(open, machine.answers, response, io.directoryPosition(), io.directoryCapabilities(),
                         io.directoryOrdinal(), io.statusCursor());
    handle := openResult.v;
    assert handle == response.handle by {
      reveal C.DirectoryHandleResultFields();
    }
    assert Opens(machine, below) by {
      reveal Opens(), Succeeds();
      assert response.err == 0;
    }
    ghost var above := machine.tree.nodes[below].parent;
    ghost var names := machine.tree.nodes[above].entries.Keys;
    Native.ViewsOfModel(io);
    NextFits(io, machine, W.DirectoryGetDescriptor, handle, 0, "");
    ghost var describe := NextRequest(io, W.DirectoryGetDescriptor, handle, 0, "");
    assert Concerns(describe, above) by {
      reveal Concerns(), Native.Listing();
    }
    var descriptor := io.GetDirectoryDescriptor(handle);
    Native.ViewsOfModel(io);
    ghost var described := machine.answers(describe);
    assert C.DirectoryResponseFields(describe, described) by {
      reveal C.DirectoryOperationSpec();
    }
    Native.ResponseErrnos(describe, described);
    Native.OperationPosition(describe, machine.answers, described, io.directoryPosition(),
                             io.directoryCapabilities(), io.directoryOrdinal(), io.statusCursor());
    Native.OperationCapabilities(describe, machine.answers, described, io.directoryPosition(),
                                 io.directoryCapabilities(), io.directoryOrdinal(), io.statusCursor());
    Native.ListingIsCurrent(machine.tree, describe.capabilities, handle, above, names, |machine.history|);
    Native.DescribedListing(describe, machine.answers, described, io.directoryPosition(), io.directoryCapabilities(),
                            io.directoryOrdinal(), io.statusCursor(), above, names, |machine.history|);
    Proof.Called(machine, above, describe, described);
    assert descriptor.Err? ==> WithoutDescriptor(machine, above) by {
      reveal WithoutDescriptor(), C.DirectoryDescriptorResultFields();
    }
    ghost var move: W.DirectoryRequest;
    var moved: W.IOResult<W.Unit>;
    if descriptor.Ok? {
      assert descriptor.v == described.fd by {
        reveal C.DirectoryDescriptorResultFields();
      }
      assert exists item | item in io.directoryCapabilities() ::
          io.directoryCapabilities()[item].descriptor == [descriptor.v] by {
        reveal Native.Listing();
        assert handle in io.directoryCapabilities();
      }
      Native.ViewsOfModel(io);
      NextFits(io, machine, W.DirectoryFchdir, 0, descriptor.v, "");
      move := NextRequest(io, W.DirectoryFchdir, 0, descriptor.v, "");
      moved := io.FchdirDirectory(descriptor.v);
      Native.ViewsOfModel(io);
    } else {
      Native.ViewsOfModel(io);
      NextFits(io, machine, W.DirectoryChdirParent, 0, 0, "");
      move := NextRequest(io, W.DirectoryChdirParent, 0, 0, "");
      moved := io.ChdirParent();
      Native.ViewsOfModel(io);
    }
    ghost var movement := machine.answers(move);
    assert C.DirectoryResponseFields(move, movement) &&
           io.fs().namespace == machine.fs.namespace && io.fs().inodes == machine.fs.inodes by {
      reveal C.DirectoryOperationSpec(), C.DirectoryNextFileSystemFields();
    }
    Native.ResponseErrnos(move, movement);
    Native.OperationPosition(move, machine.answers, movement, io.directoryPosition(),
                             io.directoryCapabilities(), io.directoryOrdinal(), io.statusCursor());
    Native.OperationCapabilities(move, machine.answers, movement, io.directoryPosition(),
                                 io.directoryCapabilities(), io.directoryOrdinal(), io.statusCursor());
    Native.MovedCwd(move, machine.answers, movement, io.directoryPosition(), io.directoryCapabilities(),
                    io.directoryOrdinal(), io.statusCursor(), io.fs());
    assert Concerns(move, below) by {
      reveal Concerns(), Native.Listing();
    }
    Proof.Called(machine, below, move, movement);
    if moved.Err? {
      stopped := [ChdirFailed(C.ResultErrno(moved))];
      assert ParentStops(machine, below, stopped[0]) by {
        reveal ParentStops();
      }
      return;
    }
    assert io.directoryPosition() == above by {
      reveal Native.Listing();
    }
    assert Enters(machine, below) by {
      reveal Enters(), Succeeds();
      assert movement.err == 0;
    }
    ghost var examine: W.DirectoryRequest;
    var status: W.IOResult<W.FileStatus>;
    if descriptor.Ok? {
      assert exists item | item in io.directoryCapabilities() ::
          io.directoryCapabilities()[item].descriptor == [descriptor.v] by {
        reveal Native.Listing();
        assert handle in io.directoryCapabilities();
      }
      Native.ViewsOfModel(io);
      NextFits(io, machine, W.DirectoryFstat, 0, descriptor.v, "");
      examine := NextRequest(io, W.DirectoryFstat, 0, descriptor.v, "");
      status := io.FstatDirectory(descriptor.v);
      Native.ViewsOfModel(io);
    } else {
      Native.ViewsOfModel(io);
      NextFits(io, machine, W.DirectoryCurrentStatus, 0, 0, "");
      examine := NextRequest(io, W.DirectoryCurrentStatus, 0, 0, "");
      status := io.GetCwdDirectoryIdentity();
      Native.ViewsOfModel(io);
    }
    ghost var examined := machine.answers(examine);
    assert C.DirectoryResponseFields(examine, examined) by {
      reveal C.DirectoryOperationSpec();
    }
    Native.ResponseErrnos(examine, examined);
    Native.OperationPosition(examine, machine.answers, examined, io.directoryPosition(),
                             io.directoryCapabilities(), io.directoryOrdinal(), io.statusCursor());
    Native.OperationCapabilities(examine, machine.answers, examined, io.directoryPosition(),
                                 io.directoryCapabilities(), io.directoryOrdinal(), io.statusCursor());
    assert Concerns(examine, above) by {
      reveal Concerns(), Native.Listing();
    }
    Proof.Called(machine, above, examine, examined);
    if status.Err? {
      stopped := [StatusFailed(C.ResultErrno(status))];
      assert ParentStops(machine, below, stopped[0]) by {
        reveal ParentStops();
      }
      return;
    }
    parent := status.v;
    assert Examines(machine, below) by {
      reveal Examines(), Succeeds();
      assert examined.err == 0;
    }
    assert parent.hostKey == machine.tree.nodes[above].status.hostKey by {
      assert status.v == examined.status by {
        reveal C.DirectoryStatusResultFields();
      }
      Native.StatusKey(examine, examined);
      reveal Native.Listing();
    }
  }

  // One step of the search: enters the parent and takes from it the name of `child`.
  method AscendAndFind(child: W.FileStatus, height: Height, ghost machine: Machine, io: BenchIO.IO)
    returns (parent: W.FileStatus, name: string, stopped: seq<ParentCause>)
    requires Shows(io, machine)
    requires child.hostKey == machine.tree.nodes[io.directoryPosition()].status.hostKey
    modifies io.directoryStateRegion, io.fsRegion, io.statusObservationsRegion
    ensures Shows(io, machine)
    ensures |stopped| <= 1
    ensures |stopped| == 1 ==> ParentStops(machine, old(io.directoryPosition()), stopped[0])
    ensures |stopped| == 0 ==> Examines(machine, old(io.directoryPosition()))
    ensures |stopped| == 0 ==>
              var below := old(io.directoryPosition());
              var above := io.directoryPosition();
              above == machine.tree.nodes[below].parent && name != "" &&
              name in machine.tree.nodes[above].entries &&
              EntryMatches(machine.tree.nodes[above].status, machine.tree.nodes[above].entries[name],
                           machine.tree.nodes[below].status.hostKey) &&
              parent.hostKey == machine.tree.nodes[above].status.hostKey &&
              Listed(machine, above, machine.tree.nodes[below].status.hostKey, name, 0)
  {
    hide *;
    reveal Shows(), CwdNamed(), NextRequest();
    ghost var below := io.directoryPosition();
    name := "";
    var handle: int;
    parent, handle, stopped := AccessParent(height, machine, io);
    if |stopped| != 0 {
      return;
    }
    assert Examines(machine, below);
    ghost var above := io.directoryPosition();
    var readErr: int;
    name, readErr := FindParentName(child, parent, handle, machine, io);
    Native.ViewsOfModel(io);
    NextFits(io, machine, W.DirectoryClose, handle, 0, "");
    ghost var close := NextRequest(io, W.DirectoryClose, handle, 0, "");
    var closed := io.CloseDirectoryCapability(handle);
    Native.ViewsOfModel(io);
    ghost var response := machine.answers(close);
    assert C.DirectoryResponseFields(close, response) by {
      reveal C.DirectoryOperationSpec();
    }
    Native.ResponseErrnos(close, response);
    Native.OperationPosition(close, machine.answers, response, io.directoryPosition(),
                             io.directoryCapabilities(), io.directoryOrdinal(), io.statusCursor());
    assert Concerns(close, above) by {
      reveal Concerns();
    }
    Proof.Called(machine, above, close, response);
    assert readErr == 0 ==> Listed(machine, above, child.hostKey, name, C.ResultErrno(closed)) by {
      assert close.handle == handle;
      assert Answers(machine, close, W.DirectoryClose, above, "", response);
      reveal Listed(), C.DirectoryUnitResultFields();
    }
    if readErr != 0 {
      stopped := [ReadFailed(readErr)];
    } else if closed.Err? {
      stopped := [ReadFailed(C.ResultErrno(closed))];
    } else if name == "" {
      stopped := [EntryMissing];
    } else {
      assert EntryMatches(machine.tree.nodes[above].status, machine.tree.nodes[above].entries[name],
                          machine.tree.nodes[below].status.hostKey) by {
        reveal EntryMatches(), NeedsLstat();
      }
      return;
    }
    assert ParentStops(machine, below, stopped[0]) by {
      reveal ParentStops();
    }
  }

  method PhysicalDirectory(io: BenchIO.IO) returns (outcome: DirectoryOutcome)
    modifies io.directoryStateRegion, io.fsRegion, io.statusObservationsRegion
    ensures PhysicalOutcome(old(PwdSpec.MachineOf(io)), outcome)
    ensures io.fs().namespace == old(io.fs()).namespace && io.fs().inodes == old(io.fs()).inodes
  {
    hide *;
    reveal PwdSpec.MachineOf(), CwdNamed(), NextRequest();
    ghost var machine := PwdSpec.MachineOf(io);
    Native.ViewsOfModel(io);
    NextFits(io, machine, W.DirectoryGetCwd, 0, 0, "");
    ghost var request := NextRequest(io, W.DirectoryGetCwd, 0, 0, "");
    var direct := io.GetCwd();
    Native.ViewsOfModel(io);
    ghost var response := machine.answers(request);
    assert C.DirectoryResponseFields(request, response) by {
      reveal C.DirectoryOperationSpec();
    }
    Native.ResponseErrnos(request, response);
    Native.OperationPosition(request, machine.answers, response, io.directoryPosition(),
                             io.directoryCapabilities(), io.directoryOrdinal(), io.statusCursor());
    assert Concerns(request, machine.here) by {
      reveal Concerns();
    }
    Proof.Called(machine, machine.here, request, response);
    assert Shows(io, machine) by {
      reveal Shows();
    }
    if direct.Ok? {
      outcome := DirectoryRecovered(direct.v);
      assert PhysicalOutcome(machine, outcome) by {
        reveal PhysicalOutcome(), C.DirectoryPathResultFields(), C.DirectoryResponseFields();
        reveal C.WorkingDirectoryAgreesFields();
      }
      return;
    }
    if C.ResultErrno(direct) == Errno.ENOMEM {
      outcome := DirectoryFailed(MemoryExhausted);
      assert PhysicalOutcome(machine, outcome) by {
        reveal PhysicalOutcome();
      }
      return;
    }
    outcome := SearchDirectory(machine, request, response, io);
    assert PhysicalOutcome(machine, outcome) by {
      reveal PhysicalOutcome();
    }
  }

  // The search after a failed getcwd. `request` and `response` are those of that call.
  method SearchDirectory(ghost machine: Machine, ghost request: W.DirectoryRequest,
                         ghost response: W.DirectoryResponse, io: BenchIO.IO)
    returns (outcome: DirectoryOutcome)
    requires Shows(io, machine) && machine.fs == io.fs() && machine.here == io.directoryPosition()
    requires C.DirectoryResponseFields(request, response)
    requires request.topology == machine.tree && request.fs == machine.fs
    modifies io.directoryStateRegion, io.fsRegion, io.statusObservationsRegion
    ensures Searched(machine, outcome)
    ensures io.fs().namespace == old(io.fs()).namespace && io.fs().inodes == old(io.fs()).inodes
  {
    hide *;
    reveal Shows(), CwdNamed(), NextRequest();
    ghost var rootCursor := io.statusCursor();
    var root := io.GetFileStatus("/", false);
    Proof.StatusCalled(machine, rootCursor, io.statusCursor(), "/", false, root);
    if root.Err? {
      outcome := DirectoryFailed(RootAttributesFailed(C.ResultErrno(root)));
      assert Searched(machine, outcome) by {
        reveal Searched();
      }
      return;
    }
    Native.RootStatusKey(request, response, machine.times, machine.failures, rootCursor, io.statusCursor(), root);
    Native.ViewsOfModel(io);
    NextFits(io, machine, W.DirectoryCurrentStatus, 0, 0, "");
    ghost var here := NextRequest(io, W.DirectoryCurrentStatus, 0, 0, "");
    var current := io.GetCwdDirectoryIdentity();
    Native.ViewsOfModel(io);
    ghost var examined := machine.answers(here);
    assert C.DirectoryResponseFields(here, examined) by {
      reveal C.DirectoryOperationSpec();
    }
    Native.ResponseErrnos(here, examined);
    Native.OperationPosition(here, machine.answers, examined, io.directoryPosition(),
                             io.directoryCapabilities(), io.directoryOrdinal(), io.statusCursor());
    assert Concerns(here, machine.here) by {
      reveal Concerns();
    }
    Proof.Called(machine, machine.here, here, examined);
    if current.Err? {
      outcome := DirectoryFailed(CurrentDirectoryStatusFailed(C.ResultErrno(current)));
      assert Searched(machine, outcome) by {
        reveal Searched();
      }
      return;
    }
    ghost var rootKey := root.v.hostKey;
    assert SearchStarted(machine, rootKey) by {
      reveal SearchStarted();
    }
    var child := current.v;
    assert child.hostKey == machine.tree.nodes[machine.here].status.hostKey by {
      assert current.v == examined.status by {
        reveal C.DirectoryStatusResultFields();
      }
      Native.StatusKey(here, examined);
    }
    var path := "";
    var height: Height := 1;
    ghost var places := [machine.here];
    ghost var names: seq<string> := [];
    Proof.AscentStart(machine, rootKey);
    while child.hostKey != root.v.hostKey
      invariant Shows(io, machine)
      invariant SearchStarted(machine, rootKey) && rootKey == root.v.hostKey
      invariant machine.tree.root in machine.tree.nodes
      invariant rootKey == machine.tree.nodes[machine.tree.root].status.hostKey
      invariant Ascent(machine, rootKey, places, names)
      invariant |places| > 0 && io.directoryPosition() == places[0]
      invariant child.hostKey == machine.tree.nodes[io.directoryPosition()].status.hostKey
      invariant height == |names| + 1
      invariant path == (if names == [] then "" else "/" + W.JoinSegments(names))
      invariant names != [] ==> names[0] != ""
      decreases machine.tree.nodes[io.directoryPosition()].depth
    {
      ghost var below := io.directoryPosition();
      Native.ParentIsNearerRoot(request, response, below);
      var parent, name, stopped := AscendAndFind(child, height, machine, io);
      if |stopped| != 0 {
        outcome := DirectoryFailed(ParentFailed(height, stopped[0]));
        assert Searched(machine, outcome) by {
          reveal Searched();
        }
        return;
      }
      ghost var above := io.directoryPosition();
      assert NamedChild(machine.tree, rootKey, above, name, below) by {
        reveal NamedChild();
      }
      Proof.AscentPrepend(machine, rootKey, places, names, above, name);
      Proof.JoinedPrepend(names, name);
      places := [above] + places;
      names := [name] + names;
      path := "/" + name + path;
      child := parent;
      height := height + 1;
    }
    Proof.PathOfNames(names, path);
    outcome := DirectoryRecovered(if path == "" then "/" else path);
    assert Searched(machine, outcome) by {
      reveal Searched(), Ascent();
    }
  }
}
