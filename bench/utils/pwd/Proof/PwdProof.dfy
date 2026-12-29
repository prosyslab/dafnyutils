include "../Spec/PwdDirectorySpec.dfy"

// The answers of the system calls, and the path that grows by one name at each step upwards.
module PwdProof {
  import W = BenchWorld
  import C = IOContract
  import opened PwdDirectorySpec

  lemma Called(machine: Machine, place: W.DirectoryPosition, request: W.DirectoryRequest,
               response: W.DirectoryResponse)
    requires request.topology == machine.tree && machine.answers(request) == response
    requires Fits(machine, request) && C.DirectoryResponseFields(request, response)
    requires Concerns(request, place)
    ensures Answers(machine, request, request.operation, place, request.name, response)
    ensures Answered(machine, request.operation, place, request.name, response)
    ensures response.err != 0 ==>
              Refused(machine, request.operation, place, request.name, response.err)
  {
    hide *;
    reveal Answered(), Answers(), Refused();
    assert Answers(machine, request, request.operation, place, request.name, response);
  }

  lemma StatusCalled(machine: Machine, before: nat, after: nat, path: W.Path, follow: bool,
                     result: W.IOResult<W.FileStatus>)
    requires C.GetFileStatusSpec(machine.times, machine.failures, before, after, machine.fs, path, follow,
                                 result.Ok?, C.ResultValue(result, W.DEFAULT_FILE_STATUS), C.ResultErrno(result))
    ensures StatusAnswered(machine, path, follow, result)
  {
    hide *;
    reveal StatusAnswered();
  }

  lemma AscentStart(machine: Machine, root: W.HostInodeKey)
    requires machine.here in machine.tree.nodes
    ensures Ascent(machine, root, [machine.here], [])
  {
    hide *;
    reveal Ascent();
  }

  lemma AscentPrepend(machine: Machine, root: W.HostInodeKey, places: seq<W.DirectoryPosition>,
                      names: seq<string>, above: W.DirectoryPosition, name: string)
    requires Ascent(machine, root, places, names)
    requires NamedChild(machine.tree, root, above, name, places[0])
    requires above in machine.tree.nodes && |places| > 0 && places[0] in machine.tree.nodes
    requires Examines(machine, places[0])
    requires Listed(machine, above, machine.tree.nodes[places[0]].status.hostKey, name, 0)
    ensures Ascent(machine, root, [above] + places, [name] + names)
  {
    hide *;
    reveal Ascent();
    var longer := [above] + places;
    var extended := [name] + names;
    forall i: nat {:trigger extended[i]} | i < |extended|
      ensures longer[i] in machine.tree.nodes && longer[i + 1] in machine.tree.nodes
      ensures NamedChild(machine.tree, root, longer[i], extended[i], longer[i + 1])
      ensures Examines(machine, longer[i + 1])
      ensures Listed(machine, longer[i], machine.tree.nodes[longer[i + 1]].status.hostKey, extended[i], 0)
    {
      if i > 0 {
        assert longer[i] == places[i - 1] && longer[i + 1] == places[i] && extended[i] == names[i - 1];
      }
      assert longer[i] in machine.tree.nodes && longer[i + 1] in machine.tree.nodes by {
        reveal NamedChild();
      }
    }
  }

  // The text of the path below the root, one name longer at the front.
  lemma JoinedPrepend(names: seq<string>, name: string)
    ensures "/" + W.JoinSegments([name] + names) ==
            "/" + name + (if names == [] then "" else "/" + W.JoinSegments(names))
  {
    assert ([name] + names)[1..] == names;
  }

  lemma PathOfNames(names: seq<string>, path: string)
    requires path == (if names == [] then "" else "/" + W.JoinSegments(names))
    requires names != [] ==> names[0] != ""
    ensures W.BuildPath(true, names) == (if path == "" then "/" else path)
  {
    if |names| > 1 {
      assert names == [names[0]] + names[1..];
    }
  }
}
