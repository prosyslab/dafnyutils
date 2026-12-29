include "../../../core/IO.dfy"
include "../Spec/PwdSpec.dfy"
include "PwdRecoveryCore.dfy"
include "../Proof/PwdProof.dfy"
include "../Proof/PwdRecoveryIOProof.dfy"

module PwdLogicalCore {
  import BenchIO
  import W = BenchWorld
  import C = IOContract
  import opened PwdDirectorySpec
  import PwdSpec
  import RecoveryCore = PwdRecoveryCore
  import Proof = PwdProof
  import Native = PwdRecoveryIOProof

  method SelectLogical(pwd: string, io: BenchIO.IO) returns (accepted: bool)
    modifies io.directoryStateRegion, io.statusObservationsRegion
    ensures PwdExamined(old(PwdSpec.MachineOf(io)), pwd, accepted)
    ensures PwdSpec.MachineOf(io) == old(PwdSpec.MachineOf(io))
  {
    hide *;
    reveal PwdSpec.MachineOf(), RecoveryCore.NextRequest();
    ghost var machine := PwdSpec.MachineOf(io);
    if !LogicalTextFields(pwd) {
      assert PwdExamined(machine, pwd, false) by {
        reveal PwdExamined();
      }
      return false;
    }
    ghost var cursor := io.statusCursor();
    var named := io.GetFileStatus(pwd, true);
    Proof.StatusCalled(machine, cursor, io.statusCursor(), pwd, true, named);
    if named.Err? {
      assert PwdExamined(machine, pwd, false) by {
        reveal PwdExamined();
      }
      return false;
    }
    Native.ViewsOfModel(io);
    assert RecoveryCore.CwdNamed(io, machine) by {
      reveal RecoveryCore.CwdNamed();
    }
    RecoveryCore.NextFits(io, machine, W.DirectoryCurrentStatus, 0, 0, "");
    ghost var request := RecoveryCore.NextRequest(io, W.DirectoryCurrentStatus, 0, 0, "");
    var dot := io.GetCwdDirectoryIdentity();
    Native.ViewsOfModel(io);
    ghost var response := machine.answers(request);
    assert C.DirectoryResponseFields(request, response) by {
      reveal C.DirectoryOperationSpec();
    }
    Native.OperationPosition(request, machine.answers, response, io.directoryPosition(),
                             io.directoryCapabilities(), io.directoryOrdinal(), io.statusCursor()) by {
      reveal C.DirectoryOperationSpec();
    }
    assert Concerns(request, machine.here) by {
      reveal Concerns();
    }
    Proof.Called(machine, machine.here, request, response);
    accepted := dot.Ok? && dot.v.hostKey == named.v.hostKey;
    assert PwdExamined(machine, pwd, accepted) by {
      reveal PwdExamined(), C.DirectoryStatusResultFields();
    }
  }
}
