include "../Spec/MkfifoSpec.dfy"
include "MkfifoModeCore.dfy"
include "../Proof/MkfifoModeProof.dfy"
include "../Proof/MkfifoProof.dfy"

module MkfifoCore {
  import BenchIO
  import C = IOContract
  import CliTypes
  import P = MkfifoModeCore
  import Proof = MkfifoProof
  import MP = MkfifoModeProof
  import opened BenchWorld
  import opened Emission
  import opened MkfifoSchema
  import opened MkfifoSpec

  // Decides the permission bits before any operand, as GNU does.
  method Choose(permissions: CliTypes.OptionalString, io: BenchIO.IO) returns (choice: ModeChoice)
    ensures Chooses(permissions, io.umask(), choice)
  {
    if permissions.None? {
      return Accepted(DefaultMode);
    }
    var text := permissions.value;
    var umask := io.GetUmask();
    var parsed := P.ParseMode(text);
    if parsed.None? {
      MP.ParseNoneIsInvalid(text);
      return Refused(InvalidModeText);
    }
    MP.ParseSomeDenotes(text, umask);
    var bits := P.ComputeMeaning(parsed.value, umask);
    choice := if bits & !PERMISSION_BITS == 0 then Accepted(bits) else Refused(SpecialBitsText);
  }

  // One operand: create the FIFO and, with -m, set its permissions.
  method MakeFifo(path: string, setMode: bool, bits: bv32, io: BenchIO.IO) returns (part: Part, ghost outcome: Outcome)
    modifies io.fsRegion
    ensures part == OperandPart(path, outcome)
    ensures MakesFifo(old(io.fs()), io.fs(), path, setMode, bits, old(io.now()), old(io.umask()),
                      old(io.trustedFilesystem()), old(io.trustedNativeFailures()), outcome)
  {
    hide C.CreateSpecialNodeSpec;
    hide C.SetFileModeSpec;
    var created := io.CreateSpecialNode(path, FifoNode, bits, 0, 0);
    var err := C.ResultErrno(created);
    outcome := if created.Ok? then Created else NotCreated(err);
    var modeFailed := false;
    if created.Ok? && setMode {
      var changed := io.SetFileMode(path, false, bits);
      err := C.ResultErrno(changed);
      modeFailed := changed.Err?;
      outcome := if changed.Ok? then Created else ModeNotSet(err);
    }
    assert MakesFifo(old(io.fs()), io.fs(), path, setMode, bits, old(io.now()), old(io.umask()),
                     old(io.trustedFilesystem()), old(io.trustedNativeFailures()), outcome);
    part := Out([]);
    if created.Err? {
      var quoted := io.QuoteafPath(path);
      var reason := io.GetCLocaleErrnoText(err);
      part := Diag(CannotCreateText(quoted, reason));
    } else if modeFailed {
      var quoted := io.QuoteafPath(path);
      var reason := io.GetCLocaleErrnoText(err);
      part := Diag(CannotSetModeText(quoted, reason));
    }
  }

  method CreateAll(raw: MkfifoCmdRaw, bits: bv32, io: BenchIO.IO)
    returns (report: Report, ghost states: seq<FileSystem>, ghost outcomes: seq<Outcome>)
    modifies io.fsRegion
    ensures Creations(raw.operands, states, outcomes, raw.permissions.Some?, bits, old(io.now()), old(io.umask()),
                      old(io.trustedFilesystem()), old(io.trustedNativeFailures()))
    ensures states[0] == old(io.fs()) && states[|raw.operands|] == io.fs()
    ensures report == RunReport(raw.operands, outcomes)
  {
    hide *;
    var setMode := raw.permissions.Some?;
    var parts: seq<Part> := [];
    var failed := false;
    states, outcomes := [io.fs()], [];
    assert Creations(raw.operands[..0], states, outcomes, setMode, bits, io.now(), io.umask(),
                     io.trustedFilesystem(), io.trustedNativeFailures()) by {
      reveal Creations();
    }
    for i := 0 to |raw.operands|
      invariant |states| == i + 1 && states[0] == old(io.fs()) && states[i] == io.fs()
      invariant Creations(raw.operands[..i], states, outcomes, setMode, bits, old(io.now()), old(io.umask()),
                          old(io.trustedFilesystem()), old(io.trustedNativeFailures()))
      invariant |outcomes| == i && |parts| == i
      invariant forall k | 0 <= k < i :: parts[k] == OperandPart(raw.operands[k], outcomes[k])
      invariant failed <==> exists k | 0 <= k < i :: !outcomes[k].Created?
    {
      var part, outcome := MakeFifo(raw.operands[i], setMode, bits, io);
      Proof.ExtendCreations(raw.operands[..i], states, outcomes, setMode, bits, old(io.now()), old(io.umask()),
                            old(io.trustedFilesystem()), old(io.trustedNativeFailures()),
                            raw.operands[i], io.fs(), outcome);
      assert raw.operands[..i] + [raw.operands[i]] == raw.operands[..i + 1];
      ghost var earlier := outcomes;
      states, outcomes := states + [io.fs()], outcomes + [outcome];
      parts := parts + [part];
      assert outcomes[i] == outcome;
      assert forall k | 0 <= k < i :: outcomes[k] == earlier[k];
      var succeeded := part.Out?;
      assert succeeded == outcome.Created? by {
        reveal OperandPart();
      }
      failed := failed || !succeeded;
    }
    assert raw.operands[..|raw.operands|] == raw.operands;
    report := Report(parts, if failed then 1 else 0);
    assert report == RunReport(raw.operands, outcomes) by {
      reveal RunReport();
    }
  }

  method Prepare(raw: MkfifoCmdRaw, io: BenchIO.IO) returns (report: Report)
    modifies io.fsRegion
    ensures PreparedSpec(raw, io, report)
  {
    match raw.mode
    case ModeHelp => return Printed(HelpText(), 0);
    case ModeVersion => return Printed(VersionText(), 0);
    case ModeRun =>
      if raw.operands == [] {
        return Rejected(MissingOperandText(), 1);
      }
      var choice := Choose(raw.permissions, io);
      match choice
      case Refused(message) => return Rejected(message, 1);
      case Accepted(bits) =>
        ghost var states, outcomes;
        report, states, outcomes := CreateAll(raw, bits, io);
  }

  method Print(report: Report, io: BenchIO.IO) returns (exit: int)
    modifies io.stdoutRegion, io.stderrRegion
    ensures Emitted(io, report, OnWriteError, exit)
  {
    var output := Output(report.parts);
    var committed: nat, outErr := 0, 0;
    var reason := "";
    if output != [] {
      var result := io.WriteStdout(output);
      committed, outErr := C.WriteResultCommitted(result), C.ResultErrno(result);
      reason := io.GetCLocaleErrnoText(outErr);
    }
    var errors := ErrorOutput(report.parts, OnWriteError, committed, outErr, reason);
    var errCommitted: nat, errErr := 0, 0;
    if errors != [] {
      var result := io.WriteStderr(errors);
      errCommitted, errErr := C.WriteResultCommitted(result), C.ResultErrno(result);
    }
    exit := if outErr != 0 || errErr != 0 then OnWriteError.exit else report.exit;
    assert StdoutWritten(old(io.stdout()), io.trustedStreams(), io.stdout(), output, committed, outErr);
    assert StderrWritten(old(io.stderr()), io.trustedStreams(), io.stderr(),
                         ErrorOutput(report.parts, OnWriteError, committed, outErr, C.CLocaleErrnoTextResult(outErr)),
                         errCommitted, errErr);
  }

  method RunCore(raw: MkfifoCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.fsRegion, io.stdoutRegion, io.stderrRegion
    ensures PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  {
    var prepared := Prepare(raw, io);
    exit := Print(prepared, io);
    report := prepared;
  }
}
