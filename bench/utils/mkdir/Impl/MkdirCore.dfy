include "../Spec/MkdirSpec.dfy"
include "../Proof/MkdirProof.dfy"

module MkdirCore {
  import BenchIO
  import C = IOContract
  import Utf8 = Utf8Semantics
  import Proof = MkdirProof
  import opened BenchWorld
  import opened Emission
  import opened MkdirSchema
  import opened MkdirSpec

  method Create(verbose: bool, path: string, io: BenchIO.IO) returns (part: Part, err: int)
    modifies io.fsRegion
    ensures part == OperandPart(verbose, path, err)
    ensures C.CreateDirectorySpec(old(io.fs()), old(io.now()), old(io.trustedFilesystem()), old(io.umask()),
                                  io.fs(), path, RequestedMode, err == 0, err)
  {
    var result := io.CreateDirectory(path, RequestedMode);
    err := C.ResultErrno(result);
    assert result.Ok? == (err == 0);
    if err != 0 {
      var quoted := io.QuoteArgument(Utf8.Encode(path));
      var reason := io.GetCLocaleErrnoText(err);
      part := Diag(CannotCreateText(quoted, reason));
    } else {
      var text: Bytes := [];
      if verbose {
        var quoted := io.QuoteafPath(path);
        text := CreatedText(quoted);
      }
      part := Out(text);
    }
  }

  method CreateAll(raw: MkdirCmdRaw, io: BenchIO.IO) returns (report: Report)
    requires raw.mode.ModeRun? && raw.operands != []
    modifies io.fsRegion
    ensures PreparedSpec(raw, io, report)
  {
    hide *;
    var parts: seq<Part> := [];
    var failed := false;
    ghost var states := [io.fs()];
    ghost var errs: seq<int> := [];
    assert Creations(raw.operands[..0], states, errs, io.now(), io.umask(), io.trustedFilesystem()) by {
      reveal Creations();
    }
    for i := 0 to |raw.operands|
      invariant |states| == i + 1 && states[0] == old(io.fs()) && states[i] == io.fs()
      invariant Creations(raw.operands[..i], states, errs, old(io.now()), old(io.umask()),
                          old(io.trustedFilesystem()))
      invariant |errs| == i && |parts| == i
      invariant forall k | 0 <= k < i :: parts[k] == OperandPart(raw.verbose, raw.operands[k], errs[k])
      invariant failed <==> exists k | 0 <= k < i :: errs[k] != 0
    {
      var part, err := Create(raw.verbose, raw.operands[i], io);
      Proof.ExtendCreations(raw.operands[..i], states, errs, old(io.now()), old(io.umask()),
                            old(io.trustedFilesystem()), raw.operands[i], io.fs(), err);
      assert raw.operands[..i] + [raw.operands[i]] == raw.operands[..i + 1];
      ghost var earlier := errs;
      states, errs := states + [io.fs()], errs + [err];
      parts := parts + [part];
      assert errs[i] == err;
      assert forall k | 0 <= k < i :: errs[k] == earlier[k];
      failed := failed || err != 0;
    }
    assert raw.operands[..|raw.operands|] == raw.operands;
    report := Report(parts, if failed then 1 else 0);
    assert report == RunReport(raw.verbose, raw.operands, errs) by {
      reveal RunReport();
    }
    reveal PreparedSpec();
  }

  method Prepare(raw: MkdirCmdRaw, io: BenchIO.IO) returns (report: Report)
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
      report := CreateAll(raw, io);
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

  method RunCore(raw: MkdirCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.fsRegion, io.stdoutRegion, io.stderrRegion
    ensures PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  {
    var prepared := Prepare(raw, io);
    exit := Print(prepared, io);
    report := prepared;
  }
}
