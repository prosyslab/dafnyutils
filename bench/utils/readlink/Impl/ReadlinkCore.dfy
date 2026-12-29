include "../Spec/ReadlinkSpec.dfy"

module ReadlinkCore {
  import BenchIO
  import C = IOContract
  import R = Results
  import Utf8 = Utf8Semantics
  import Spec = ReadlinkSpec
  import opened BenchWorld
  import opened Emission
  import opened ReadlinkSchema

  method RenderName(raw: ReadlinkCmdRaw, verbose: bool, path: string, result: IOResult<Path>, io: BenchIO.IO)
    returns (part: Part)
    ensures part == Spec.NamePart(raw, verbose, path, result)
  {
    hide *;
    reveal Spec.NamePart(), ErrorReason(), C.GetCLocaleErrnoTextSpec(), C.ResultErrno(), C.IOErrorErrno();
    match result {
      case Ok(target) =>
        part := Out(Utf8.Encode(target) + Spec.Delimiter(raw));
      case Err(_) =>
        part := Diag([]);
        if verbose {
          var reason := io.GetCLocaleErrnoText(C.ResultErrno(result));
          part := Diag(Spec.PathErrorText(path, reason));
        }
    }
  }

  method Prepare(raw: ReadlinkCmdRaw, io: BenchIO.IO) returns (report: Report)
    modifies io.directoryStateRegion
    ensures Spec.PreparedSpec(raw, io, report)
  {
    hide *;
    reveal Spec.PreparedSpec(), Spec.ReadOne(), Printed(), Rejected(), Spec.Warnings();
    if !raw.mode.ModeRun? {
      return Printed(if raw.mode.ModeHelp? then Spec.HelpText() else Spec.VersionText(), 0);
    }
    if raw.operands == [] {
      return Rejected(Spec.MissingOperandText(), 1);
    }
    var environment := io.GetEnv("POSIXLY_CORRECT");
    var verbose := raw.verbose || environment.Ok?;
    assert verbose == (raw.verbose || "POSIXLY_CORRECT" in io.env()) by {
      reveal C.GetEnvSpec(), C.GetEnvContractFields();
    }
    var names: seq<Part> := [];
    var exit := 0;
    ghost var contexts: seq<CwdContext> := [io.cwdContext()];
    ghost var results: seq<IOResult<Path>> := [];
    for i := 0 to |raw.operands|
      invariant |contexts| == i + 1 && |results| == i && |names| == i
      invariant contexts[0] == old(io.cwdContext()) && contexts[i] == io.cwdContext()
      invariant io.directoryModel() == old(io.directoryModel())
      invariant forall j: nat | j < i ::
          Spec.ReadOne(old(io.fs()), old(io.trustedNativeFailures()), raw.operands[j], contexts[j],
                       contexts[j + 1], results[j]) &&
          names[j] == Spec.NamePart(raw, verbose, raw.operands[j], results[j])
      invariant exit == (if forall j: nat | j < i :: results[j].Ok? then 0 else 1)
    {
      var path := raw.operands[i];
      var result: IOResult<Path>;
      if path == "" {
        result := R.Err(NoSuchFile);
      } else {
        result := io.ReadLinkAtCwd(path);
      }
      var name := RenderName(raw, verbose, path, result, io);
      assert forall j: nat | j < i :: (results + [result])[j] == results[j];
      assert forall j: nat | j <= i :: (contexts + [io.cwdContext()])[j] == contexts[j];
      names, results, contexts := names + [name], results + [result], contexts + [io.cwdContext()];
      if !result.Ok? {
        exit := 1;
      }
    }
    report := Report(Spec.Warnings(raw) + names, exit);
  }

  method Print(report: Report, io: BenchIO.IO) returns (exit: int)
    modifies io.stdoutRegion, io.stderrRegion
    ensures Emitted(io, report, Spec.OnWriteError, exit)
  {
    var output := Output(report.parts);
    var committed: nat, outErr := 0, 0;
    var reason := "";
    if output != [] {
      var result := io.WriteStdout(output);
      committed, outErr := C.WriteResultCommitted(result), C.ResultErrno(result);
      reason := io.GetCLocaleErrnoText(outErr);
    }
    var errors := ErrorOutput(report.parts, Spec.OnWriteError, committed, outErr, reason);
    var errCommitted: nat, errErr := 0, 0;
    if errors != [] {
      var result := io.WriteStderr(errors);
      errCommitted, errErr := C.WriteResultCommitted(result), C.ResultErrno(result);
    }
    exit := if outErr != 0 || errErr != 0 then Spec.OnWriteError.exit else report.exit;
    assert StdoutWritten(old(io.stdout()), io.trustedStreams(), io.stdout(), output, committed, outErr);
    assert StderrWritten(old(io.stderr()), io.trustedStreams(), io.stderr(),
                         ErrorOutput(report.parts, Spec.OnWriteError, committed, outErr,
                                     C.CLocaleErrnoTextResult(outErr)),
                         errCommitted, errErr);
  }

  method RunCore(raw: ReadlinkCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.directoryStateRegion, io.stdoutRegion, io.stderrRegion
    ensures Spec.PreparedSpec(raw, io, report) && Emitted(io, report, Spec.OnWriteError, exit)
  {
    var prepared := Prepare(raw, io);
    exit := Print(prepared, io);
    report := prepared;
  }
}
