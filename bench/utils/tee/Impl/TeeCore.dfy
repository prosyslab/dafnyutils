include "../Proof/TeeProof.dfy"
include "../Spec/TeeSpec.dfy"

module TeeCore {
  import BenchIO
  import C = IOContract
  import Errnos
  import opened BenchWorld
  import opened Emission
  import opened TeeProof
  import opened TeeSchema
  import opened TeeSpec

  // Writes `data` to every operand in order.
  method WriteOutputs(append: bool, outputs: seq<Path>, data: Bytes, io: BenchIO.IO)
    returns (results: seq<IOResult<WriteReceipt>>, ghost states: seq<FileSystem>)
    modifies io.fsRegion
    ensures |results| == |outputs| && |states| == |results| + 1
    ensures states[0] == old(io.fs()) && states[|results|] == io.fs()
    ensures forall i: nat | i < |results| ::
              FileWritten(append, outputs[i], data, states[i], states[i + 1], results[i],
                          io.umask(), io.now(), io.credentials(), io.trustedFilesystem())
  {
    results, states := [], [io.fs()];
    for i := 0 to |outputs|
      invariant |results| == i && |states| == i + 1
      invariant states[0] == old(io.fs()) && states[i] == io.fs()
      invariant forall k: nat | k < i ::
          FileWritten(append, outputs[k], data, states[k], states[k + 1], results[k],
                      io.umask(), io.now(), io.credentials(), io.trustedFilesystem())
    {
      var result;
      if append {
        result := io.AppendFile(outputs[i], data);
      } else {
        result := io.WriteFile(outputs[i], data);
      }
      results, states := results + [result], states + [io.fs()];
    }
  }

  method ErrorLines(outputs: seq<Path>, results: seq<IOResult<WriteReceipt>>, io: BenchIO.IO)
    returns (opening: Bytes, writing: Bytes, closing: Bytes, failed: bool)
    requires |results| == |outputs|
    ensures opening == OutputErrors(outputs, results, Opening)
    ensures writing == OutputErrors(outputs, results, Writing)
    ensures closing == OutputErrors(outputs, results, Closing)
    ensures failed <==> exists i: nat | i < |results| :: results[i].Err?
  {
    opening, writing, closing, failed := [], [], [], false;
    for i := 0 to |outputs|
      invariant opening == OutputErrors(outputs[..i], results[..i], Opening)
      invariant writing == OutputErrors(outputs[..i], results[..i], Writing)
      invariant closing == OutputErrors(outputs[..i], results[..i], Closing)
      invariant failed <==> exists k: nat | k < i :: results[k].Err?
    {
      OutputErrorsNext(outputs, results, i, Opening);
      OutputErrorsNext(outputs, results, i, Writing);
      OutputErrorsNext(outputs, results, i, Closing);
      if results[i].Err? {
        failed := true;
        var reason := io.GetCLocaleErrnoText(C.IOErrorErrno(results[i].e));
        var line := OutputErrorText(outputs[i], reason);
        if FailedIn(results[i], Opening) {
          opening := opening + line;
        } else if FailedIn(results[i], Closing) {
          closing := closing + line;
        } else {
          writing := writing + line;
        }
      }
    }
    assert outputs[..|outputs|] == outputs && results[..|results|] == results;
  }

  // Reads standard input, writes the files and collects what goes to the two streams.
  method Prepare(raw: TeeCmdRaw, io: BenchIO.IO) returns (copy: Copy)
    modifies io.fsRegion, io.stdinRegion
    ensures PreparedSpec(raw, io, copy)
  {
    hide *;
    var stdinFile := io.GetStandardFile(StandardInput);
    var read := io.ReadStdin();
    var data := C.ReadResultData(read);
    var results, states := WriteOutputs(raw.append, raw.operands, data, io);
    var opening, writing, closing, failed := ErrorLines(raw.operands, results, io);
    var later := writing;
    if read.Err? {
      var reason := io.GetCLocaleErrnoText(C.IOErrorErrno(read.e));
      later := later + ReadErrorText(reason);
    }
    later := later + closing;
    var closed := stdinFile.Err? && C.IOErrorErrno(stdinFile.e) == Errnos.EBADF;
    if closed {
      var reason := io.GetCLocaleErrnoText(Errnos.EBADF);
      later := later + CloseInputText(reason);
    }
    copy := Copy(opening, data, later, if read.Err? || closed || failed then 1 else 0);
    assert PreparedSpec(raw, io, copy) by {
      reveal PreparedSpec, ErrorReason;
      assert states[0] == old(io.fs()) && states[|results|] == io.fs();
      assert copy.laterErrors ==
             OutputErrors(raw.operands, results, Writing) +
             (if read.Err? then ReadErrorText(ErrorReason(read.e)) else []) +
             OutputErrors(raw.operands, results, Closing) +
             (if closed then CloseInputText(C.CLocaleErrnoTextResult(Errnos.EBADF)) else []);
    }
  }

  method PrintCopy(copy: Copy, io: BenchIO.IO) returns (exit: int)
    modifies io.stdoutRegion, io.stderrRegion
    ensures Copied(old(io.stdout()), old(io.stderr()), old(io.trustedStreams()), io.stdout(), io.stderr(), copy, exit)
  {
    var committed: nat, outErr := 0, 0;
    var line: Bytes := [];
    if copy.data != [] {
      var result := io.WriteStdout(copy.data);
      committed, outErr := C.WriteResultCommitted(result), C.ResultErrno(result);
      if outErr != 0 {
        var reason := io.GetCLocaleErrnoText(outErr);
        line := StandardOutputText(reason);
      }
    }
    assert line == StandardOutputFailure(outErr);
    var errors := copy.openErrors + line + copy.laterErrors;
    var errCommitted: nat, errErr := 0, 0;
    if errors != [] {
      var result := io.WriteStderr(errors);
      errCommitted, errErr := C.WriteResultCommitted(result), C.ResultErrno(result);
    }
    exit := if outErr != 0 || errErr != 0 then 1 else copy.exit;
    assert StdoutWritten(old(io.stdout()), io.trustedStreams(), io.stdout(), copy.data, committed, outErr);
    assert StderrWritten(old(io.stderr()), io.trustedStreams(), io.stderr(), errors, errCommitted, errErr);
  }

  // --help and --version.
  method PrintText(report: Report, io: BenchIO.IO) returns (exit: int)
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

  method RunCore(raw: TeeCmdRaw, io: BenchIO.IO) returns (exit: int)
    modifies io.fsRegion, io.stdinRegion, io.stdoutRegion, io.stderrRegion
    ensures Spec(raw, io, exit)
  {
    hide HelpText, VersionText;
    match raw.mode
    case ModeHelp => exit := PrintText(Printed(HelpText(), 0), io);
    case ModeVersion => exit := PrintText(Printed(VersionText(), 0), io);
    case ModeRun =>
      var copy := Prepare(raw, io);
      exit := PrintCopy(copy, io);
  }
}
