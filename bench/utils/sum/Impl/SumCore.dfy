include "../Proof/SumProof.dfy"
include "../Spec/SumSpec.dfy"

module SumCore {
  import BenchIO
  import C = IOContract
  import Errnos
  import opened BenchWorld
  import opened Emission
  import opened InputFiles
  import opened SumSchema
  import opened SumSpec

  method SysvChecksumOf(data: Bytes) returns (checksum: nat)
    ensures checksum == SysvChecksum(data)
  {
    var sum: nat := 0;
    for i := 0 to |data|
      invariant sum == ByteTotal(data[..i])
    {
      assert data[..i + 1][..i] == data[..i];
      sum := sum + data[i] as nat;
    }
    assert data[..|data|] == data;
    var total := sum % 0x1_0000_0000;
    var folded := total % 0x10000 + total / 0x10000;
    checksum := folded % 0x10000 + folded / 0x10000;
  }

  method BsdChecksumOf(data: Bytes) returns (checksum: nat)
    ensures BsdChecksum(data, checksum)
  {
    checksum := 0;
    ghost var sums: seq<nat> := [0];
    for i := 0 to |data|
      invariant |sums| == i + 1 && sums[0] == 0 && sums[i] == checksum
      invariant forall j: nat | j < i ::
          sums[j + 1] == (sums[j] / 2 + sums[j] % 2 * 0x8000 + data[j] as nat) % 0x10000
    {
      checksum := (checksum / 2 + checksum % 2 * 0x8000 + data[i] as nat) % 0x10000;
      sums := sums + [checksum];
    }
  }

  method WriteOf(cmd: SumCmdRaw, input: Input, result: IOResult<Bytes>, io: BenchIO.IO) returns (write: Part)
    ensures InputWrite(cmd, input, result, write)
  {
    match result
    case Ok(data) =>
      var checksum;
      if cmd.algorithm.Sysv? {
        checksum := SysvChecksumOf(data);
      } else {
        checksum := BsdChecksumOf(data);
      }
      write := Out(Line(cmd, input, checksum, |data|));
    case Err(error) =>
      var reason := io.GetCLocaleErrnoText(C.IOErrorErrno(error));
      write := Diag(InputErrorText(input, reason));
  }

  // Reads every input in order.
  method ReadInputs(inputs: seq<Input>, io: BenchIO.IO) returns (results: seq<IOResult<Bytes>>)
    modifies io.stdinRegion
    ensures InputsRead(inputs, io.fs(), io.trustedStreams(), old(io.stdin()), io.stdin(), results)
  {
    results := [];
    ghost var states := [io.stdin()];
    for i := 0 to |inputs|
      invariant |results| == i && |states| == i + 1
      invariant states[0] == old(io.stdin()) && states[i] == io.stdin()
      invariant forall j: nat | j < i ::
          InputRead(inputs[j], io.fs(), io.trustedStreams(), states[j], states[j + 1], results[j])
    {
      var result;
      match inputs[i] {
        case Stdin => result := io.ReadStdin();
        case File(path) => result := io.ReadFile(path);
      }
      results := results + [result];
      states := states + [io.stdin()];
    }
  }

  method Render(cmd: SumCmdRaw, inputs: seq<Input>, results: seq<IOResult<Bytes>>, closing: seq<Part>, io: BenchIO.IO)
    returns (report: Report)
    requires |results| == |inputs|
    ensures RunReport(cmd, inputs, results, closing, report)
  {
    hide *;
    var writes: seq<Part> := [];
    var failed := false;
    for i := 0 to |inputs|
      invariant |writes| == i
      invariant forall j: nat | j < i :: InputWrite(cmd, inputs[j], results[j], writes[j])
      invariant failed <==> exists j: nat | j < i :: results[j].Err?
    {
      var write := WriteOf(cmd, inputs[i], results[i], io);
      writes := writes + [write];
      failed := failed || results[i].Err?;
    }
    report := Report(writes + closing, if failed || closing != [] then 1 else 0);
    assert RunReport(cmd, inputs, results, closing, report) by {
      reveal RunReport;
    }
  }

  method Prepare(raw: SumCmdRaw, io: BenchIO.IO) returns (report: Report)
    modifies io.stdinRegion
    ensures PreparedSpec(raw, io, report)
  {
    hide HelpText, VersionText;
    if raw.mode.ModeHelp? {
      return Printed(HelpText(), 0);
    }
    if raw.mode.ModeVersion? {
      return Printed(VersionText(), 0);
    }
    var inputs := InputsOf(raw.operands);
    var stdinFile := io.GetStandardFile(StandardInput);
    var closing: seq<Part> := [];
    if Stdin in inputs && stdinFile.Err? && C.IOErrorErrno(stdinFile.e) == Errnos.EBADF {
      var reason := io.GetCLocaleErrnoText(Errnos.EBADF);
      closing := [Diag(CloseInputText(reason))];
    }
    assert closing == ClosingWrites(inputs, stdinFile);
    var results := ReadInputs(inputs, io);
    report := Render(raw, inputs, results, closing, io);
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

  method RunCore(raw: SumCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.stdinRegion, io.stdoutRegion, io.stderrRegion
    ensures PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  {
    var prepared := Prepare(raw, io);
    exit := Print(prepared, io);
    report := prepared;
  }
}
