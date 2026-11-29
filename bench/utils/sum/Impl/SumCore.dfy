include "../../../core/IO.dfy"
include "../../../core/IOContract.dfy"
include "../../../core/Utf8.dfy"
include "../../../core/StringEscaping.dfy"
include "../Spec/SumSchema.dfy"
include "../Spec/SumSpec.dfy"

module SumCore {
  import BenchIO
  import BenchWorld
  import Schema = SumSchema
  import Spec = SumSpec
  import C = IOContract
  import Utf8 = Utf8Semantics
  import SE = StringEscaping

  type Streams = (BenchWorld.TrustedStreamRequest) -> BenchWorld.TrustedStreamResult

  // ---------------------------------------------------------------------------
  // Checksums

  // Spec.ByteTotal peels bytes off the front; the loop adds them at the back.
  lemma ByteTotalAppend(prefix: BenchWorld.Bytes, b: BenchWorld.RawByte)
    ensures Spec.ByteTotal(prefix + [b]) == Spec.ByteTotal(prefix) + b as nat
    decreases |prefix|
  {
    if |prefix| == 0 {
      assert [b][1..] == [];
    } else {
      assert (prefix + [b])[1..] == prefix[1..] + [b];
      ByteTotalAppend(prefix[1..], b);
    }
  }

  lemma ByteTotalSnoc(data: BenchWorld.Bytes, k: nat)
    requires k < |data|
    ensures Spec.ByteTotal(data[..k + 1]) == Spec.ByteTotal(data[..k]) + data[k] as nat
  {
    assert data[..k + 1] == data[..k] + [data[k]];
    ByteTotalAppend(data[..k], data[k]);
  }

  method SysvChecksumMethod(data: BenchWorld.Bytes) returns (checksum: nat)
    ensures checksum == Spec.SysvChecksum(data)
  {
    var total: nat := 0;
    for k := 0 to |data|
      invariant total == Spec.ByteTotal(data[..k])
    {
      ByteTotalSnoc(data, k);
      total := total + data[k] as nat;
    }
    assert data[..|data|] == data;
    var s := total % 0x1_0000_0000;
    var r := s % 0x10000 + s / 0x10000;
    checksum := r % 0x10000 + r / 0x10000;
  }

  method BsdChecksumMethod(data: BenchWorld.Bytes) returns (checksum: nat)
    ensures Spec.BsdChecksum(data, checksum)
  {
    checksum := 0;
    ghost var states: seq<nat> := [0];
    for k := 0 to |data|
      invariant checksum < 0x10000
      invariant |states| == k + 1 && states[0] == 0 && states[k] == checksum
      invariant forall i: nat | i < k ::
          states[i] < 0x10000
          && states[i + 1] == (Spec.RotateRight16(states[i]) + data[i] as nat) % 0x10000
    {
      checksum := (Spec.RotateRight16(checksum) + data[k] as nat) % 0x10000;
      states := states + [checksum];
    }
    assert Spec.BsdChecksumWitness(data, checksum, states);
  }

  method ChecksumMethod(sysv: bool, data: BenchWorld.Bytes) returns (checksum: nat)
    ensures Spec.Checksum(sysv, data, checksum)
  {
    if sysv {
      checksum := SysvChecksumMethod(data);
    } else {
      checksum := BsdChecksumMethod(data);
    }
  }

  // ---------------------------------------------------------------------------
  // One input

  method ReadErrorMessageMethod(io: BenchIO.IO, input: Schema.Input, err: BenchWorld.IOError)
    returns (msg: BenchWorld.Bytes)
    ensures msg == Spec.ReadErrorMessage(input, err)
  {
    var text := io.GetCLocaleErrnoText(C.IOErrorErrno(err));
    msg := Utf8.Encode("sum: ")
    + SE.SpecQuoteFBytes(Utf8.Encode(Spec.InputName(input)))
    + Utf8.Encode(": " + text + "\n");
  }

  method ProcessInput(
    io: BenchIO.IO, sysv: bool, printNames: bool, input: Schema.Input,
    result: BenchWorld.IOResult<BenchWorld.Bytes>)
    returns (line: BenchWorld.Bytes, errorPiece: BenchWorld.Bytes, failed: bool)
    ensures Spec.InputStepRelation(sysv, printNames, input, result, line, errorPiece, failed)
  {
    match result
    case Ok(data) =>
      var checksum := ChecksumMethod(sysv, data);
      line := Spec.OutputLine(sysv, checksum, Spec.Blocks(sysv, |data|), printNames, input);
      errorPiece := [];
      failed := false;
    case Err(err) =>
      line := [];
      errorPiece := ReadErrorMessageMethod(io, input, err);
      failed := true;
  }

  // ---------------------------------------------------------------------------
  // The trace of the first k inputs

  ghost predicate PrefixTrace(
    cmd: Schema.SumCmd, preFs: BenchWorld.FileSystem, preStreams: Streams, k: nat,
    observations: seq<Spec.InputObservation>, stdinStates: seq<BenchWorld.Bytes>,
    output: BenchWorld.Bytes, errorOutput: BenchWorld.Bytes, hadError: bool)
  {
    var sysv := cmd.mode == Schema.ModeRunSysv;
    k <= |cmd.inputs|
    && |observations| == k
    && |stdinStates| == k + 1
    && (forall i: nat | i < k ::
          stdinStates[i + 1] == (if cmd.inputs[i].Stdin? then C.ObservedReadStdinRemainingFields(stdinStates[i], preStreams)
                                 else stdinStates[i]))
    && (forall i: nat | i < k ::
          Spec.ReadResultRelation(cmd.inputs[i], preFs, stdinStates[i], observations[i].result, preStreams)
          && Spec.InputStepRelation(sysv, cmd.printNames, cmd.inputs[i], observations[i].result,
                                    observations[i].line, observations[i].errorOutput, observations[i].failed))
    && output == Spec.Concat(Spec.LineFragments(observations))
    && errorOutput == Spec.Concat(Spec.ErrorFragments(observations))
    && hadError == Spec.HasFailedObservation(observations)
  }

  // Spec.Concat peels fragments off the front; the loop appends at the back.
  lemma ConcatSnoc(fragments: seq<BenchWorld.Bytes>, tail: BenchWorld.Bytes)
    ensures Spec.Concat(fragments + [tail]) == Spec.Concat(fragments) + tail
    decreases |fragments|
  {
    if |fragments| == 0 {
      assert Spec.Concat([tail]) == tail + Spec.Concat([]);
    } else {
      assert (fragments + [tail])[1..] == fragments[1..] + [tail];
      ConcatSnoc(fragments[1..], tail);
    }
  }

  lemma HasFailedSnoc(observations: seq<Spec.InputObservation>, observation: Spec.InputObservation)
    ensures Spec.HasFailedObservation(observations + [observation])
         == (Spec.HasFailedObservation(observations) || observation.failed)
  {
    var all := observations + [observation];
    if Spec.HasFailedObservation(all) {
      var i: nat :| i < |all| && all[i].failed;
      if i < |observations| {
        assert observations[i].failed;
      }
    }
    if observation.failed {
      assert all[|observations|].failed;
    } else if Spec.HasFailedObservation(observations) {
      var i: nat :| i < |observations| && observations[i].failed;
      assert all[i].failed;
    }
  }

  lemma {:isolate_assertions} ExtendPrefixTrace(
    cmd: Schema.SumCmd, preFs: BenchWorld.FileSystem, preStreams: Streams, k: nat,
    observations: seq<Spec.InputObservation>, stdinStates: seq<BenchWorld.Bytes>,
    output: BenchWorld.Bytes, errorOutput: BenchWorld.Bytes, hadError: bool,
    observation: Spec.InputObservation, nextStdin: BenchWorld.Bytes)
    requires PrefixTrace(cmd, preFs, preStreams, k, observations, stdinStates, output, errorOutput, hadError)
    requires k < |cmd.inputs|
    requires nextStdin == (if cmd.inputs[k].Stdin? then C.ObservedReadStdinRemainingFields(stdinStates[k], preStreams)
                           else stdinStates[k])
    requires Spec.ReadResultRelation(cmd.inputs[k], preFs, stdinStates[k], observation.result, preStreams)
    requires Spec.InputStepRelation(cmd.mode == Schema.ModeRunSysv, cmd.printNames, cmd.inputs[k],
                                    observation.result, observation.line, observation.errorOutput,
                                    observation.failed)
    ensures PrefixTrace(cmd, preFs, preStreams, k + 1, observations + [observation], stdinStates + [nextStdin],
                        output + observation.line, errorOutput + observation.errorOutput,
                        hadError || observation.failed)
  {
    var all := observations + [observation];
    var states := stdinStates + [nextStdin];
    var sysv := cmd.mode == Schema.ModeRunSysv;
    forall i: nat | i < k + 1
      ensures states[i + 1] == (if cmd.inputs[i].Stdin? then C.ObservedReadStdinRemainingFields(states[i], preStreams)
                                else states[i])
      ensures Spec.ReadResultRelation(cmd.inputs[i], preFs, states[i], all[i].result, preStreams)
      ensures Spec.InputStepRelation(sysv, cmd.printNames, cmd.inputs[i], all[i].result,
                                     all[i].line, all[i].errorOutput, all[i].failed)
    {
      if i < k {
        assert states[i] == stdinStates[i] && states[i + 1] == stdinStates[i + 1];
        assert all[i] == observations[i];
      } else {
        assert states[i] == stdinStates[k] && states[i + 1] == nextStdin;
        assert all[i] == observation;
      }
    }
    assert Spec.LineFragments(all) == Spec.LineFragments(observations) + [observation.line];
    assert Spec.ErrorFragments(all) == Spec.ErrorFragments(observations) + [observation.errorOutput];
    ConcatSnoc(Spec.LineFragments(observations), observation.line);
    ConcatSnoc(Spec.ErrorFragments(observations), observation.errorOutput);
    HasFailedSnoc(observations, observation);
  }

  // All inputs have been processed: some trace covers every input and runs
  // standard input from preStdin to postStdin.
  ghost predicate RunSummary(
    cmd: Schema.SumCmd, preFs: BenchWorld.FileSystem, preStdin: BenchWorld.Bytes, postStdin: BenchWorld.Bytes,
    preStreams: Streams, output: BenchWorld.Bytes, errorOutput: BenchWorld.Bytes, hadError: bool)
  {
    exists observations: seq<Spec.InputObservation>, stdinStates: seq<BenchWorld.Bytes> ::
      PrefixTrace(cmd, preFs, preStreams, |cmd.inputs|, observations, stdinStates, output, errorOutput, hadError)
      && stdinStates[0] == preStdin
      && stdinStates[|cmd.inputs|] == postStdin
  }

  // What Prepare plans: help or version text, or the output of every input.
  twostate predicate PreparedSummary(
    raw: Schema.SumCmdRaw, io: BenchIO.IO, exit: int,
    plannedStdout: BenchWorld.Bytes, plannedStderr: BenchWorld.Bytes)
    reads io.stdinRegion
  {
    var cmd := Spec.Command(raw);
    if cmd.mode == Schema.ModeHelp then
      io.stdin() == old(io.stdin())
      && plannedStdout == old(io.stdout()) + Spec.HelpText()
      && plannedStderr == old(io.stderr())
      && exit == 0
    else if cmd.mode == Schema.ModeVersion then
      io.stdin() == old(io.stdin())
      && plannedStdout == old(io.stdout()) + Spec.VersionText()
      && plannedStderr == old(io.stderr())
      && exit == 0
    else
      exists output: BenchWorld.Bytes, errorOutput: BenchWorld.Bytes, hadError: bool ::
        RunSummary(cmd, old(io.fs()), old(io.stdin()), io.stdin(), old(io.trustedStreams()),
                   output, errorOutput, hadError)
        && plannedStdout == old(io.stdout()) + output
        && plannedStderr == old(io.stderr()) + errorOutput
        && exit == (if hadError then 1 else 0)
  }

  // ---------------------------------------------------------------------------
  // Prepare, Flush, RunCore

  // Reads and checksums every input in order, collecting stdout lines and diagnostics.
  method {:isolate_assertions} ProcessInputs(io: BenchIO.IO, cmd: Schema.SumCmd)
    returns (output: BenchWorld.Bytes, errorOutput: BenchWorld.Bytes, hadError: bool)
    modifies io.stdinRegion
    ensures RunSummary(cmd, old(io.fs()), old(io.stdin()), io.stdin(), old(io.trustedStreams()),
                       output, errorOutput, hadError)
  {
    ghost var preFs := io.fs();
    ghost var preStreams := io.trustedStreams();
    ghost var preStdin := io.stdin();
    var sysv := cmd.mode == Schema.ModeRunSysv;
    output := [];
    errorOutput := [];
    hadError := false;
    ghost var observations: seq<Spec.InputObservation> := [];
    ghost var stdinStates: seq<BenchWorld.Bytes> := [preStdin];

    for k := 0 to |cmd.inputs|
      invariant PrefixTrace(cmd, preFs, preStreams, k, observations, stdinStates, output, errorOutput, hadError)
      invariant stdinStates[0] == preStdin && stdinStates[k] == io.stdin()
      invariant io.fs() == preFs && io.trustedStreams() == preStreams
    {
      var input := cmd.inputs[k];
      var result: BenchWorld.IOResult<BenchWorld.Bytes>;
      ghost var before := io.stdin();
      match input {
        case Stdin =>
          result := io.ReadStdin();
        case File(path) =>
          result := io.ReadFile(path);
      }
      assert Spec.ReadResultRelation(input, preFs, before, result, preStreams);
      var line, errorPiece, failed := ProcessInput(io, sysv, cmd.printNames, input, result);
      ghost var observation := Spec.InputObservation(result, line, errorPiece, failed);
      ExtendPrefixTrace(cmd, preFs, preStreams, k, observations, stdinStates,
                        output, errorOutput, hadError, observation, io.stdin());
      observations := observations + [observation];
      stdinStates := stdinStates + [io.stdin()];
      output := output + line;
      errorOutput := errorOutput + errorPiece;
      hadError := hadError || failed;
    }
    // observations and stdinStates witness RunSummary.
    assert PrefixTrace(cmd, preFs, preStreams, |cmd.inputs|, observations, stdinStates, output, errorOutput, hadError);
  }

  method {:isolate_assertions} Prepare(raw: Schema.SumCmdRaw, io: BenchIO.IO)
    returns (exit: int, plannedOut: BenchWorld.Bytes, plannedErr: BenchWorld.Bytes)
    modifies io.stdinRegion
    ensures PreparedSummary(raw, io, exit, old(io.stdout()) + plannedOut, old(io.stderr()) + plannedErr)
  {
    var cmd := Spec.Command(raw);
    if cmd.mode == Schema.ModeHelp {
      plannedOut := Spec.HelpText();
      plannedErr := [];
      exit := 0;
      return;
    }
    if cmd.mode == Schema.ModeVersion {
      plannedOut := Spec.VersionText();
      plannedErr := [];
      exit := 0;
      return;
    }
    var hadError;
    plannedOut, plannedErr, hadError := ProcessInputs(io, cmd);
    exit := if hadError then 1 else 0;
  }

  method Flush(io: BenchIO.IO, out: BenchWorld.Bytes, diagnostics: BenchWorld.Bytes, normalExit: int)
    returns (exit: int)
    modifies io.stdoutRegion, io.stderrRegion
    ensures Spec.EmitFields(old(io.trustedStreams()), old(io.stdout()), old(io.stderr()),
                            io.stdout(), io.stderr(), out, diagnostics, normalExit, exit)
  {
    var outErr := 0;
    if out != [] {
      var written := io.WriteStdout(out);
      outErr := C.ResultErrno(written);
    }
    var errors := diagnostics;
    if outErr != 0 {
      // GNU sum reports a failed stdout write without the errno text.
      errors := errors + Spec.StreamWriteErrorMessage;
    }
    assert errors == diagnostics + (if outErr == 0 then [] else Spec.StreamWriteErrorMessage);
    var errErr := 0;
    if errors != [] {
      var diagnosed := io.WriteStderr(errors);
      errErr := C.ResultErrno(diagnosed);
      assert C.WriteStderrSpec(old(io.stderr()), io.trustedStreams(), io.stderr(),
                               errors, C.WriteResultCommitted(diagnosed), errErr);
    }
    exit := if outErr != 0 || errErr != 0 then 1 else normalExit;
  }

  twostate predicate CoreSummary(raw: Schema.SumCmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdinRegion, io.stdoutRegion, io.stderrRegion
  {
    exists out: BenchWorld.Bytes, diagnostics: BenchWorld.Bytes, normalExit: int ::
      PreparedSummary(raw, io, normalExit, old(io.stdout()) + out, old(io.stderr()) + diagnostics)
      && Spec.Emission(raw, io, out, diagnostics, normalExit, exit)
  }

  method RunCore(raw: Schema.SumCmdRaw, io: BenchIO.IO) returns (exit: int)
    modifies io.stdinRegion, io.stdoutRegion, io.stderrRegion
    ensures CoreSummary(raw, io, exit)
  {
    // Only the frame of PreparedSummary matters here; its body slows the solver down.
    hide PreparedSummary;
    var normalExit, out, diagnostics := Prepare(raw, io);
    assert PreparedSummary(raw, io, normalExit, old(io.stdout()) + out, old(io.stderr()) + diagnostics);
    if Spec.Emits(raw) {
      exit := Flush(io, out, diagnostics, normalExit);
    } else {
      exit := normalExit;
    }
    assert PreparedSummary(raw, io, normalExit, old(io.stdout()) + out, old(io.stderr()) + diagnostics);
    assert Spec.Emission(raw, io, out, diagnostics, normalExit, exit);
  }
}
