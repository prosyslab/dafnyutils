include "../../bench/core/IO.dfy"

module StreamContractAdmissibilityRegression {
  import opened BenchWorld
  import C = IOContract
  import E = Errnos
  import IO = BenchIO

  ghost function WithObservation(request: TrustedStreamRequest, observed: TrustedStreamResult): C.ValidStreamObservations
    requires C.ValidStreamObservation(request, observed)
  {
    (current: TrustedStreamRequest) =>
      if current == request then observed else C.StreamFailureWitness(current)
  }

  // The public stream observer exposes a validated provider without caller hypotheses.
  lemma StreamObserverExposesValidity(io: IO.IO)
    ensures C.StreamObservationsValid(io.trustedStreams())
  {
  }

  // The public time observer exposes a validated map without caller hypotheses.
  lemma TimeObserverExposesValidity(io: IO.IO)
    ensures C.TimeParseObservationsValid(io.trustedTimeParses())
  {
  }

  // A write-shaped observation cannot satisfy a file-read outcome.
  lemma WrongFileReadConstructor(fs: FileSystem, input: InputState, path: Path, data: Bytes, err: int,
                                 stage: FileReadStage)
    ensures !C.ReadFileSpec(fs, input, (_: TrustedStreamRequest) => StreamWriteResult(0, [], 0),
                            path, data, err, stage)
  {
  }

  // A stdin-shaped observation cannot satisfy a read-only open outcome.
  lemma WrongOpenReadConstructor(fs: FileSystem, input: InputState, path: Path, data: Bytes, err: int,
                                 stage: FileReadStage)
    ensures !C.OpenReadFileSpec(fs, input,
                                (_: TrustedStreamRequest) => StreamReadStdinResult([], InputState([], 0), 0),
                                path, data, err, stage)
  {
  }

  // A file-shaped observation cannot satisfy a callable bounded stdin read.
  lemma WrongStdinConstructor(before: InputState, after: InputState, limit: nat, data: Bytes, err: int)
    requires 0 < limit <= 9223372036854775806
    ensures !C.ReadStdinChunkSpec(before, (_: TrustedStreamRequest) => StreamReadFileResult([], 0, ReadSucceeded),
                                  after, limit, data, err)
    ensures !C.ValidStreamObservation(StreamReadStdinChunk(before, limit), StreamReadFileResult([], 0, ReadSucceeded))
    ensures !C.StreamObservationsValid((_: TrustedStreamRequest) => StreamReadFileResult([], 0, ReadSucceeded))
  {
    reveal C.ValidStreamObservation;
  }

  // A zero-size raw request has no full-contract native outcome.
  lemma ZeroChunkLimitHasNoNativeOutcome(before: InputState, after: InputState, data: Bytes, err: int)
    ensures !C.ReadStdinChunkSpec(before, (_: TrustedStreamRequest) => StreamReadStdinResult(data, after, err),
                                  after, 0, data, err)
  {
  }

  // Uncallable raw requests do not impose new constraints on model providers.
  lemma UncallableChunkRequestRemainsUnconstrained()
    ensures C.ValidStreamObservation(StreamReadStdinChunk(InputState("abc", 0), 0), StreamWriteResult(0, [], 0))
  {
    reveal C.ValidStreamObservation;
  }

  // A stdin-shaped observation cannot satisfy any stdout-write outcome.
  lemma WrongStdoutConstructor(before: Bytes, after: Bytes, requested: Bytes, committed: nat, err: int)
    ensures !C.WriteStdoutSpec(before,
                               (_: TrustedStreamRequest) => StreamReadStdinResult([], InputState([], 0), 0),
                               after, requested, committed, err)
  {
  }

  // A file-shaped observation cannot satisfy any stderr-write outcome.
  lemma WrongStderrConstructor(before: Bytes, after: Bytes, requested: Bytes, committed: nat, err: int)
    ensures !C.WriteStderrSpec(before, (_: TrustedStreamRequest) => StreamReadFileResult([], 0, ReadSucceeded),
                               after, requested, committed, err)
  {
  }

  // A successful timestamp with negative nanoseconds has no full-contract outcome.
  lemma NegativeTimestampNanoseconds(ok: bool, sec: int, nsec: int)
    ensures !C.ParseTimestampSpec(map[TimestampParseRequest("202610230900", 0, 0) :=
                                        ParsedTimeResult(true, 0, -1)],
                                  "202610230900", 0, 0, ok, sec, nsec)
    ensures !C.TimeParseObservationsValid(map[TimestampParseRequest("202610230900", 0, 0) :=
                                                ParsedTimeResult(true, 0, -1)])
  {
  }

  // A successful date with one billion nanoseconds has no full-contract outcome.
  lemma OutOfRangeDateNanoseconds(ok: bool, sec: int, nsec: int)
    ensures !C.ParseDateSpec(map[DateParseRequest("now", 0, 0) :=
                                   ParsedTimeResult(true, 0, 1000000000)],
                             "now", 0, 0, ok, sec, nsec)
    ensures !C.TimeParseObservationsValid(map[DateParseRequest("now", 0, 0) :=
                                                ParsedTimeResult(true, 0, 1000000000)])
  {
  }

  // A successful file read of a regular file returns the complete contents.
  lemma SuccessfulFileRead(fs: FileSystem, input: InputState, path: Path)
    requires C.ModeledReadFileResultFields(fs, path) == C.Result.Ok("abc")
  {
    reveal C.ValidStreamObservation;
    ghost var request := StreamReadFile(fs, input, path);
    ghost var observations := WithObservation(request, StreamReadFileResult("abc", 0, ReadSucceeded));
    C.StreamObservationAdmitsRequest(observations, request);
    assert C.ReadFileSpec(fs, input, observations, path, "abc", 0, ReadSucceeded);
  }

  // A native read failure retains a proper prefix and the ReadFailed stage.
  lemma PartialFileReadFailure(fs: FileSystem, input: InputState, path: Path)
    requires C.ModeledReadFileResultFields(fs, path) == C.Result.Ok("abc")
  {
    reveal C.ValidStreamObservation;
    ghost var request := StreamReadFile(fs, input, path);
    ghost var observations := WithObservation(request, StreamReadFileResult("a", E.EIO, ReadFailed));
    C.StreamObservationAdmitsRequest(observations, request);
    assert C.ReadFileSpec(fs, input, observations, path, "a", E.EIO, ReadFailed);
  }

  // A close failure remains a failure even after all file data was read.
  lemma CompleteFileReadCloseFailure(fs: FileSystem, input: InputState, path: Path)
    requires C.ModeledReadFileResultFields(fs, path) == C.Result.Ok("abc")
  {
    reveal C.ValidStreamObservation;
    ghost var request := StreamReadFile(fs, input, path);
    ghost var observations := WithObservation(request, StreamReadFileResult("abc", E.EIO, CloseFailed));
    C.StreamObservationAdmitsRequest(observations, request);
    assert C.ReadFileSpec(fs, input, observations, path, "abc", E.EIO, CloseFailed);
  }

  // A successful read-only probe admits no file-content consumption.
  lemma SuccessfulOpenReadProbe(fs: FileSystem, input: InputState, path: Path)
    requires C.ResolvePathForMetadataFields(fs, path, true).Ok?
    requires !FsNodeAt(fs, C.ResolvePathForMetadataFields(fs, path, true).v).Inaccessible?
  {
    reveal C.ValidStreamObservation;
    ghost var request := StreamOpenReadFile(fs, input, path);
    ghost var observations := WithObservation(request, StreamReadFileResult([], 0, ReadSucceeded));
    C.StreamObservationAdmitsRequest(observations, request);
    assert C.OpenReadFileSpec(fs, input, observations, path, [], 0, ReadSucceeded);
  }

  // A read-only probe reports a close failure without inventing file data.
  lemma OpenReadProbeCloseFailure(fs: FileSystem, input: InputState, path: Path)
    requires C.ResolvePathForMetadataFields(fs, path, true).Ok?
  {
    reveal C.ValidStreamObservation;
    ghost var request := StreamOpenReadFile(fs, input, path);
    ghost var observations := WithObservation(request, StreamReadFileResult([], E.EIO, CloseFailed));
    C.StreamObservationAdmitsRequest(observations, request);
    assert C.OpenReadFileSpec(fs, input, observations, path, [], E.EIO, CloseFailed);
  }

  // A successful bounded read may return a nonempty short prefix and retain input.
  lemma ShortSuccessfulStdinChunk()
  {
    reveal C.ValidStreamObservation;
    ghost var request := StreamReadStdinChunk(InputState("abc", 0), 2);
    ghost var observations := WithObservation(request, StreamReadStdinResult("a", InputState("bc", 1), 0));
    C.StreamObservationAdmitsRequest(observations, request);
    assert C.ReadStdinChunkSpec(InputState("abc", 0), observations, InputState("bc", 1), 2, "a", 0);
  }

  // A failed bounded native read consumes no input bytes.
  lemma StdinChunkFailureConsumesNoBytes()
  {
    reveal C.ValidStreamObservation;
    ghost var request := StreamReadStdinChunk(InputState("abc", 0), 2);
    ghost var observations := WithObservation(request, StreamReadStdinResult([], InputState("abc", 1), E.EIO));
    C.StreamObservationAdmitsRequest(observations, request);
    assert C.ReadStdinChunkSpec(InputState("abc", 0), observations, InputState("abc", 1), 2, [], E.EIO);
  }

  // A terminal reports end of input and accepts a later read with new bytes.
  lemma InputContinuesAfterEndOfInput()
  {
    reveal C.ValidStreamObservation;
    ghost var request := StreamReadStdinChunk(InputState([], 0), 2);
    ghost var observations := WithObservation(request, StreamReadStdinResult([], InputState("x", 1), 0));
    C.StreamObservationAdmitsRequest(observations, request);
    assert C.ReadStdinChunkSpec(InputState([], 0), observations, InputState("x", 1), 2, [], 0);
  }

  // A successful stdout write commits every requested byte.
  lemma SuccessfulStdoutWrite()
  {
    reveal C.ValidStreamObservation;
    ghost var observations := WithObservation(StreamWriteStdout("x", "abc"), StreamWriteResult(3, "xabc", 0));
    C.StreamObservationAdmitsRequest(observations, StreamWriteStdout("x", "abc"));
    assert C.WriteStdoutSpec("x", observations, "xabc", "abc", 3, 0);
  }

  // A successful stderr write commits every requested byte.
  lemma SuccessfulStderrWrite()
  {
    reveal C.ValidStreamObservation;
    ghost var observations := WithObservation(StreamWriteStderr("x", "abc"), StreamWriteResult(3, "xabc", 0));
    C.StreamObservationAdmitsRequest(observations, StreamWriteStderr("x", "abc"));
    assert C.WriteStderrSpec("x", observations, "xabc", "abc", 3, 0);
  }

  // A failed stdout write preserves exactly the two committed bytes.
  lemma PartialStdoutWriteFailure()
  {
    reveal C.ValidStreamObservation;
    ghost var observations := WithObservation(StreamWriteStdout("x", "abc"), StreamWriteResult(2, "xab", E.EIO));
    C.StreamObservationAdmitsRequest(observations, StreamWriteStdout("x", "abc"));
    assert C.WriteStdoutSpec("x", observations, "xab", "abc", 2, E.EIO);
  }

  // Even an empty stderr write may fail with zero bytes committed.
  lemma EmptyStderrWriteFailure()
  {
    reveal C.ValidStreamObservation;
    ghost var observations := WithObservation(StreamWriteStderr("x", []), StreamWriteResult(0, "x", E.EIO));
    C.StreamObservationAdmitsRequest(observations, StreamWriteStderr("x", []));
    assert C.WriteStderrSpec("x", observations, "x", [], 0, E.EIO);
  }

  // Every date or timestamp request has an outcome that satisfies its Spec.
  lemma TimeParseObservationAdmitsRequest(parses: C.ValidTimeParseObservations, request: TimeParseRequest)
    ensures match request
            case TimestampParseRequest(text, sec, nsec) =>
              var result := C.TrustedTimeParseResultFields(parses, request);
              C.ParseTimestampSpec(parses, text, sec, nsec, result.ok, result.sec, result.nsec)
            case DateParseRequest(text, sec, nsec) =>
              var result := C.TrustedTimeParseResultFields(parses, request);
              C.ParseDateSpec(parses, text, sec, nsec, result.ok, result.sec, result.nsec)
  {
  }

  // A normalized successful time parse is admitted by a finite validated map.
  lemma SuccessfulTimestampParse()
  {
    ghost var parses: C.ValidTimeParseObservations :=
      map[TimestampParseRequest("202610230900", 0, 0) := ParsedTimeResult(true, 1792746000, 999999999)];
    TimeParseObservationAdmitsRequest(parses, TimestampParseRequest("202610230900", 0, 0));
    assert C.ParseTimestampSpec(parses, "202610230900", 0, 0, true, 1792746000, 999999999);
  }

  // Failed date parses preserve arbitrary observed fields, including negative nanoseconds.
  lemma FailedDateParsePreservesFields()
  {
    ghost var parses: C.ValidTimeParseObservations :=
      map[DateParseRequest("invalid date", 0, 0) := ParsedTimeResult(false, 17, -1)];
    TimeParseObservationAdmitsRequest(parses, DateParseRequest("invalid date", 0, 0));
    assert C.ParseDateSpec(parses, "invalid date", 0, 0, false, 17, -1);
  }

  // An empty provider map admits the original default failure for missing requests.
  lemma MissingDateParseRequest()
  {
    ghost var parses: C.ValidTimeParseObservations := map[];
    TimeParseObservationAdmitsRequest(parses, DateParseRequest("missing", 0, 0));
    assert C.ParseDateSpec(parses, "missing", 0, 0, false, 0, 0);
  }
}
