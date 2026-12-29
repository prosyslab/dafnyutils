include "IO.dfy"
include "Utf8.dfy"

// What a program prints and what a failed write to standard output changes.
module Emission {
  import opened BenchWorld
  import BenchIO
  import C = IOContract
  import Errnos
  import Utf8 = Utf8Semantics

  // One write: text for standard output or text for standard error. An empty text writes nothing.
  datatype Part = Out(text: Bytes) | Diag(text: Bytes)

  // Everything that a run prints, one part for each write in print order, and its exit status if every write
  // succeeds. One operand can need several parts, as for chmod -v.
  datatype Report = Report(parts: seq<Part>, exit: int)

  // When GNU notices that standard output cannot be written.
  // AtExit: diagnostics and the end of the run flush the output. All diagnostics are printed. The last line has a
  //   reason only if that last flush had something to write.
  // AtNextOutput: as AtExit, but if a diagnostic could not flush the output, the run ends at the next output.
  // AtOnce: the run ends at the first part whose output cannot be written.
  // ByLine: as AtExit, but every line was already tried, so the last flush never has something to write.
  datatype Checking = AtExit | AtNextOutput | AtOnce | ByLine

  // The line for a failed write, without the reason, and the exit status of the run that prints it.
  datatype OutputFailure = OutputFailure(line: Bytes, exit: int, checking: Checking)

  // A report with output only.
  function Printed(output: Bytes, exit: int): Report
  {
    Report([Out(output)], exit)
  }

  // A report with diagnostics only.
  function Rejected(diagnostics: Bytes, exit: int): Report
  {
    Report([Diag(diagnostics)], exit)
  }

  function OutputOf(part: Part): Bytes
  {
    if part.Out? then part.text else []
  }

  function DiagnosticsOf(part: Part): Bytes
  {
    if part.Diag? then part.text else []
  }

  function Output(parts: seq<Part>): (output: Bytes)
  {
    if parts == [] then [] else Output(parts[..|parts| - 1]) + OutputOf(parts[|parts| - 1])
  } by method {
    output := [];
    for i := 0 to |parts|
      invariant output == Output(parts[..i])
    {
      assert parts[..i + 1][..i] == parts[..i];
      output := output + OutputOf(parts[i]);
    }
    assert parts[..|parts|] == parts;
  }

  function Diagnostics(parts: seq<Part>): (diagnostics: Bytes)
  {
    if parts == [] then [] else Diagnostics(parts[..|parts| - 1]) + DiagnosticsOf(parts[|parts| - 1])
  } by method {
    diagnostics := [];
    for i := 0 to |parts|
      invariant diagnostics == Diagnostics(parts[..i])
    {
      assert parts[..i + 1][..i] == parts[..i];
      diagnostics := diagnostics + DiagnosticsOf(parts[i]);
    }
    assert parts[..|parts|] == parts;
  }

  // The methods of the next four definitions pass over the parts once. A report has a part for each write, so
  // their number is not bounded by the stack, and their definitions would cost quadratic time.

  // Some output comes after the last diagnostic.
  predicate EndsWithOutput(parts: seq<Part>)
  {
    exists i | 0 <= i < |parts| ::
      OutputOf(parts[i]) != [] && forall j | i <= j < |parts| :: DiagnosticsOf(parts[j]) == []
  } by method {
    for i := |parts| downto 0
      invariant forall j | i <= j < |parts| :: OutputOf(parts[j]) == [] && DiagnosticsOf(parts[j]) == []
    {
      if DiagnosticsOf(parts[i]) != [] {
        return false;
      }
      if OutputOf(parts[i]) != [] {
        return true;
      }
    }
    return false;
  }

  // The leading parts whose whole output is within the first `committed` bytes.
  function WrittenParts(parts: seq<Part>, committed: nat): seq<Part>
  {
    if |Output(parts)| <= committed then parts else WrittenParts(parts[..|parts| - 1], committed)
  } by method {
    var count := |parts|;
    var length := |Output(parts)|;
    assert parts[..count] == parts;
    while length > committed
      invariant 0 <= count <= |parts|
      invariant length == |Output(parts[..count])|
      invariant WrittenParts(parts, committed) == WrittenParts(parts[..count], committed)
      decreases count
    {
      count := count - 1;
      assert parts[..count + 1][..count] == parts[..count];
      length := length - |OutputOf(parts[count])|;
    }
    return parts[..count];
  }

  // A diagnostic came after output that is not within the first `committed` bytes.
  predicate FlushFailed(parts: seq<Part>, committed: nat)
  {
    exists i | 0 <= i < |parts| :: DiagnosticsOf(parts[i]) != [] && committed < |Output(parts[..i])|
  } by method {
    var length := 0;
    for i := 0 to |parts|
      invariant length == |Output(parts[..i])|
      invariant forall j | 0 <= j < i :: DiagnosticsOf(parts[j]) == [] || |Output(parts[..j])| <= committed
    {
      if DiagnosticsOf(parts[i]) != [] && committed < length {
        return true;
      }
      assert parts[..i + 1][..i] == parts[..i];
      length := length + |OutputOf(parts[i])|;
    }
    return false;
  }

  // The parts before the first output that follows a failed flush.
  function PartsBeforeStop(parts: seq<Part>, committed: nat): seq<Part>
  {
    if parts == [] then []
    else
      var earlier := parts[..|parts| - 1];
      var before := PartsBeforeStop(earlier, committed);
      if before != earlier || (OutputOf(parts[|parts| - 1]) != [] && FlushFailed(earlier, committed)) then before
      else parts
  } by method {
    var length := 0;
    var failed := false;
    for i := 0 to |parts|
      invariant PartsBeforeStop(parts[..i], committed) == parts[..i]
      invariant length == |Output(parts[..i])|
      invariant failed == FlushFailed(parts[..i], committed)
    {
      if OutputOf(parts[i]) != [] && failed {
        StoppedRunStays(parts, committed, i);
        return parts[..i];
      }
      FlushFailedStep(parts, committed, i);
      assert parts[..i + 1][..i] == parts[..i];
      failed := failed || (DiagnosticsOf(parts[i]) != [] && committed < length);
      length := length + |OutputOf(parts[i])|;
    }
    assert parts[..|parts|] == parts;
    return parts;
  }

  lemma FlushFailedStep(parts: seq<Part>, committed: nat, i: nat)
    requires i < |parts|
    ensures FlushFailed(parts[..i + 1], committed) <==>
            FlushFailed(parts[..i], committed) ||
            (DiagnosticsOf(parts[i]) != [] && committed < |Output(parts[..i])|)
  {
    assert forall j | 0 <= j <= i :: parts[..i + 1][..j] == parts[..j];
    assert forall j | 0 <= j < i :: parts[..i][..j] == parts[..j];
  }

  // Once the output at part `i` finds a failed flush, the parts after it do not change where the run ends.
  lemma StoppedRunStays(parts: seq<Part>, committed: nat, i: nat)
    requires i < |parts|
    requires PartsBeforeStop(parts[..i], committed) == parts[..i]
    requires OutputOf(parts[i]) != [] && FlushFailed(parts[..i], committed)
    ensures PartsBeforeStop(parts, committed) == parts[..i]
    decreases |parts|
  {
    if |parts| > i + 1 {
      var earlier := parts[..|parts| - 1];
      assert earlier[..i] == parts[..i] && earlier[i] == parts[i];
      StoppedRunStays(earlier, committed, i);
    } else {
      assert parts[..|parts| - 1] == parts[..i];
    }
  }

  // Everything on standard error, given the result of writing the whole output: the length of the written prefix,
  // the error (0 for success) and the C library text for that error. GNU does not flush a closed output before a
  // diagnostic, so EBADF never stops a run of kind AtNextOutput.
  function ErrorOutput(parts: seq<Part>, failure: OutputFailure, committed: nat, err: int, reason: string): Bytes
  {
    if err == 0 then Diagnostics(parts)
    else
      var closed := err == Errnos.EBADF;
      var reported := match failure.checking
        case AtOnce => WrittenParts(parts, committed)
        case AtNextOutput => if closed then parts else PartsBeforeStop(parts, committed)
        case _ => parts;
      var hasReason := closed || failure.checking.AtOnce? || reported != parts ||
                       (!failure.checking.ByLine? && EndsWithOutput(parts));
      Diagnostics(reported) + failure.line + (if hasReason then ": " + Utf8.Encode(reason) else []) + "\n"
  }

  // The C library text for an error, as error(0, errno, ...) prints it.
  ghost function ErrorReason(error: IOError): string
  {
    C.CLocaleErrnoTextResult(C.IOErrorErrno(error))
  }

  // `streams` holds the results that the system gives for write requests. Nothing is written if `data` is empty.
  ghost predicate StdoutWritten(
    before: Bytes, streams: TrustedStreamRequest -> TrustedStreamResult, after: Bytes,
    data: Bytes, committed: nat, err: int
  )
  {
    if data == [] then after == before && committed == 0 && err == 0
    else C.WriteStdoutSpec(before, streams, after, data, committed, err)
  }

  ghost predicate StderrWritten(
    before: Bytes, streams: TrustedStreamRequest -> TrustedStreamResult, after: Bytes,
    data: Bytes, committed: nat, err: int
  )
  {
    if data == [] then after == before && committed == 0 && err == 0
    else C.WriteStderrSpec(before, streams, after, data, committed, err)
  }

  ghost predicate EmittedFields(
    beforeStdout: Bytes, beforeStderr: Bytes, streams: TrustedStreamRequest -> TrustedStreamResult,
    afterStdout: Bytes, afterStderr: Bytes, report: Report, failure: OutputFailure, exit: int
  )
  {
    exists committed: nat, outErr: int, errCommitted: nat, errErr: int ::
      StdoutWritten(beforeStdout, streams, afterStdout, Output(report.parts), committed, outErr) &&
      StderrWritten(beforeStderr, streams, afterStderr,
                    ErrorOutput(report.parts, failure, committed, outErr, C.CLocaleErrnoTextResult(outErr)),
                    errCommitted, errErr) &&
      exit == (if outErr != 0 || errErr != 0 then failure.exit else report.exit)
  }

  // The run printed `report` and ended with `exit`. Failed writes follow the rules above.
  twostate predicate Emitted(io: BenchIO.IO, report: Report, failure: OutputFailure, exit: int)
    reads io.stdoutRegion, io.stderrRegion
  {
    EmittedFields(old(io.stdout()), old(io.stderr()), old(io.trustedStreams()), io.stdout(), io.stderr(),
                  report, failure, exit)
  }
}
