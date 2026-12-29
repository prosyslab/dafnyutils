include "../Proof/WcProof.dfy"
include "../Spec/WcSpec.dfy"

module WcCore {
  import BenchIO
  import C = IOContract
  import Decimal
  import Errnos
  import opened BenchWorld
  import opened Emission
  import opened InputFiles
  import opened Sequences
  import opened WcProof
  import opened WcSchema
  import opened WcSpec

  method CountData(data: Bytes, posix: bool) returns (counts: Counts)
    ensures Counted(data, posix, counts)
  {
    var lines, words, column, widest := 0, 0, 0, 0;
    ghost var columns: seq<nat> := [0];
    for i := 0 to |data|
      invariant lines == |NewlinesBefore(data, i)|
      invariant words == |WordStartsBefore(data, posix, i)|
      invariant |columns| == i + 1 && columns[0] == 0 && columns[i] == column
      invariant forall p: nat | p < i :: columns[p + 1] == NextColumn(data[p], columns[p])
      invariant Largest(columns, widest)
    {
      CountNext(data, posix, i);
      if data[i] == '\n' {
        lines := lines + 1;
      }
      if WordStart(data, posix, i) {
        words := words + 1;
      }
      column := NextColumn(data[i], column);
      columns := columns + [column];
      if widest < column {
        widest := column;
      }
    }
    counts := Counts(lines, words, |data|, |data|, widest);
    assert NewlinesBefore(data, |data|) == set p: nat | p < |data| && data[p] == '\n';
    assert WordStartsBefore(data, posix, |data|) == set p: nat | p < |data| && WordStart(data, posix, p);
  }

  method TotalOf(counts: seq<Counts>) returns (total: Counts)
    requires counts != []
    ensures Totals(counts, total)
  {
    var lines, words, chars, bytes, widest := 0, 0, 0, 0, 0;
    ghost var lineValues, wordValues, charValues, byteValues, widths := [], [], [], [], [];
    ghost var at := 0;
    for i := 0 to |counts|
      invariant |lineValues| == i && forall k: nat | k < i :: lineValues[k] == counts[k].lines
      invariant |wordValues| == i && forall k: nat | k < i :: wordValues[k] == counts[k].words
      invariant |charValues| == i && forall k: nat | k < i :: charValues[k] == counts[k].chars
      invariant |byteValues| == i && forall k: nat | k < i :: byteValues[k] == counts[k].bytes
      invariant |widths| == i && forall k: nat | k < i :: widths[k] == counts[k].width
      invariant lines == Sum(lineValues) && words == Sum(wordValues)
      invariant chars == Sum(charValues) && bytes == Sum(byteValues)
      invariant if i == 0 then widest == 0 else at < i && widths[at] == widest
      invariant forall k: nat | k < i :: widths[k] <= widest
    {
      SumNext(lineValues, counts[i].lines);
      SumNext(wordValues, counts[i].words);
      SumNext(charValues, counts[i].chars);
      SumNext(byteValues, counts[i].bytes);
      lines, words := lines + counts[i].lines, words + counts[i].words;
      chars, bytes := chars + counts[i].chars, bytes + counts[i].bytes;
      lineValues, wordValues := lineValues + [counts[i].lines], wordValues + [counts[i].words];
      charValues, byteValues := charValues + [counts[i].chars], byteValues + [counts[i].bytes];
      widths := widths + [counts[i].width];
      if i == 0 || widest < counts[i].width {
        widest := counts[i].width;
        at := i;
      }
    }
    total := Counts(lines, words, chars, bytes, widest);
    assert lineValues == seq(|counts|, i requires 0 <= i < |counts| => counts[i].lines);
    assert wordValues == seq(|counts|, i requires 0 <= i < |counts| => counts[i].words);
    assert charValues == seq(|counts|, i requires 0 <= i < |counts| => counts[i].chars);
    assert byteValues == seq(|counts|, i requires 0 <= i < |counts| => counts[i].bytes);
    assert widths == seq(|counts|, i requires 0 <= i < |counts| => counts[i].width);
    assert widths[at] in widths;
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

  method InputStatus(input: Input, stdinFile: IOResult<StandardFile>, delivered: nat, io: BenchIO.IO)
    returns (status: Status)
    modifies io.statusObservationsRegion
    ensures StatusOf(input, io.fs(), io.statusObservations(), io.trustedNativeFailures(), stdinFile, delivered, status)
  {
    match input {
      case Stdin =>
        match stdinFile {
          case Err(_) => status := NoFile;
          case Ok(file) =>
            status := if !file.kind.RegularKind? then OtherFile
            else SizedFile((if file.position.AtOffset? then file.position.offset else 0) + delivered);
        }
      case File(path) =>
        ghost var ordinal := io.statusCursor();
        var found := io.GetFileStatus(path, true);
        ghost var value := C.ResultValue(found, DEFAULT_FILE_STATUS);
        ghost var err := C.ResultErrno(found);
        assert C.ObservedNativeFileStatusContractFields(
            io.statusObservations(), io.trustedNativeFailures(), ordinal, io.fs(), path, true, found.Ok?, value, err);
        status := if found.Err? then NoFile
        else if found.v.kind.RegularKind? then SizedFile(found.v.storage.size)
        else OtherFile;
    }
  }

  method StatusesOf(inputs: seq<Input>, stdinFile: IOResult<StandardFile>, delivered: nat, io: BenchIO.IO)
    returns (statuses: seq<Status>)
    modifies io.statusObservationsRegion
    ensures |statuses| == |inputs|
    ensures forall k: nat | k < |inputs| ::
              StatusOf(inputs[k], io.fs(), io.statusObservations(), io.trustedNativeFailures(), stdinFile, delivered,
                       statuses[k])
  {
    hide *;
    statuses := [];
    for i := 0 to |inputs|
      invariant |statuses| == i
      invariant forall k: nat | k < i ::
          StatusOf(inputs[k], io.fs(), io.statusObservations(), io.trustedNativeFailures(), stdinFile, delivered,
                   statuses[k])
    {
      var status := InputStatus(inputs[i], stdinFile, delivered, io);
      statuses := statuses + [status];
    }
  }

  // The size of all regular inputs together.
  method RegularBytes(statuses: seq<Status>) returns (total: nat)
    ensures total == Sum(seq(|statuses|, i requires 0 <= i < |statuses| => Size(statuses[i])))
  {
    total := 0;
    ghost var sizes: seq<nat> := [];
    for i := 0 to |statuses|
      invariant |sizes| == i && forall k: nat | k < i :: sizes[k] == Size(statuses[k])
      invariant total == Sum(sizes)
    {
      SumNext(sizes, Size(statuses[i]));
      sizes := sizes + [Size(statuses[i])];
      total := total + Size(statuses[i]);
    }
    assert sizes == seq(|statuses|, i requires 0 <= i < |statuses| => Size(statuses[i]));
  }

  method WidthOf(cmd: WcCmdRaw, stdinFile: IOResult<StandardFile>, delivered: nat, io: BenchIO.IO)
    returns (width: nat)
    modifies io.statusObservationsRegion
    ensures NumberWidth(
              cmd, io.fs(), io.statusObservations(), io.trustedNativeFailures(), stdinFile, delivered, width)
  {
    hide *;
    reveal NumberWidth;
    var inputs := InputsOf(cmd.operands);
    if |inputs| == 1 && |Shown(cmd, Counts(0, 0, 0, 0, 0))| == 1 {
      return 1;
    }
    var statuses := StatusesOf(inputs, stdinFile, delivered, io);
    var total := RegularBytes(statuses);
    var digits := |Decimal.NatText(total)|;
    width := if OtherFile in statuses && digits < 7 then 7 else digits;
  }

  method WritesOf(
    cmd: WcCmdRaw, input: Input, result: IOResult<Bytes>, counts: Counts, width: nat, io: BenchIO.IO
  ) returns (writes: seq<Part>)
    ensures writes == InputWrites(cmd, input, result, counts, width)
  {
    var line: Bytes := [];
    if input != File("") && C.ReadResultStage(result) != OpenFailed {
      line := Line(Shown(cmd, counts), width, OutputName(cmd.operands, input));
    }
    var diagnostic: Bytes := [];
    if input == File("") {
      diagnostic := EmptyNameText;
    } else if result.Err? {
      var reason := io.GetCLocaleErrnoText(C.IOErrorErrno(result.e));
      diagnostic := InputErrorText(ErrorName(cmd.operands, input), reason);
    }
    writes := [Out(line), Diag(diagnostic)];
  }

  method Render(
    cmd: WcCmdRaw, posix: bool, results: seq<IOResult<Bytes>>, width: nat, closing: seq<Part>, io: BenchIO.IO
  ) returns (report: Report)
    requires |results| == |InputsOf(cmd.operands)|
    ensures RunReport(cmd, posix, results, width, closing, report)
  {
    hide *;
    var inputs := InputsOf(cmd.operands);
    assert inputs != [] by {
      reveal InputsOf;
    }
    var counts: seq<Counts> := [];
    var writes: seq<seq<Part>> := [];
    var failed := false;
    for i := 0 to |inputs|
      invariant |counts| == i && |writes| == i
      invariant forall j: nat | j < i ::
          Counted(Data(inputs[j], results[j]), posix, counts[j]) &&
          writes[j] == InputWrites(cmd, inputs[j], results[j], counts[j], width)
      invariant failed <==> exists j: nat | j < i :: Failed(inputs[j], results[j])
    {
      var count := CountData(Data(inputs[i], results[i]), posix);
      var write := WritesOf(cmd, inputs[i], results[i], count, width, io);
      counts, writes := counts + [count], writes + [write];
      failed := failed || Failed(inputs[i], results[i]);
    }
    var total := TotalOf(counts);
    var totalWrites: seq<Part> := [];
    if |cmd.operands| > 1 {
      totalWrites := [Out(Line(Shown(cmd, total), width, "total"))];
    }
    report := Report(Concat(writes) + totalWrites + closing, if failed || closing != [] then 1 else 0);
    assert RunReport(cmd, posix, results, width, closing, report) by {
      reveal RunReport;
    }
  }

  method Prepare(raw: WcCmdRaw, io: BenchIO.IO) returns (report: Report)
    modifies io.stdinRegion, io.statusObservationsRegion
    ensures PreparedSpec(raw, io, report)
  {
    hide HelpText, VersionText, NumberWidth, RunReport;
    if raw.mode.ModeHelp? {
      return Printed(HelpText(), 0);
    }
    if raw.mode.ModeVersion? {
      return Printed(VersionText(), 0);
    }
    var cmd := CountsSelected(raw);
    var variable := io.GetEnv("POSIXLY_CORRECT");
    var posix := variable.Ok?;
    assert posix <==> "POSIXLY_CORRECT" in io.env();
    var stdinFile := io.GetStandardFile(StandardInput);
    var inputs := InputsOf(raw.operands);
    var results := ReadInputs(inputs, io);
    var delivered := |Concat(seq(|results|, i requires 0 <= i < |results| =>
                               if i < |inputs| && inputs[i].Stdin? then C.ReadResultData(results[i]) else []))|;
    var width := WidthOf(cmd, stdinFile, delivered, io);
    var closing: seq<Part> := [];
    if Stdin in inputs && stdinFile.Err? && C.IOErrorErrno(stdinFile.e) == Errnos.EBADF {
      var reason := io.GetCLocaleErrnoText(Errnos.EBADF);
      closing := [Diag(CloseInputText(reason))];
    }
    assert closing == ClosingWrites(inputs, stdinFile);
    report := Render(cmd, posix, results, width, closing, io);
  }

  method Print(report: Report, failure: OutputFailure, io: BenchIO.IO) returns (exit: int)
    modifies io.stdoutRegion, io.stderrRegion
    ensures Emitted(io, report, failure, exit)
  {
    var output := Output(report.parts);
    var committed: nat, outErr := 0, 0;
    var reason := "";
    if output != [] {
      var result := io.WriteStdout(output);
      committed, outErr := C.WriteResultCommitted(result), C.ResultErrno(result);
      reason := io.GetCLocaleErrnoText(outErr);
    }
    var errors := ErrorOutput(report.parts, failure, committed, outErr, reason);
    var errCommitted: nat, errErr := 0, 0;
    if errors != [] {
      var result := io.WriteStderr(errors);
      errCommitted, errErr := C.WriteResultCommitted(result), C.ResultErrno(result);
    }
    exit := if outErr != 0 || errErr != 0 then failure.exit else report.exit;
    assert StdoutWritten(old(io.stdout()), io.trustedStreams(), io.stdout(), output, committed, outErr);
    assert StderrWritten(old(io.stderr()), io.trustedStreams(), io.stderr(),
                         ErrorOutput(report.parts, failure, committed, outErr, C.CLocaleErrnoTextResult(outErr)),
                         errCommitted, errErr);
  }

  method RunCore(raw: WcCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.stdinRegion, io.statusObservationsRegion, io.stdoutRegion, io.stderrRegion
    ensures PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError(raw), exit)
  {
    var prepared := Prepare(raw, io);
    exit := Print(prepared, OnWriteError(raw), io);
    report := prepared;
  }
}
