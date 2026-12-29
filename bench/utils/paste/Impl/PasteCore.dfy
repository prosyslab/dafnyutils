include "../Proof/PasteProof.dfy"
include "../Spec/PasteSpec.dfy"

module PasteCore {
  import BenchIO
  import C = IOContract
  import Errnos
  import Result = Results
  import opened BenchWorld
  import opened PasteProof
  import opened PasteSchema
  import opened PasteSpec
  import opened Emission
  import opened InputFiles
  import opened Sequences

  method Tokenize(list: Bytes) returns (tokens: seq<Token>, unfinished: bool)
    ensures Tokens(list, tokens, unfinished)
  {
    hide *;
    reveal Tokens;
    tokens, unfinished := [], false;
    var i := 0;
    assert Concat(WrittenTokens(tokens)) == [] by {
      reveal WrittenTokens, Concat;
    }
    while i < |list| && !unfinished
      invariant i <= |list|
      invariant forall token | token in tokens :: token.Plain? ==> token.byte != '\\'
      invariant Concat(WrittenTokens(tokens)) == list[..i]
      invariant unfinished ==> i + 1 == |list| && list[i] == '\\'
      decreases |list| - i, !unfinished
    {
      if list[i] != '\\' {
        TokensSnoc(tokens, Plain(list[i]));
        assert Written(Plain(list[i])) == [list[i]] by {
          reveal Written;
        }
        assert list[..i + 1] == list[..i] + [list[i]];
        tokens := tokens + [Plain(list[i])];
        i := i + 1;
      } else if i + 1 < |list| {
        TokensSnoc(tokens, Escape(list[i + 1]));
        assert Written(Escape(list[i + 1])) == ['\\', list[i + 1]] by {
          reveal Written;
        }
        assert list[..i + 2] == list[..i] + ['\\', list[i + 1]];
        tokens := tokens + [Escape(list[i + 1])];
        i := i + 2;
      } else {
        unfinished := true;
      }
    }
    if unfinished {
      assert list == list[..i] + ['\\'];
    } else {
      assert list == list[..i];
    }
  }

  method SplitLines(data: Bytes, end: RawByte) returns (lines: seq<Bytes>)
    ensures LinesOf(data, end, lines)
  {
    hide *;
    reveal LinesOf, Concat;
    assert Terminated([], end) == [] by {
      reveal Terminated;
    }
    lines := [];
    var start := 0;
    for i := 0 to |data|
      invariant start <= i
      invariant start == 0 || data[start - 1] == end
      invariant end !in data[start..i]
      invariant forall line | line in lines :: end !in line
      invariant Concat(Terminated(lines, end)) == data[..start]
    {
      if data[i] == end {
        TerminatedSnoc(lines, data[start..i], end);
        assert data[..i + 1] == data[..start] + data[start..i] + [end];
        lines := lines + [data[start..i]];
        start := i + 1;
      } else {
        assert data[start..i + 1] == data[start..i] + [data[i]];
      }
    }
    if start < |data| {
      TerminatedSnoc(lines, data[start..], end);
      assert data[start..] == data[start..|data|];
      assert data + [end] == data[..start] + data[start..] + [end];
      assert data[|data| - 1] == data[start..][|data| - 1 - start];
      lines := lines + [data[start..]];
    } else {
      assert data[..start] == data;
    }
  }

  method ShareLines(lines: seq<Bytes>, first: nat, count: nat) returns (share: seq<Bytes>)
    requires count > 0
    ensures Share(lines, first, count, share)
  {
    share := [];
    var p := first;
    while p < |lines|
      invariant p == first + |share| * count
      invariant forall k: nat | k < |share| :: first + k * count < |lines| && share[k] == lines[first + k * count]
      decreases |lines| - p
    {
      assert (|share| + 1) * count == |share| * count + count;
      share := share + [lines[p]];
      p := p + count;
    }
  }

  method ReadInput(input: Input, io: BenchIO.IO) returns (result: IOResult<Bytes>)
    modifies io.stdinRegion
    ensures InputRead(input, io.fs(), io.trustedStreams(), old(io.stdin()), io.stdin(), result)
  {
    match input {
      case Stdin => result := io.ReadStdin();
      case File(path) => result := io.ReadFile(path);
    }
  }

  method ReadAll(inputs: seq<Input>, io: BenchIO.IO) returns (results: seq<IOResult<Bytes>>)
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
      var result := ReadInput(inputs[i], io);
      results := results + [result];
      states := states + [io.stdin()];
    }
  }

  // Whether `file` names the stream behind standard input. That matters only beside "-".
  method NamesStream(file: Input, dash: bool, stdinFile: IOResult<StandardFile>, io: BenchIO.IO)
    returns (onStdin: bool)
    requires file.File?
    modifies io.statusObservationsRegion
    ensures if dash then
              NamesStdinStream(
                io.statusObservations(), io.trustedNativeFailures(), io.fs(), stdinFile, file, onStdin)
            else !onStdin
  {
    onStdin := false;
    if dash && stdinFile.Ok? && stdinFile.v.position.Unseekable? {
      var status := io.GetFileStatus(file.path, true);
      onStdin := status.Ok? && status.v.hostKey == stdinFile.v.hostKey;
    }
  }

  // Takes the files in order up to the first one that cannot be opened.
  method OpenFiles(files: seq<Input>, dash: bool, stdinFile: IOResult<StandardFile>, io: BenchIO.IO)
    returns (onStdin: seq<bool>, results: seq<IOResult<Bytes>>)
    requires forall k | 0 <= k < |files| :: files[k].File?
    modifies io.stdinRegion, io.statusObservationsRegion
    ensures |onStdin| == |results| <= |files|
    ensures forall k: nat | k < |results| ::
              if dash then
                NamesStdinStream(
                  io.statusObservations(), io.trustedNativeFailures(), io.fs(), stdinFile, files[k], onStdin[k])
              else !onStdin[k]
    ensures FilesOpened(
              files[..|results|], onStdin, io.fs(), io.trustedStreams(), old(io.stdin()), io.stdin(), results)
    ensures forall k: nat | k + 1 < |results| :: !OpenError(results[k])
    ensures |results| < |files| ==> results != [] && OpenError(results[|results| - 1])
  {
    onStdin, results := [], [];
    ghost var states := [io.stdin()];
    var failed := false;
    var i := 0;
    while i < |files| && !failed
      invariant i <= |files| && |results| == |onStdin| == i && |states| == i + 1
      invariant states[0] == old(io.stdin()) && states[i] == io.stdin()
      invariant forall j: nat | j < i ::
                  if dash then
                    NamesStdinStream(
                      io.statusObservations(), io.trustedNativeFailures(), io.fs(), stdinFile, files[j], onStdin[j])
                  else !onStdin[j]
      invariant forall j: nat | j < i ::
                  FileOpened(files[j], onStdin[j], io.fs(), io.trustedStreams(), states[j], states[j + 1], results[j])
      invariant forall k: nat | k + 1 < i :: !OpenError(results[k])
      invariant failed ==> i > 0 && OpenError(results[i - 1])
      invariant !failed && i > 0 ==> !OpenError(results[i - 1])
    {
      var shared := NamesStream(files[i], dash, stdinFile, io);
      var result;
      if shared {
        result := io.ProbeReadFile(files[i].path);
      } else {
        result := ReadInput(files[i], io);
      }
      failed := OpenError(result);
      onStdin := onStdin + [shared];
      results := results + [result];
      states := states + [io.stdin()];
      i := i + 1;
    }
    assert forall j: nat | j < i :: files[..i][j] == files[j];
  }

  // The results in operand order.
  method Order(inputs: seq<Input>, onStdin: seq<bool>, files: seq<IOResult<Bytes>>, stdinReads: seq<IOResult<Bytes>>)
    returns (results: seq<IOResult<Bytes>>)
    requires |onStdin| == |files| == |FileInputs(inputs)|
    requires |stdinReads| == multiset(inputs)[Stdin] + multiset(onStdin)[true]
    ensures InOperandOrder(inputs, onStdin, files, stdinReads, results)
  {
    hide *;
    reveal InOperandOrder, StdinBefore;
    results := [];
    var f: nat, s: nat, t: nat := 0, 0, 0;
    assert inputs[..|inputs|] == inputs;
    assert FileInputs(inputs[..0]) == [] by {
      reveal FileInputs;
    }
    for i := 0 to |inputs|
      invariant |results| == i && f + s == i && s == StdinBefore(inputs, i) && f == |FileInputs(inputs[..i])|
      invariant f <= |files| && t == s + multiset(onStdin[..f])[true]
      invariant forall j: nat | j < i ::
          var dashes := StdinBefore(inputs, j);
          dashes <= j && j - dashes <= |files| &&
          var file := j - dashes;
          var turn := dashes + multiset(onStdin[..file])[true];
          if inputs[j].Stdin? || (file < |files| && onStdin[file]) then
            turn < |stdinReads| && results[j] == stdinReads[turn]
          else file < |files| && results[j] == files[file]
    {
      OperandStep(inputs, i);
      OperandMonotone(inputs, i + 1, |inputs|);
      OperandCounts(inputs, i);
      if f < |files| {
        OnStdinMonotone(onStdin, f);
      } else {
        assert onStdin[..f] == onStdin;
      }
      if inputs[i].Stdin? {
        results := results + [stdinReads[t]];
        s, t := s + 1, t + 1;
      } else {
        if onStdin[f] {
          results := results + [stdinReads[t]];
          t := t + 1;
        } else {
          results := results + [files[f]];
        }
        f := f + 1;
      }
    }
  }

  method Diagnose(input: Input, result: IOResult<Bytes>, io: BenchIO.IO) returns (diagnostic: Bytes)
    ensures diagnostic == Diagnostic(input, result)
  {
    diagnostic := [];
    if result.Err? {
      var reason := io.GetCLocaleErrnoText(C.IOErrorErrno(result.e));
      diagnostic := InputErrorText(input, reason);
    }
  }

  method DiagnoseAll(inputs: seq<Input>, results: seq<IOResult<Bytes>>, io: BenchIO.IO)
    returns (diagnostics: seq<Bytes>)
    requires |inputs| == |results|
    ensures |diagnostics| == |inputs|
    ensures forall i: nat | i < |inputs| :: diagnostics[i] == Diagnostic(inputs[i], results[i])
  {
    diagnostics := [];
    for i := 0 to |inputs|
      invariant |diagnostics| == i
      invariant forall j: nat | j < i :: diagnostics[j] == Diagnostic(inputs[j], results[j])
    {
      var diagnostic := Diagnose(inputs[i], results[i], io);
      diagnostics := diagnostics + [diagnostic];
    }
  }

  method JoinFields(fields: seq<Bytes>, delims: seq<Bytes>) returns (line: Bytes)
    requires delims != []
    ensures line == Joined(fields, delims)
  {
    var pieces := Spaced(fields, delims);
    line := Concat(pieces);
  }

  method ErrorsAfter(
    inputs: seq<Input>, results: seq<IOResult<Bytes>>, lines: seq<seq<Bytes>>, diagnostics: seq<Bytes>, row: nat
  ) returns (errors: Bytes)
    requires |inputs| == |results| == |lines| == |diagnostics|
    requires forall i: nat | i < |inputs| :: diagnostics[i] == Diagnostic(inputs[i], results[i])
    ensures errors == ErrorsAt(inputs, results, lines, row)
  {
    var pieces := seq<Bytes>(|inputs|, i requires 0 <= i < |inputs| => if |lines[i]| == row then diagnostics[i] else []);
    assert pieces == Ending(inputs, results, lines, row);
    errors := Concat<RawByte>(pieces);
  }

  method Longest(lines: seq<seq<Bytes>>) returns (rows: nat)
    requires lines != []
    ensures forall i | 0 <= i < |lines| :: |lines[i]| <= rows
    ensures exists i | 0 <= i < |lines| :: |lines[i]| == rows
  {
    rows := |lines[0]|;
    for i := 1 to |lines|
      invariant forall j | 0 <= j < i :: |lines[j]| <= rows
      invariant exists j | 0 <= j < i :: |lines[j]| == rows
    {
      if rows < |lines[i]| {
        rows := |lines[i]|;
      }
    }
  }

  method AnyError(results: seq<IOResult<Bytes>>) returns (failed: bool)
    ensures failed == exists i | 0 <= i < |results| :: results[i].Err?
  {
    failed := false;
    for i := 0 to |results|
      invariant failed == exists j | 0 <= j < i :: results[j].Err?
    {
      failed := failed || results[i].Err?;
    }
  }

  method Status(results: seq<IOResult<Bytes>>, closing: Bytes) returns (exit: int)
    ensures exit == ExitStatus(results, closing)
  {
    var failed := AnyError(results);
    exit := if closing != [] || failed then 1 else 0;
  }

  method RenderMerged(
    inputs: seq<Input>, results: seq<IOResult<Bytes>>, lines: seq<seq<Bytes>>, delims: seq<Bytes>, end: RawByte,
    closing: Bytes, io: BenchIO.IO
  ) returns (report: Report)
    requires |inputs| == |results| == |lines| && inputs != [] && delims != []
    ensures MergedReport(inputs, results, lines, delims, end, closing, report)
  {
    var diagnostics := DiagnoseAll(inputs, results, io);
    var rows := Longest(lines);
    var parts: seq<Part> := [];
    for row := 0 to rows
      invariant |parts| == 2 * row
      invariant forall r: nat | r < row ::
          parts[2 * r] == Diag(ErrorsAt(inputs, results, lines, r)) &&
          parts[2 * r + 1] == Out(Row(lines, delims, end, r))
    {
      var errors := ErrorsAfter(inputs, results, lines, diagnostics, row);
      var fields := seq(|lines|, i requires 0 <= i < |lines| => if row < |lines[i]| then lines[i][row] else []);
      var line := JoinFields(fields, delims);
      parts := parts + [Diag(errors), Out(line + [end])];
    }
    var errors := ErrorsAfter(inputs, results, lines, diagnostics, rows);
    ghost var body := parts;
    parts := parts + [Diag(errors + closing)];
    forall r: nat | r < rows
      ensures parts[2 * r] == Diag(ErrorsAt(inputs, results, lines, r))
      ensures parts[2 * r + 1] == Out(Row(lines, delims, end, r))
    {
      assert parts[2 * r] == body[2 * r] && parts[2 * r + 1] == body[2 * r + 1];
    }
    var exit := Status(results, closing);
    report := Report(parts, exit);
  }

  method RenderSerial(
    inputs: seq<Input>, results: seq<IOResult<Bytes>>, lines: seq<seq<Bytes>>, delims: seq<Bytes>, end: RawByte,
    closing: Bytes, io: BenchIO.IO
  ) returns (report: Report)
    requires |inputs| == |results| == |lines| && delims != []
    ensures SerialReport(inputs, results, lines, delims, end, closing, report)
  {
    var parts: seq<Part> := [];
    for i := 0 to |inputs|
      invariant |parts| == 2 * i
      invariant forall j: nat | j < i ::
          parts[2 * j] == Out(if OpenError(results[j]) then [] else Joined(lines[j], delims) + [end]) &&
          parts[2 * j + 1] == Diag(Diagnostic(inputs[j], results[j]))
    {
      var text: Bytes := [];
      if !OpenError(results[i]) {
        var line := JoinFields(lines[i], delims);
        text := line + [end];
      }
      var diagnostic := Diagnose(inputs[i], results[i], io);
      parts := parts + [Out(text), Diag(diagnostic)];
    }
    ghost var body := parts;
    parts := parts + [Diag(closing)];
    forall j: nat | j < |inputs|
      ensures parts[2 * j] == Out(if OpenError(results[j]) then [] else Joined(lines[j], delims) + [end])
      ensures parts[2 * j + 1] == Diag(Diagnostic(inputs[j], results[j]))
    {
      assert parts[2 * j] == body[2 * j] && parts[2 * j + 1] == body[2 * j + 1];
    }
    var exit := Status(results, closing);
    report := Report(parts, exit);
  }

  method Closing(inputs: seq<Input>, stdinFile: IOResult<StandardFile>, io: BenchIO.IO) returns (closing: Bytes)
    ensures closing == ClosingText(inputs, stdinFile)
  {
    closing := [];
    if Stdin in inputs && Closed(stdinFile) {
      var reason := io.GetCLocaleErrnoText(Errnos.EBADF);
      closing := InputErrorText(Stdin, reason);
    }
  }

  method MergeLines(
    inputs: seq<Input>, results: seq<IOResult<Bytes>>, shared: seq<Bytes>, count: nat, end: RawByte
  ) returns (lines: seq<seq<Bytes>>)
    requires |results| == |inputs| && count == multiset(inputs)[Stdin]
    ensures |lines| == |inputs|
    ensures forall i: nat | i < |inputs| ::
              if inputs[i].Stdin? then Share(shared, StdinBefore(inputs, i), count, lines[i])
              else LinesOf(C.ReadResultData(results[i]), end, lines[i])
  {
    lines := [];
    var before: nat := 0;
    assert inputs[..|inputs|] == inputs;
    for i := 0 to |inputs|
      invariant |lines| == i && before == StdinBefore(inputs, i)
      invariant forall j: nat | j < i ::
          if inputs[j].Stdin? then Share(shared, StdinBefore(inputs, j), count, lines[j])
          else LinesOf(C.ReadResultData(results[j]), end, lines[j])
    {
      hide *;
      reveal StdinBefore;
      OperandStep(inputs, i);
      OperandMonotone(inputs, i + 1, |inputs|);
      var own: seq<Bytes>;
      if inputs[i].Stdin? {
        own := ShareLines(shared, before, count);
        before := before + 1;
      } else {
        own := SplitLines(C.ReadResultData(results[i]), end);
      }
      lines := lines + [own];
    }
  }

  method MergeReads(
    raw: PasteCmdRaw, onStdin: seq<bool>, files: seq<IOResult<Bytes>>, stdinReads: seq<IOResult<Bytes>>,
    delims: seq<Bytes>, closing: Bytes, io: BenchIO.IO
  ) returns (report: Report)
    requires delims != []
    requires |onStdin| == |files| == |FileInputs(InputsOf(raw.operands))|
    requires |stdinReads| == multiset(InputsOf(raw.operands))[Stdin] + multiset(onStdin)[true]
    ensures Merged(raw, onStdin, files, stdinReads, delims, closing, report)
  {
    var inputs := InputsOf(raw.operands);
    var end: RawByte := if raw.zeroTerminated then '\0' else '\n';
    var results := Order(inputs, onStdin, files, stdinReads);
    var data := Concat(DashTexts(inputs, results));
    var shared := SplitLines(data, end);
    var lines := MergeLines(inputs, results, shared, multiset(inputs)[Stdin], end);
    report := RenderMerged(inputs, results, lines, delims, end, closing, io);
  }

  method RunParallel(raw: PasteCmdRaw, delims: seq<Bytes>, stdinFile: IOResult<StandardFile>, io: BenchIO.IO)
    returns (report: Report)
    requires delims != []
    modifies io.stdinRegion, io.statusObservationsRegion
    ensures ParallelRun(
              raw, io.fs(), io.trustedStreams(), io.statusObservations(), io.trustedNativeFailures(), old(io.stdin()),
              io.stdin(), stdinFile, delims, report)
  {
    hide *;
    reveal ParallelRun, OpenError, Closed;
    var inputs := InputsOf(raw.operands);
    var files := FileInputs(inputs);
    FilesAreFiles(inputs);
    var onStdin, opens := OpenFiles(files, Stdin in inputs, stdinFile, io);
    ghost var afterOpens := io.stdin();
    if |opens| > 0 && OpenError(opens[|opens| - 1]) {
      FilesKeepStdin(files[..|opens|], onStdin, io.fs(), io.trustedStreams(), old(io.stdin()), afterOpens, opens);
      var diagnostic := Diagnose(files[|opens| - 1], opens[|opens| - 1], io);
      report := Rejected(diagnostic, 1);
      return;
    }
    assert files[..|opens|] == files;
    if files != [] && Stdin in inputs && Closed(stdinFile) {
      FilesKeepStdin(files, onStdin, io.fs(), io.trustedStreams(), old(io.stdin()), afterOpens, opens);
      report := Rejected(ClosedStdinText, 1);
      return;
    }
    var count := multiset(inputs)[Stdin] + multiset(onStdin)[true];
    var stdinReads := ReadAll(seq(count, _ => Stdin), io);
    var closing := Closing(inputs, stdinFile, io);
    report := MergeReads(raw, onStdin, opens, stdinReads, delims, closing, io);
  }

  method SplitAll(results: seq<IOResult<Bytes>>, end: RawByte) returns (lines: seq<seq<Bytes>>)
    ensures |lines| == |results|
    ensures forall i: nat | i < |results| :: LinesOf(C.ReadResultData(results[i]), end, lines[i])
  {
    lines := [];
    for i := 0 to |results|
      invariant |lines| == i
      invariant forall j: nat | j < i :: LinesOf(C.ReadResultData(results[j]), end, lines[j])
    {
      var own := SplitLines(C.ReadResultData(results[i]), end);
      lines := lines + [own];
    }
  }

  method RunSerial(raw: PasteCmdRaw, delims: seq<Bytes>, stdinFile: IOResult<StandardFile>, io: BenchIO.IO)
    returns (report: Report)
    requires delims != []
    modifies io.stdinRegion
    ensures SerialRun(raw, io.fs(), io.trustedStreams(), old(io.stdin()), io.stdin(), stdinFile, delims, report)
  {
    var inputs := InputsOf(raw.operands);
    var end: RawByte := if raw.zeroTerminated then '\0' else '\n';
    var results := ReadAll(inputs, io);
    var lines := SplitAll(results, end);
    var closing := Closing(inputs, stdinFile, io);
    report := RenderSerial(inputs, results, lines, delims, end, closing, io);
  }

  method Prepare(raw: PasteCmdRaw, io: BenchIO.IO) returns (report: Report)
    modifies io.stdinRegion, io.statusObservationsRegion
    ensures PreparedSpec(raw, io, report)
  {
    hide HelpText, VersionText, Tokens, SerialRun, ParallelRun;
    if raw.mode.ModeHelp? {
      return Printed(HelpText(), 0);
    }
    if raw.mode.ModeVersion? {
      return Printed(VersionText(), 0);
    }
    var list := DelimiterList(raw);
    var tokens, unfinished := Tokenize(list);
    if unfinished {
      return Rejected(UnfinishedListText(list), 1);
    }
    var delims := Delimiters(tokens);
    assert delims != [] by {
      reveal Tokens, DelimiterList, WrittenTokens, Concat;
      assert list != [];
    }
    var stdinFile := io.GetStandardFile(StandardInput);
    if raw.serial {
      report := RunSerial(raw, delims, stdinFile, io);
    } else {
      report := RunParallel(raw, delims, stdinFile, io);
    }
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

  method RunCore(raw: PasteCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.stdinRegion, io.statusObservationsRegion, io.stdoutRegion, io.stderrRegion
    ensures PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  {
    var prepared := Prepare(raw, io);
    exit := Print(prepared, io);
    report := prepared;
  }
}
