include "../Spec/HeadSpec.dfy"
include "../Proof/HeadProof.dfy"

module HeadCore {
  import BenchIO
  import C = IOContract
  import Errnos
  import Result = Results
  import StringEscaping
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened Emission
  import opened InputFiles
  import opened Sequences
  import opened HeadProof
  import opened HeadSchema
  import opened HeadSpec

  // The digits at the start of `text` and their value. The count texts are read with loops, so that a long one
  // cannot exhaust the stack.
  method ReadDigits(text: string) returns (length: nat, value: nat)
    ensures length == DigitCount(text) && value == Saturated(DigitsValue(text[..length]))
  {
    length, value := 0, 0;
    while length < |text| && IsDigit(text[length])
      invariant length <= |text| && forall i | 0 <= i < length :: IsDigit(text[i])
      invariant value == Saturated(DigitsValue(text[..length]))
    {
      assert text[..length + 1][..length] == text[..length];
      var next := value * 10 + (text[length] as int - '0' as int);
      value := if next <= MaxCount then next else MaxCount + 1;
      length := length + 1;
    }
    DigitCountIs(text, length);
  }

  method ReadCount(text: string) returns (count: Count)
    ensures count == CountValue(text)
  {
    var start := 0;
    while start < |text| && IsSpace(text[start])
      invariant start <= |text| && SkipSpace(text) == SkipSpace(text[start..])
    {
      assert text[start..][1..] == text[start + 1..];
      start := start + 1;
    }
    assert SkipSpace(text[start..]) == text[start..];
    if start < |text| && text[start] == '+' {
      assert text[start..][1..] == text[start + 1..];
      start := start + 1;
    }
    var rest := text[start..];
    assert rest == Unsigned(text);
    var digits, value := ReadDigits(rest);
    if digits > 0 && IsSuffix(rest[digits..]) {
      var multiplier := Multiplier(rest[digits..]);
      MultiplierPositive(rest[digits..]);
      ClampSaturated(DigitsValue(rest[..digits]), multiplier);
      count := Amount(Clamp(value * multiplier));
    } else if digits == 0 && text != "" && IsSuffix(text) {
      count := Amount(Clamp(Multiplier(text)));
    } else {
      count := NotANumber;
    }
  }

  method AnyRefused(counts: seq<CountArg>) returns (refused: bool)
    ensures refused == Refuses(counts)
  {
    for i := 0 to |counts|
      invariant forall j: nat | j < i :: !Refused(counts[j])
    {
      var count := ReadCount(CountBody(counts[i].text));
      if count.NotANumber? {
        return true;
      }
    }
    return false;
  }

  // Reads the old form: the first letter that GNU does not know, or what the form asks for.
  method ReadOldForm(form: string)
    returns (bad: bool, letter: char, selection: Selection, headers: Headers, zero: bool)
    ensures bad == BadLetters(Letters(form))
    ensures bad ==> exists i: nat :: FirstBadLetter(Letters(form), i) && letter == Letters(form)[i]
    ensures !bad ==> selection == OldSelection(form) && headers == OldHeaders(form)
    ensures !bad ==> (zero <==> 'z' in Letters(form))
  {
    bad, letter, selection, headers, zero := false, ' ', Selection(CountLines, false, 0), ByNumber, false;
    var digits, value := ReadDigits(form);
    var letters := form[digits..];
    var unit, size, header := ' ', ' ', ' ';
    for i := 0 to |letters|
      invariant !bad && forall j: nat | j < i :: letters[j] in "cbkmlqvz"
      invariant unit == LastOf(letters[..i], "cbkml") && size == LastOf(letters[..i], "cbkm")
      invariant header == LastOf(letters[..i], "qv")
      invariant zero <==> 'z' in letters[..i]
    {
      var ch := letters[i];
      if ch !in "cbkmlqvz" {
        assert FirstBadLetter(letters, i);
        return true, ch, selection, headers, zero;
      }
      assert letters[..i + 1][..i] == letters[..i];
      assert letters[..i + 1] == letters[..i] + [ch];
      if ch in "cbkml" { unit := ch; }
      if ch in "cbkm" { size := ch; }
      if ch in "qv" { header := ch; }
      if ch == 'z' { zero := true; }
    }
    assert letters[..|letters|] == letters;
    var multiplier := if size == 'b' then 512 else if size == 'k' then 1024 else if size == 'm' then 1048576 else 1;
    ClampSaturated(DigitsValue(form[..digits]), multiplier);
    selection := Selection(if unit == 'l' || unit == ' ' then CountLines else CountBytes, false,
                           Clamp(value * multiplier));
    headers := if header == 'q' then Never else if header == 'v' then Always else ByNumber;
  }

  // ends[k] is the number of bytes in the first k + 1 records.
  method RecordEnds(data: Bytes, delimiter: RawByte) returns (ends: seq<nat>, ghost records: seq<Bytes>)
    ensures RecordsOf(data, delimiter, records) && |ends| == |records|
    ensures forall k: nat | k < |records| :: ends[k] == |Concat(records[..k + 1])|
  {
    ends, records := [], [];
    var start := 0;
    for p := 0 to |data|
      invariant 0 <= start <= p && |ends| == |records|
      invariant Concat(records) == data[..start]
      invariant delimiter !in data[start..p]
      invariant forall i | 0 <= i < |records| ::
          records[i] != [] && delimiter !in records[i][..|records[i]| - 1] &&
          records[i][|records[i]| - 1] == delimiter
      invariant forall k: nat | k < |records| :: ends[k] == |Concat(records[..k + 1])|
    {
      if data[p] == delimiter {
        ghost var record := data[start..p + 1];
        ghost var next := records + [record];
        assert record[..|record| - 1] == data[start..p];
        assert next[..|records|] == records;
        assert Concat(next) == data[..p + 1];
        assert forall k: nat {:trigger records[..k + 1]} | k < |records| :: next[..k + 1] == records[..k + 1];
        assert next[..|records| + 1] == next;
        records := next;
        ends := ends + [p + 1];
        start := p + 1;
      } else {
        assert data[start..p + 1] == data[start..p] + [data[p]];
      }
    }
    assert data[start..] == data[start..|data|];
    if start < |data| {
      ghost var record := data[start..];
      ghost var next := records + [record];
      assert record[..|record| - 1] == data[start..|data| - 1];
      assert next[..|records|] == records;
      assert Concat(next) == data[..|data|];
      assert forall k: nat {:trigger records[..k + 1]} | k < |records| :: next[..k + 1] == records[..k + 1];
      assert next[..|records| + 1] == next;
      records := next;
      ends := ends + [|data|];
    }
    assert Concat(records) == data;
  }

  method Select(selection: Selection, delimiter: RawByte, data: Bytes) returns (output: Bytes)
    ensures Selected(selection, delimiter, data, output)
  {
    match selection.unit {
      case CountBytes =>
        output := data[..Kept(selection, |data|)];
      case CountLines =>
        var ends, records := RecordEnds(data, delimiter);
        var kept := Kept(selection, |ends|);
        var cut := if kept == 0 then 0 else ends[kept - 1];
        ConcatSplit(records, kept);
        assert records[..0] == [];
        assert Concat(records[..kept]) == data[..cut];
        output := data[..cut];
    }
  }

  method ReadInput(selection: Selection, stdinFile: IOResult<StandardFile>, input: Input, io: BenchIO.IO)
    returns (outcome: Outcome)
    modifies io.stdinRegion
    ensures InputTaken(selection, io.fs(), io.trustedStreams(), stdinFile, input, old(io.stdin()), io.stdin(), outcome)
  {
    var nothing := ReadsNothing(selection);
    match input {
      case Stdin =>
        if nothing {
          outcome := Taken(Result.Ok([]));
        } else if selection.fromEnd && stdinFile.Err? {
          outcome := NoStatus(stdinFile.e);
        } else {
          var result := io.ReadStdin();
          outcome := Taken(result);
        }
      case File(path) =>
        var result: IOResult<Bytes>;
        if nothing {
          result := io.ProbeReadFile(path);
        } else {
          result := io.ReadFile(path);
        }
        outcome := Taken(result);
    }
  }

  method ReadInputs(selection: Selection, inputs: seq<Input>, stdinFile: IOResult<StandardFile>, io: BenchIO.IO)
    returns (outcomes: seq<Outcome>)
    modifies io.stdinRegion
    ensures InputsTaken(selection, io.fs(), io.trustedStreams(), stdinFile, inputs, old(io.stdin()), io.stdin(),
                        outcomes)
    ensures |outcomes| == |inputs|
  {
    hide *;
    outcomes := [];
    ghost var states := [io.stdin()];
    for i := 0 to |inputs|
      invariant |outcomes| == i && |states| == i + 1
      invariant states[0] == old(io.stdin()) && states[i] == io.stdin()
      invariant forall j: nat | j < i ::
          InputTaken(selection, io.fs(), io.trustedStreams(), stdinFile, inputs[j], states[j], states[j + 1],
                     outcomes[j])
    {
      var outcome := ReadInput(selection, stdinFile, inputs[i], io);
      outcomes := outcomes + [outcome];
      states := states + [io.stdin()];
    }
    reveal InputsTaken;
  }

  method DiagnosticOf(input: Input, outcome: Outcome, io: BenchIO.IO) returns (diagnostic: Bytes)
    ensures diagnostic == Diagnostic(input, outcome)
  {
    hide *;
    reveal Diagnostic, ErrorReason;
    match outcome {
      case NoStatus(error) =>
        var reason := io.GetCLocaleErrnoText(C.IOErrorErrno(error));
        diagnostic := "head: cannot fstat 'standard input': " + Utf8.Encode(reason) + "\n";
      case Taken(result) =>
        if result.Ok? {
          return [];
        }
        var text := io.GetCLocaleErrnoText(C.IOErrorErrno(result.e));
        var name := if input.Stdin? then "'standard input'"
        else StringEscaping.SpecQuoteAfBytes(Utf8.Encode(input.path));
        var reason := Utf8.Encode(text) + "\n";
        if input.File? && C.ReadResultStage(result) == CloseFailed {
          diagnostic := "head: failed to close " + name + ": " + reason;
        } else if input.Stdin? || C.IOErrorIsReadFailure(result.e) {
          diagnostic := "head: error reading " + name + ": " + reason;
        } else {
          diagnostic := "head: cannot open " + name + " for reading: " + reason;
        }
    }
  }

  method Render(
    selection: Selection, delimiter: RawByte, headers: bool, inputs: seq<Input>, outcomes: seq<Outcome>,
    closing: seq<Part>, io: BenchIO.IO
  ) returns (report: Report)
    requires |outcomes| == |inputs|
    ensures RunReport(selection, delimiter, headers, inputs, outcomes, closing, report)
  {
    hide *;
    var writes: seq<seq<Part>> := [];
    var shownAny, failed := false, false;
    for i := 0 to |inputs|
      invariant |writes| == i
      invariant shownAny <==> exists j: nat | j < i :: Opened(outcomes[j])
      invariant failed <==> exists j: nat | j < i :: Failed(outcomes[j])
      invariant forall j: nat | j < i ::
          InputWrite(selection, delimiter, headers, inputs, outcomes, j, writes[j])
    {
      var selected := Select(selection, delimiter, DataOf(outcomes[i]));
      var header: Bytes := [];
      if headers && Opened(outcomes[i]) {
        header := HeaderText(inputs[i], !shownAny);
      }
      var diagnostic := DiagnosticOf(inputs[i], outcomes[i], io);
      var write := [Out(header + selected), Diag(diagnostic)];
      assert !shownAny <==> forall j: nat | j < i :: !Opened(outcomes[j]);
      assert InputWrite(selection, delimiter, headers, inputs, outcomes, i, write) by {
        reveal InputWrite;
      }
      writes := writes + [write];
      shownAny := shownAny || Opened(outcomes[i]);
      failed := failed || Failed(outcomes[i]);
    }
    report := Report(Concat(writes) + closing, if closing != [] || failed then 1 else 0);
    assert RunReport(selection, delimiter, headers, inputs, outcomes, closing, report) by {
      reveal RunReport;
    }
  }

  // Reads the inputs and builds everything that the run prints.
  method Prepare(raw: HeadCmdRaw, io: BenchIO.IO) returns (report: Report)
    modifies io.stdinRegion
    ensures PreparedSpec(raw, io, report)
  {
    hide *;
    reveal PreparedSpec;
    var bad, letter, oldSelection, oldHeaders, oldZero := ReadOldForm(raw.oldForm);
    if bad {
      return Rejected(TrailingOptionText(letter), 1);
    }
    var selection := Selection(CountLines, false, 10);
    if raw.oldForm != "" {
      selection := oldSelection;
    }
    for i := 0 to |raw.counts|
      modifies {}
      invariant forall j: nat | j < i :: !Refused(raw.counts[j])
      invariant i == 0 ==>
          selection == if raw.oldForm != "" then OldSelection(raw.oldForm) else Selection(CountLines, false, 10)
      invariant i > 0 ==>
          CountValue(CountBody(raw.counts[i - 1].text)).Amount? &&
          selection == Selection(raw.counts[i - 1].unit, FromEnd(raw.counts[i - 1].text),
                                 CountValue(CountBody(raw.counts[i - 1].text)).value)
    {
      var text := raw.counts[i].text;
      var count := ReadCount(CountBody(text));
      if count.NotANumber? {
        assert FirstRefused(raw.counts, i) by { reveal FirstRefused, Refused; }
        assert Refuses(raw.counts) by { reveal Refuses, FirstRefused, Refused; }
        return Rejected(BadCountText(raw.counts[i]), 1);
      }
      assert !Refused(raw.counts[i]) by { reveal Refused; }
      selection := Selection(raw.counts[i].unit, FromEnd(text), count.value);
    }
    assert !Refuses(raw.counts) by { reveal Refuses; }
    assert selection == SelectionOf(raw) by { reveal SelectionOf; }
    match raw.mode {
      case ModeDigit(digit) => return Rejected(TrailingOptionText(digit), 1);
      case ModeHelp => return Printed(HelpText(), 0);
      case ModeVersion => return Printed(VersionText(), 0);
      case ModeRun =>
    }
    var shown := if raw.headers.ByNumber? then oldHeaders else raw.headers;
    assert shown == HeadersOf(raw) by { reveal HeadersOf; }
    var delimiter: RawByte := if raw.zeroTerminated || oldZero then '\0' else '\n';
    assert delimiter == Delimiter(raw) by { reveal Delimiter; }
    var inputs := InputsOf(raw.operands);
    var headers := shown.Always? || (shown.ByNumber? && |inputs| > 1);
    var stdinFile := io.GetStandardFile(StandardInput);
    var closing: seq<Part> := [];
    if Stdin in inputs && stdinFile.Err? && C.IOErrorErrno(stdinFile.e) == Errnos.EBADF {
      var reason := io.GetCLocaleErrnoText(Errnos.EBADF);
      closing := [Diag("head: -: " + Utf8.Encode(reason) + "\n")];
    }
    assert closing == ClosingWrites(inputs, stdinFile) by { reveal ClosingWrites; }
    var outcomes := ReadInputs(selection, inputs, stdinFile, io);
    report := Render(selection, delimiter, headers, inputs, outcomes, closing, io);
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

  method RunCore(raw: HeadCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.stdinRegion, io.stdoutRegion, io.stderrRegion
    ensures PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  {
    var prepared := Prepare(raw, io);
    exit := Print(prepared, io);
    report := prepared;
  }
}
