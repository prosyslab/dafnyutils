include "../Spec/TailSpec.dfy"
include "../Proof/TailProof.dfy"

module TailCore {
  import BenchIO
  import C = IOContract
  import Errnos
  import StringEscaping
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened Emission
  import opened InputFiles
  import opened Sequences
  import opened TailProof
  import opened TailSchema
  import opened TailSpec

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

  // Takes the white space and the sign before the digits of a count.
  method ReadSign(text: string) returns (negative: bool, rest: string)
    ensures var signed := SkipSpace(text);
            negative == (signed != "" && signed[0] == '-') &&
            rest == (if signed != "" && signed[0] in "+-" then signed[1..] else signed)
  {
    var start := 0;
    while start < |text| && IsSpace(text[start])
      invariant start <= |text| && SkipSpace(text) == SkipSpace(text[start..])
    {
      assert text[start..][1..] == text[start + 1..];
      start := start + 1;
    }
    assert SkipSpace(text[start..]) == text[start..];
    negative, rest := false, text[start..];
    if rest != "" && rest[0] in "+-" {
      negative := rest[0] == '-';
      rest := rest[1..];
    }
  }

  method ReadCount(text: string) returns (count: Count)
    ensures count == CountValue(text)
  {
    hide *;
    reveal CountValue, Clamp, Saturated;
    var negative, rest := ReadSign(text);
    var digits, value := ReadDigits(rest);
    if digits > 0 && IsSuffix(rest[digits..]) {
      var multiplier := Multiplier(rest[digits..]);
      MultiplierPositive(rest[digits..]);
      ClampSaturated(DigitsValue(rest[..digits]), multiplier);
      if negative && value > 0 {
        count := BelowZero;
      } else {
        count := Amount(Clamp(value * multiplier));
      }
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
      if !count.Amount? {
        return true;
      }
    }
    return false;
  }

  method ReadOldNumber(form: string) returns (number: nat)
    requires form != ""
    ensures number == OldNumber(form)
  {
    var digits, value := ReadDigits(form[1..]);
    ClampSaturated(DigitsValue(form[1..][..digits]), 1);
    number := if digits == 0 then 10 else Clamp(value);
    if form[|form| - 1] == 'b' {
      number := Clamp(number * 512);
    }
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
        output := data[Skipped(selection, |data|)..];
      case CountLines =>
        var ends, records := RecordEnds(data, delimiter);
        var skipped := Skipped(selection, |ends|);
        var cut := if skipped == 0 then 0 else ends[skipped - 1];
        ConcatSplit(records, skipped);
        assert records[..0] == [];
        assert Concat(records[..skipped]) == data[..cut];
        assert data == data[..cut] + data[cut..];
        output := data[cut..];
    }
  }

  method ReadInput(stdinFile: IOResult<StandardFile>, input: Input, io: BenchIO.IO) returns (outcome: Outcome)
    modifies io.stdinRegion
    ensures InputTaken(io.fs(), io.trustedStreams(), stdinFile, input, old(io.stdin()), io.stdin(), outcome)
  {
    match input {
      case Stdin =>
        if stdinFile.Err? {
          outcome := NoStatus(stdinFile.e);
        } else {
          var result := io.ReadStdin();
          outcome := Taken(result);
        }
      case File(path) =>
        var result := io.ReadFile(path);
        outcome := Taken(result);
    }
  }

  // Reads the inputs up to the first one that ends the run.
  method ReadInputs(
    selection: Selection, delimiter: RawByte, inputs: seq<Input>, stdinFile: IOResult<StandardFile>, io: BenchIO.IO
  ) returns (outcomes: seq<Outcome>)
    modifies io.stdinRegion
    ensures |outcomes| <= |inputs|
    ensures InputsTaken(io.fs(), io.trustedStreams(), stdinFile, inputs[..|outcomes|], old(io.stdin()), io.stdin(),
                        outcomes)
    ensures forall i: nat | i + 1 < |outcomes| :: !EndsRun(selection, delimiter, outcomes[i])
    ensures |outcomes| < |inputs| ==> |outcomes| > 0 && EndsRun(selection, delimiter, outcomes[|outcomes| - 1])
  {
    hide *;
    outcomes := [];
    ghost var states := [io.stdin()];
    var ended := false;
    while |outcomes| < |inputs| && !ended
      invariant |outcomes| <= |inputs| && |states| == |outcomes| + 1
      invariant states[0] == old(io.stdin()) && states[|outcomes|] == io.stdin()
      invariant forall j: nat | j < |outcomes| ::
                  InputTaken(io.fs(), io.trustedStreams(), stdinFile, inputs[j], states[j], states[j + 1], outcomes[j])
      invariant forall j: nat | j + 1 < |outcomes| :: !EndsRun(selection, delimiter, outcomes[j])
      invariant ended <==> |outcomes| > 0 && EndsRun(selection, delimiter, outcomes[|outcomes| - 1])
      decreases |inputs| - |outcomes|
    {
      var outcome := ReadInput(stdinFile, inputs[|outcomes|], io);
      outcomes := outcomes + [outcome];
      states := states + [io.stdin()];
      ended := EndsRun(selection, delimiter, outcome);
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
        diagnostic := "tail: cannot fstat 'standard input': " + Utf8.Encode(reason) + "\n";
      case Taken(result) =>
        if result.Ok? {
          return [];
        }
        var text := io.GetCLocaleErrnoText(C.IOErrorErrno(result.e));
        var name := if input.Stdin? then "'standard input'"
        else StringEscaping.SpecQuoteAfBytes(Utf8.Encode(input.path));
        var reason := Utf8.Encode(text) + "\n";
        if input.Stdin? || C.IOErrorIsReadFailure(result.e) {
          diagnostic := "tail: error reading " + name + ": " + reason;
        } else {
          diagnostic := "tail: cannot open " + name + " for reading: " + reason;
        }
    }
  }

  method Render(
    selection: Selection, delimiter: RawByte, headers: bool, inputs: seq<Input>, outcomes: seq<Outcome>,
    closing: seq<Part>, io: BenchIO.IO
  ) returns (report: Report)
    requires |outcomes| <= |inputs|
    ensures RunReport(selection, delimiter, headers, inputs, outcomes, closing, report)
  {
    hide *;
    var writes: seq<seq<Part>> := [];
    var shownAny, failed := false, false;
    for i := 0 to |outcomes|
      invariant |writes| == i
      invariant shownAny <==> exists j: nat | j < i :: Opened(outcomes[j])
      invariant failed <==> exists j: nat | j < i :: Failed(outcomes[j])
      invariant forall j: nat | j < i ::
          InputWrite(selection, delimiter, headers, inputs, outcomes, j, writes[j])
    {
      var selected := Select(selection, delimiter, DataOf(selection, outcomes[i]));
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
  method Prepare(raw: TailCmdRaw, io: BenchIO.IO) returns (report: Report)
    modifies io.stdinRegion
    ensures PreparedSpec(raw, io, report)
  {
    hide *;
    reveal PreparedSpec;
    var fromStart := raw.oldForm != "" && raw.oldForm[0] == '+';
    var unit := OldUnit(raw.oldForm);
    var number: nat := 10;
    if raw.oldForm != "" {
      number := ReadOldNumber(raw.oldForm);
    }
    for i := 0 to |raw.counts|
      modifies {}
      invariant forall j: nat | j < i :: !Refused(raw.counts[j])
      invariant fromStart <==>
                (raw.oldForm != "" && raw.oldForm[0] == '+') ||
                exists j | 0 <= j < i :: raw.counts[j].text != "" && raw.counts[j].text[0] == '+'
      invariant i == 0 ==>
          unit == OldUnit(raw.oldForm) && number == (if raw.oldForm != "" then OldNumber(raw.oldForm) else 10)
      invariant i > 0 ==>
          unit == raw.counts[i - 1].unit && CountValue(CountBody(raw.counts[i - 1].text)) == Amount(number)
    {
      var text := raw.counts[i].text;
      var count := ReadCount(CountBody(text));
      if !count.Amount? {
        assert FirstRefused(raw.counts, i) by { reveal FirstRefused, Refused; }
        assert Refuses(raw.counts) by { reveal Refuses, FirstRefused, Refused; }
        var kind := if raw.counts[i].unit.CountLines? then "lines" else "bytes";
        var reason := if count.BelowZero? then ": Value too large for defined data type" else "";
        var message := "tail: invalid number of " + kind + ": " +
        StringEscaping.SpecLocaleQuoteBytes(Utf8.Encode(CountBody(text))) + reason + "\n";
        assert message == BadCountText(raw.counts[i]) by { reveal BadCountText; }
        return Rejected(message, 1);
      }
      assert !Refused(raw.counts[i]) by { reveal Refused; }
      fromStart := fromStart || (text != "" && text[0] == '+');
      unit, number := raw.counts[i].unit, count.value;
    }
    assert !Refuses(raw.counts) by { reveal Refuses; }
    var selection := Selection(unit, fromStart, if fromStart && 0 < number < MaxCount then number - 1 else number);
    assert selection == SelectionOf(raw) by { reveal SelectionOf, FromStart; }
    match raw.mode {
      case ModeDigit(digit) =>
        return Rejected("tail: option used in invalid context -- " + Utf8.EncodeChar(digit) + "\n", 1);
      case ModeHelp => return Printed(HelpText(), 0);
      case ModeVersion => return Printed(VersionText(), 0);
      case ModeRun =>
    }
    if PrintsNothing(selection) {
      return Report([], 0);
    }
    var delimiter := Delimiter(raw);
    var inputs := InputsOf(raw.operands);
    var headers := raw.headers.Always? || (raw.headers.ByNumber? && |inputs| > 1);
    var stdinFile := io.GetStandardFile(StandardInput);
    var outcomes := ReadInputs(selection, delimiter, inputs, stdinFile, io);
    var ended := |outcomes| > 0 && EndsRun(selection, delimiter, outcomes[|outcomes| - 1]);
    var closing: seq<Part> := [];
    if !ended && Stdin in inputs && stdinFile.Err? && C.IOErrorErrno(stdinFile.e) == Errnos.EBADF {
      var reason := io.GetCLocaleErrnoText(Errnos.EBADF);
      closing := [Diag("tail: -: " + Utf8.Encode(reason) + "\n")];
    }
    assert closing == if ended then [] else ClosingWrites(inputs, stdinFile) by { reveal ClosingWrites; }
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

  method RunCore(raw: TailCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.stdinRegion, io.stdoutRegion, io.stderrRegion
    ensures PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  {
    var prepared := Prepare(raw, io);
    exit := Print(prepared, io);
    report := prepared;
  }
}
