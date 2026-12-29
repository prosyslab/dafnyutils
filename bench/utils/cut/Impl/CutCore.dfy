include "../../../core/CliText.dfy"
include "../Proof/CutProof.dfy"

module CutCore {
  import BenchIO
  import C = IOContract
  import CliText
  import Errnos
  import StringEscaping
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened CliTypes
  import opened CutSchema
  import opened CutSpec
  import opened CutProof
  import opened Emission
  import opened InputFiles
  import opened Sequences

  // StringEscaping.SpecLocaleQuoteBytes, without recursion.
  method LocaleQuote(bytes: Bytes) returns (quoted: Bytes)
    ensures quoted == StringEscaping.SpecLocaleQuoteBytes(bytes)
  {
    var body: Bytes := [];
    for i := |bytes| downto 0
      invariant body == StringEscaping.SpecLocaleQuoteBody(bytes[i..])
    {
      assert bytes[i..][0] == bytes[i] && bytes[i..][1..] == bytes[i + 1..];
      var piece := if bytes[i] == 0 as char then StringEscaping.SpecNulEscape(bytes[i + 1..])
      else StringEscaping.SpecLocaleQuoteByte(bytes[i]);
      body := piece + body;
    }
    assert bytes[0..] == bytes;
    quoted := "'" + body + "'";
  }

  method QuoteText(text: string) returns (quoted: Bytes)
    ensures quoted == Quote(text)
  {
    var bytes := Utf8.Encode(text);
    quoted := LocaleQuote(bytes);
  }

  // StringEscaping.SpecCQuoteBytes, without recursion.
  method CBody(bytes: Bytes) returns (body: Bytes)
    ensures body == StringEscaping.SpecCQuoteBytes(bytes)
  {
    body := [];
    for i := |bytes| downto 0
      invariant body == StringEscaping.SpecCQuoteBytes(bytes[i..])
    {
      assert bytes[i..][0] == bytes[i] && bytes[i..][1..] == bytes[i + 1..];
      var piece := if bytes[i] == 0 as char then StringEscaping.SpecNulEscape(bytes[i + 1..])
      else StringEscaping.SpecCQuoteByte(bytes[i]);
      body := piece + body;
    }
    assert bytes[0..] == bytes;
  }

  // StringEscaping.SpecShellEscapeTail from the start, without recursion.
  method ShellEscape(bytes: Bytes) returns (escaped: Bytes)
    ensures escaped == StringEscaping.SpecShellEscapeTail(bytes, false)
  {
    escaped := [];
    var ansi := false;
    assert bytes[0..] == bytes;
    for i := 0 to |bytes|
      invariant StringEscaping.SpecShellEscapeTail(bytes, false) ==
                escaped + StringEscaping.SpecShellEscapeTail(bytes[i..], ansi)
    {
      assert bytes[i..][0] == bytes[i] && bytes[i..][1..] == bytes[i + 1..];
      var byte := bytes[i];
      var piece: Bytes;
      var next := false;
      if byte == '\'' {
        piece := "'\\''";
      } else if StringEscaping.SpecNeedsAnsiEscape(byte) {
        piece := (if ansi then [] else "'$'") + StringEscaping.SpecAnsiEscape(byte);
        next := true;
      } else {
        piece := (if ansi then "''" else []) + [byte];
      }
      assert StringEscaping.SpecShellEscapeTail(bytes[i..], ansi) ==
             piece + StringEscaping.SpecShellEscapeTail(bytes[i + 1..], next);
      escaped, ansi := escaped + piece, next;
    }
    assert bytes[|bytes|..] == [];
    escaped := escaped + "'";
  }

  // StringEscaping.SpecQuoteFBytes, without recursion: an operand can be longer than the stack allows.
  method QuoteName(bytes: Bytes) returns (quoted: Bytes)
    ensures quoted == StringEscaping.SpecQuoteFBytes(bytes)
  {
    var trigger := false;
    var compatible := true;
    if |bytes| != 0 {
      for i := |bytes| downto 1
        invariant trigger == StringEscaping.SpecHasShellQuoteTriggerTail(bytes[i..])
        invariant compatible == StringEscaping.SpecShellCompatibleTail(bytes[i..])
      {
        assert bytes[i..][0] == bytes[i] && bytes[i..][1..] == bytes[i + 1..];
        trigger := StringEscaping.SpecShellQuoteTriggerByte(bytes[i], false, false) || trigger;
        compatible := StringEscaping.SpecShellCompatibleByte(bytes[i], false, false) && compatible;
      }
      trigger := StringEscaping.SpecShellQuoteTriggerByte(bytes[0], true, |bytes| == 1) || trigger;
      compatible := StringEscaping.SpecShellCompatibleByte(bytes[0], true, |bytes| == 1) && compatible;
      if !trigger {
        return bytes;
      }
    }
    assert compatible == StringEscaping.SpecAllShellCompatible(bytes);
    if StringEscaping.SpecContainsApostrophe(bytes) && compatible {
      var body := CBody(bytes);
      quoted := "\"" + body + "\"";
    } else {
      var escaped := ShellEscape(bytes);
      quoted := "'" + escaped;
    }
  }

  method ErrorMessage(input: Input, reason: string) returns (message: Bytes)
    ensures message == InputErrorText(input, reason)
  {
    var name: Bytes := "-";
    if input.File? {
      name := Utf8.Encode(input.path);
    }
    var quoted := QuoteName(name);
    var text := Utf8.Encode(reason);
    message := "cut: " + quoted + ": " + text + "\n";
  }

  // The message for a number that is too large. Its digits start at `start`.
  method TooLarge(list: string, start: nat) returns (message: Bytes)
    requires start <= |list|
    ensures message == UsageText("byte/character offset " + Quote(LeadingDigits(list[start..])) + " is too large")
  {
    var end := start;
    while end < |list| && '0' <= list[end] <= '9'
      invariant start <= end <= |list|
      invariant LeadingDigits(list[start..]) == list[start..end] + LeadingDigits(list[end..])
    {
      assert list[end..][1..] == list[end + 1..];
      assert list[start..end + 1] == list[start..end] + [list[end]];
      end := end + 1;
    }
    assert end < |list| ==> list[end..][0] == list[end];
    assert LeadingDigits(list[end..]) == "";
    assert LeadingDigits(list[start..]) == list[start..end];
    var digits := QuoteText(list[start..end]);
    message := UsageText("byte/character offset " + digits + " is too large");
  }

  // What the reader knows about the item that it is in. `side` is the start of the number that it is reading.
  datatype Reading = Reading(start: nat, side: nat, dash: bool, lower: nat, value: nat)

  ghost predicate Read(list: string, p: nat, r: Reading)
  {
    r.start <= r.side <= p <= |list| && r.start == ItemStart(list, p) && r.side == DigitsStart(list, p) &&
    r.value == Number(list[r.side..p]) && (forall i | r.side <= i < p :: IsDigit(list[i])) &&
    if r.dash then
      r.start < r.side && list[r.side - 1] == '-' && '-' !in list[r.start..r.side - 1] &&
      r.lower == Number(list[r.start..r.side - 1]) && (r.start < r.side - 1 ==> r.lower != 0)
    else r.side == r.start
  }

  // The item up to `p` in terms of what the reader knows.
  lemma ItemRead(list: string, p: nat, r: Reading)
    requires Read(list, p, r)
    ensures var item := list[r.start..p];
            ('-' in item <==> r.dash) &&
            (r.dash ==>
               DashIn(item) == r.side - 1 - r.start &&
               item[..DashIn(item)] == list[r.start..r.side - 1] && item[DashIn(item) + 1..] == list[r.side..p]) &&
            (!r.dash ==> DashIn(item) == |item| && item == list[r.side..p])
  {
    var item := list[r.start..p];
    if r.dash {
      var k := r.side - 1 - r.start;
      assert item[..k] == list[r.start..r.side - 1] && item[k] == '-';
      DashAt(item, k);
      assert item[k + 1..] == list[r.side..p];
    } else {
      assert item == list[r.side..p];
      DashAt(item, |item|);
    }
  }

  // Checks the item that ends at `p` and gives its range.
  method CloseItem(list: string, p: nat, r: Reading) returns (fault: Bytes, span: Span)
    requires Read(list, p, r) && (p == |list| || IsSeparator(list[p]))
    ensures fault == Fault(list, p)
    ensures fault == [] ==> span == SpanOf(list, r.start, p)
  {
    ItemRead(list, p, r);
    ghost var item := list[r.start..p];
    var hasLower := r.dash && r.start < r.side - 1;
    var hasUpper := r.side < p;
    var first := if !r.dash then r.value else if hasLower then r.lower else 1;
    var last := if !r.dash then r.value else if hasUpper then r.value else MaxPosition;
    span := Span(first, last);
    assert item[..|item|] == item;
    assert span == SpanOf(list, r.start, p) by {
      assert first == FirstNamed(item);
      assert last == LastNamed(item);
    }
    if !r.dash {
      fault := if r.value == 0 then UsageText("byte/character positions are numbered from 1") else [];
    } else if !hasLower && !hasUpper {
      fault := UsageText("invalid range with no endpoint: -");
    } else if hasUpper && r.value < first {
      fault := UsageText("invalid decreasing range");
    } else {
      fault := [];
    }
  }

  // What a '-' at `p` does to the reading.
  lemma DashStep(list: string, p: nat, r: Reading)
    requires p < |list| && list[p] == '-' && Read(list, p, r)
    ensures Fault(list, p) ==
            (if r.dash then UsageText("invalid byte or character range")
             else if r.start < p && r.value == 0 then UsageText("byte/character positions are numbered from 1")
             else [])
    ensures !r.dash && !(r.start < p && r.value == 0) ==> Read(list, p + 1, Reading(r.start, p + 1, true, r.value, 0))
  {
    ItemRead(list, p, r);
    hide UsageText;
    assert !IsSeparator(list[p]) && !IsDigit(list[p]);
    assert ItemStart(list, p + 1) == r.start;
    if !r.dash && !(r.start < p && r.value == 0) {
      assert DigitsStart(list, p + 1) == p + 1;
      assert list[p + 1..p + 1] == [];
      assert list[r.start..p] == list[r.side..p];
    }
  }

  // What a digit at `p` does to the reading.
  lemma DigitStep(list: string, p: nat, r: Reading)
    requires p < |list| && IsDigit(list[p]) && Read(list, p, r)
    ensures var value := r.value * 10 + (list[p] as int - '0' as int);
            Fault(list, p) ==
            (if value < MaxPosition then []
             else UsageText("byte/character offset " + Quote(LeadingDigits(list[r.side..])) + " is too large")) &&
            Read(list, p + 1, r.(value := value))
  {
    hide UsageText, Quote;
    assert !IsSeparator(list[p]) && list[p] != '-';
    assert ItemStart(list, p + 1) == r.start;
    assert DigitsStart(list, p + 1) == r.side;
    assert list[r.side..p + 1] == list[r.side..p] + [list[p]];
    NumberSnoc(list[r.side..p], list[p]);
  }

  // Reads list[p], which is not a separator.
  method ReadChar(list: string, p: nat, r: Reading) returns (fault: Bytes, next: Reading)
    requires p < |list| && !IsSeparator(list[p]) && Read(list, p, r)
    ensures fault == Fault(list, p)
    ensures fault == [] ==> Read(list, p + 1, next) && next.start == r.start
  {
    hide *;
    reveal UsageText;
    next := r;
    var ch := list[p];
    if ch == '-' {
      DashStep(list, p, r);
      if r.dash {
        fault := UsageText("invalid byte or character range");
      } else if r.start < p && r.value == 0 {
        fault := UsageText("byte/character positions are numbered from 1");
      } else {
        fault := [];
        next := Reading(r.start, p + 1, true, r.value, 0);
      }
    } else if '0' <= ch <= '9' {
      assert IsDigit(ch) by { reveal IsDigit; }
      DigitStep(list, p, r);
      var value := r.value * 10 + (ch as int - '0' as int);
      if value < MaxPosition {
        fault := [];
        next := r.(value := value);
      } else {
        assert r.side <= |list| by { reveal Read; }
        fault := TooLarge(list, r.side);
      }
    } else {
      var rest := QuoteText(list[p..]);
      fault := UsageText("invalid byte/character position " + rest);
      assert fault == Fault(list, p) by {
        reveal Fault, IsSeparator, IsDigit;
      }
    }
  }

  // Reads the list from left to right and stops at the first thing that is wrong.
  method ParseList(list: string) returns (fault: Bytes, spans: seq<Span>)
    ensures fault == [] ==> !Refused(list) && Holds(list, |list| + 1, spans)
    ensures fault != [] ==> exists p: nat | p <= |list| :: FirstFault(list, p) && fault == Fault(list, p)
  {
    hide Fault, FirstFault, Holds, Read;
    spans := [];
    var r := Reading(0, 0, false, 0, 0);
    assert Read(list, 0, r) by {
      reveal Read;
      assert list[0..0] == [];
    }
    assert Holds(list, 0, []) by { reveal Holds; }
    var p := 0;
    while p <= |list|
      invariant p <= |list| + 1
      invariant p <= |list| ==> Read(list, p, r)
      invariant forall q: nat | q < p && q <= |list| :: Fault(list, q) == []
      invariant Holds(list, p, spans)
    {
      ghost var here := p;
      if p == |list| || IsSeparator(list[p]) {
        var span;
        fault, span := CloseItem(list, p, r);
        if fault != [] {
          assert FirstFault(list, p) by { reveal FirstFault; }
          return;
        }
        HoldsEnd(list, p, r.start, spans) by { reveal Read; }
        spans := spans + [span];
        r := Reading(p + 1, p + 1, false, 0, 0);
        if p < |list| {
          assert Read(list, p + 1, r) by {
            reveal Read;
            assert list[p + 1..p + 1] == [];
          }
        }
      } else {
        var next;
        fault, next := ReadChar(list, p, r);
        if fault != [] {
          assert FirstFault(list, p) by { reveal FirstFault; }
          return;
        }
        HoldsInside(list, p, spans);
        r := next;
      }
      p := p + 1;
    }
    fault := [];
    assert !Refused(list);
  }

  // Whether a range holds `pos`, and whether a range holds it and the position before it.
  method Look(spans: seq<Span>, pos: nat) returns (named: bool, continued: bool)
    ensures named <==> exists span | span in spans :: span.first <= pos <= span.last
    ensures continued <==> exists span | span in spans :: span.first < pos <= span.last
  {
    named, continued := false, false;
    for i := 0 to |spans|
      invariant named <==> exists span | span in spans[..i] :: span.first <= pos <= span.last
      invariant continued <==> exists span | span in spans[..i] :: span.first < pos <= span.last
    {
      assert spans[..i + 1] == spans[..i] + [spans[i]];
      named := named || spans[i].first <= pos <= spans[i].last;
      continued := continued || spans[i].first < pos <= spans[i].last;
    }
    assert spans[..|spans|] == spans;
  }

  // The output for one line without its terminator.
  method CutLine(raw: CutCmdRaw, ghost list: string, spans: seq<Span>, delimiter: Bytes, line: Bytes)
    returns (output: Bytes)
    requires Holds(list, |list| + 1, spans)
    requires raw.outputDelimiter.Some? ==> delimiter == DelimiterBytes(raw.outputDelimiter.value)
    ensures output == Concat(Pieces(list, raw.complement, raw.outputDelimiter, line))
  {
    hide Holds, Named, BeginsRange;
    ghost var pieces := Pieces(list, raw.complement, raw.outputDelimiter, line);
    output := [];
    var any := false;
    var before := false;
    for i := 0 to |line|
      invariant any <==> exists pos | 1 <= pos <= i :: Selected(list, raw.complement, pos)
      invariant i > 0 ==> before == Named(list, i)
      invariant output == Concat(pieces[..i])
    {
      var named, continued := Look(spans, i + 1);
      SpansName(list, spans, i + 1);
      assert named == Named(list, i + 1) by { reveal Named; }
      var piece: Bytes := [];
      if named != raw.complement {
        var begins := if raw.complement then before else !continued;
        assert any ==> begins == BeginsRange(list, raw.complement, i + 1) by { reveal BeginsRange; }
        if raw.outputDelimiter.Some? && any && begins {
          piece := delimiter + [line[i]];
        } else {
          piece := [line[i]];
        }
        output := output + piece;
        any := true;
      }
      assert piece == pieces[i];
      assert pieces[..i + 1] == pieces[..i] + [piece];
      ConcatSnoc(pieces[..i], piece);
      before := named;
    }
    assert pieces[..|line|] == pieces;
  }

  // Cuts the data at the line terminator.
  method SplitLines(data: Bytes, end: RawByte) returns (lines: seq<Bytes>)
    ensures LinesOf(data, end, lines)
  {
    lines := [];
    var start := 0;
    for i := 0 to |data|
      invariant 0 <= start <= i
      invariant end !in data[start..i]
      invariant start > 0 ==> data[start - 1] == end
      invariant forall line | line in lines :: end !in line
      invariant Concat(Terminated(lines, end)) == data[..start]
    {
      assert data[start..i + 1] == data[start..i] + [data[i]];
      if data[i] == end {
        var line := data[start..i];
        assert Terminated(lines + [line], end) == Terminated(lines, end) + [line + [end]];
        ConcatSnoc(Terminated(lines, end), line + [end]);
        assert data[..i + 1] == data[..start] + (line + [end]);
        lines := lines + [line];
        start := i + 1;
        assert data[start..i + 1] == [];
      }
    }
    if start < |data| {
      var line := data[start..];
      assert line == data[start..|data|];
      assert data[|data| - 1] == data[start..|data|][|data| - 1 - start];
      assert Terminated(lines + [line], end) == Terminated(lines, end) + [line + [end]];
      ConcatSnoc(Terminated(lines, end), line + [end]);
      assert data + [end] == data[..start] + (line + [end]);
      lines := lines + [line];
    } else {
      assert data[..start] == data;
    }
  }

  // The output for the data of one input.
  method CutData(raw: CutCmdRaw, ghost list: string, spans: seq<Span>, delimiter: Bytes, data: Bytes)
    returns (output: Bytes)
    requires Holds(list, |list| + 1, spans)
    requires raw.outputDelimiter.Some? ==> delimiter == DelimiterBytes(raw.outputDelimiter.value)
    ensures CutOutput(raw, list, data, output)
  {
    hide Holds, Pieces;
    var end: RawByte := if raw.zero then '\0' else '\n';
    var lines := SplitLines(data, end);
    ghost var cut := Terminated(LineOutputs(raw, list, lines), end);
    output := [];
    for i := 0 to |lines|
      invariant output == Concat(cut[..i])
    {
      var line := CutLine(raw, list, spans, delimiter, lines[i]);
      assert cut[i] == line + [end];
      assert cut[..i + 1] == cut[..i] + [cut[i]];
      ConcatSnoc(cut[..i], cut[i]);
      output := output + (line + [end]);
    }
    assert cut[..|lines|] == cut;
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

  method Closing(inputs: seq<Input>, stdinFile: IOResult<StandardFile>, io: BenchIO.IO) returns (closing: Bytes)
    ensures closing == ClosingText(inputs, stdinFile)
  {
    closing := [];
    if Stdin in inputs && Closed(stdinFile) {
      var reason := io.GetCLocaleErrnoText(Errnos.EBADF);
      closing := ErrorMessage(Stdin, reason);
    }
  }

  method Render(
    raw: CutCmdRaw, ghost list: string, spans: seq<Span>, inputs: seq<Input>, results: seq<IOResult<Bytes>>,
    closing: Bytes, io: BenchIO.IO
  ) returns (report: Report)
    requires Holds(list, |list| + 1, spans) && |inputs| == |results|
    ensures RunReport(raw, list, inputs, results, closing, report)
  {
    hide Holds, CutOutput;
    var delimiter: Bytes := [];
    if raw.outputDelimiter.Some? {
      delimiter := DelimiterBytes(raw.outputDelimiter.value);
    }
    var parts: seq<Part> := [];
    var failed := false;
    for i := 0 to |inputs|
      invariant |parts| == 2 * i
      invariant forall j: nat | j < i ::
          parts[2 * j].Out? && CutOutput(raw, list, C.ReadResultData(results[j]), parts[2 * j].text) &&
          parts[2 * j + 1] == Diag(Diagnostic(inputs[j], results[j]))
      invariant failed <==> exists j | 0 <= j < i :: results[j].Err?
    {
      var output := CutData(raw, list, spans, delimiter, C.ReadResultData(results[i]));
      var message: Bytes := [];
      if results[i].Err? {
        failed := true;
        var reason := io.GetCLocaleErrnoText(C.IOErrorErrno(results[i].e));
        message := ErrorMessage(inputs[i], reason);
      }
      parts := parts + [Out(output), Diag(message)];
    }
    var exit := if closing != [] || failed then 1 else 0;
    report := Report(parts + [Diag(closing)], exit);
  }

  method Run(raw: CutCmdRaw, list: string, spans: seq<Span>, io: BenchIO.IO) returns (report: Report)
    requires Holds(list, |list| + 1, spans)
    modifies io.stdinRegion
    ensures var inputs := InputsOf(raw.operands);
            var stdinFile := C.ObservedStandardFileResultFields(
                               old(io.stdin()), old(io.stdout()), old(io.stderr()), old(io.trustedStreams()), StandardInput);
            exists results: seq<IOResult<Bytes>> ::
              InputsRead(inputs, old(io.fs()), old(io.trustedStreams()), old(io.stdin()), io.stdin(), results) &&
              RunReport(raw, list, inputs, results, ClosingText(inputs, stdinFile), report)
  {
    hide Holds, RunReport, InputsRead;
    var stdinFile := io.GetStandardFile(StandardInput);
    var inputs := InputsOf(raw.operands);
    var results := ReadAll(inputs, io);
    var closing := Closing(inputs, stdinFile, io);
    report := Render(raw, list, spans, inputs, results, closing, io);
  }

  method Prepare(raw: CutCmdRaw, io: BenchIO.IO) returns (report: Report)
    modifies io.stdinRegion
    ensures PreparedSpec(raw, io, report)
  {
    hide Refused, FirstFault, Fault, RunReport, InputsRead, HelpText, VersionText;
    if |raw.lists| > 1 {
      return Rejected(UsageText("only one list may be specified"), 1);
    }
    if raw.mode.ModeHelp? {
      return Printed(HelpText(), 0);
    }
    if raw.mode.ModeVersion? {
      return Printed(VersionText(), 0);
    }
    if raw.lists == [] {
      return Rejected(UsageText("you must specify a list of bytes, characters, or fields"), 1);
    }
    var fault, spans := ParseList(raw.lists[0]);
    if fault != [] {
      assert Refused(raw.lists[0]) by {
        reveal Refused, FirstFault;
      }
      return Rejected(fault, 1);
    }
    report := Run(raw, raw.lists[0], spans, io);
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

  method RunCore(raw: CutCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.stdinRegion, io.stdoutRegion, io.stderrRegion
    ensures PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  {
    var prepared := Prepare(raw, io);
    exit := Print(prepared, io);
    report := prepared;
  }
}
