include "../Proof/SeqProof.dfy"

module SeqCore {
  import BenchIO
  import C = IOContract
  import Decimal
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened Emission
  import opened Sequences
  import opened SeqSchema
  import opened SeqSpec
  import opened SeqProof

  method ScanDigits(text: string, hex: bool, from: nat) returns (end: nat)
    requires from <= |text|
    ensures MaximalRun(text, hex, from, end)
  {
    end := from;
    while end < |text| && IsDigit(hex, text[end])
      invariant from <= end <= |text|
      invariant forall i | from <= i < end :: IsDigit(hex, text[i])
    {
      end := end + 1;
    }
  }

  // The numeral that `text` spells, if it spells one.
  method ScanNumeral(text: string, hex: bool) returns (found: bool, n: Numeral)
    ensures found ==> WellFormed(hex, n) && Spelled(n) == text
    ensures !found ==> forall m: Numeral :: WellFormed(hex, m) ==> Spelled(m) != text
  {
    var whole := ScanDigits(text, hex, 0);
    var point := whole < |text| && text[whole] == '.';
    var mantissa, fraction := whole, "";
    if point {
      mantissa := ScanDigits(text, hex, whole + 1);
      fraction := text[whole + 1..mantissa];
    }
    var markers := if hex then "pP" else "eE";
    var exponent, end := NoExponent, mantissa;
    var sign, digits, after := "", 0, 0;
    if mantissa < |text| && text[mantissa] in markers {
      digits := mantissa + 1;
      if digits < |text| && (text[digits] == '+' || text[digits] == '-') {
        sign := [text[digits]];
        digits := digits + 1;
      }
      after := ScanDigits(text, false, digits);
      if digits < after {
        exponent := Exponent(text[mantissa], sign, text[digits..after]);
        end := after;
      }
    }
    n := Numeral(text[..whole], point, fraction, exponent);
    found := end == |text| && text[..whole] + fraction != "";
    if found {
      assert text[..mantissa] == text[..whole] + if point then "." + fraction else "";
      assert text == text[..mantissa] + text[mantissa..];
      if exponent.Exponent? {
        assert text[mantissa..] == [text[mantissa]] + sign + text[digits..after];
      }
    } else {
      forall m: Numeral | WellFormed(hex, m) && Spelled(m) == text
        ensures false
      {
        SpellingParts(hex, m, text);
        RunUnique(text, hex, 0, whole, |m.whole|);
        if m.point {
          RunUnique(text, hex, whole + 1, mantissa, |m.whole| + 1 + |m.fraction|);
        }
        assert fraction == m.fraction;
        if m.exponent.Exponent? {
          assert text[mantissa] in markers;
          assert digits == mantissa + 1 + |m.exponent.sign|;
          RunUnique(text, false, digits, after, |text|);
        }
      }
    }
  }

  method ValueOf(digits: string) returns (value: int)
    ensures value == DigitsValue(digits)
  {
    value := 0;
    for i := 0 to |digits|
      invariant value == DigitsValue(digits[..i])
    {
      assert digits[..i + 1][..i] == digits[..i];
      value := 10 * value + (digits[i] as int - '0' as int);
    }
    assert digits[..|digits|] == digits;
  }

  method Power(n: nat) returns (power: nat)
    ensures power == Pow10(n)
  {
    power := 1;
    for i := 0 to n
      invariant power == Pow10(i)
    {
      power := 10 * power;
    }
  }

  method ReadNumber(negative: bool, n: Numeral) returns (meaning: Meaning)
    ensures meaning == if -ExponentLimit <= ExponentValue(n) <= ExponentLimit
                       then Finite(NumberOf(negative, n)) else LeftOut
  {
    var exponent := 0;
    if n.exponent.Exponent? {
      var value := ValueOf(n.exponent.digits);
      exponent := if n.exponent.sign == "-" then -value else value;
    }
    if !(-ExponentLimit <= exponent <= ExponentLimit) {
      return LeftOut;
    }
    var shift := exponent - |n.fraction|;
    var mantissa := ValueOf(n.whole + n.fraction);
    var scale := Power(if shift > 0 then shift else 0);
    var magnitude := mantissa * scale;
    meaning := Finite(Number(
                        if negative then -magnitude else magnitude,
                        if shift < 0 then -shift else 0,
                        (if negative then 1 else 0) + (if |n.whole| > 1 then |n.whole| else 1) +
                        (if exponent > 0 then exponent else 0),
                        negative && magnitude == 0));
  }

  method ReadBody(negative: bool, body: string) returns (meaning: Meaning)
    ensures BodyMeans(negative, body, meaning)
  {
    if NanWord(body) {
      return NotANumber;
    }
    if InfinityWord(body) {
      return LeftOut;
    }
    if |body| > 2 && body[0] == '0' && Lower(body[1]) == 'x' {
      var hexadecimal, _ := ScanNumeral(body[2..], true);
      if hexadecimal {
        return LeftOut;
      }
    }
    var found, n := ScanNumeral(body, false);
    if !found {
      return Malformed;
    }
    assert DecimalSpelling(body, n);
    meaning := ReadNumber(negative, n);
  }

  method ReadOperand(text: string) returns (meaning: Meaning)
    ensures Means(text, meaning)
  {
    var start := 0;
    while start < |text| && IsBlank(text[start])
      invariant 0 <= start <= |text|
      invariant forall i | 0 <= i < start :: IsBlank(text[i])
    {
      start := start + 1;
    }
    var sign := if start < |text| && (text[start] == '+' || text[start] == '-') then [text[start]] else "";
    var body := text[start + |sign|..];
    assert text == text[..start] + sign + body;
    assert Split(text, text[..start], sign, body);
    meaning := ReadBody(sign == "-", body);
  }

  // Decimal.NatText as bytes, without the recursion and the encoder.
  method Digits(value: nat) returns (text: Bytes)
    ensures text == Decimal.NatText(value) && text == Utf8.Encode(Decimal.NatText(value))
  {
    var rest: nat := value;
    text := [];
    while rest >= 10
      invariant Decimal.NatText(value) == Decimal.NatText(rest) + text
      invariant forall i | 0 <= i < |text| :: '0' <= text[i] <= '9'
    {
      LastDigit(rest);
      text := [DigitChar(rest % 10)] + text;
      rest := rest / 10;
    }
    LastDigit(rest);
    text := [DigitChar(rest)] + text;
    AsciiBytes(text);
  }

  method RenderUnits(units: int, precision: nat, scale: nat, negativeZero: bool) returns (text: Bytes)
    requires scale == Pow10(precision)
    ensures text == FixedText(units, precision, negativeZero)
  {
    hide *;
    reveal FixedText;
    var magnitude := if units < 0 then -units else units;
    var sign: Bytes := if units < 0 || negativeZero then "-" else "";
    QuotientNonnegative(magnitude, scale);
    var whole := magnitude;
    if precision != 0 {
      whole := magnitude / scale;
    } else {
      assert scale == 1 by {
        reveal Pow10;
      }
    }
    var wholeText := Digits(whole);
    text := sign + wholeText;
    if precision != 0 {
      var fraction := Digits(magnitude % scale);
      text := text + "." + Zeros(precision - |fraction|) + fraction;
    }
  }

  method PrintSequence(b: Bounds, equalWidth: bool, separator: Bytes) returns (output: Bytes)
    requires b.increment.units != 0
    ensures SequenceText(b, equalWidth, separator, output)
  {
    var precision := Precision(b);
    var scale := Power(precision);
    var firstScale := Power(precision - b.first.decimals);
    var stepScale := Power(precision - b.increment.decimals);
    var lastScale := Power(b.last.decimals);
    var increment := b.increment.units;
    var bound := b.last.units * scale;
    var width := EqualWidth(b);
    var term := b.first.units * firstScale;
    var count: nat := 0;
    var more := (term * lastScale - bound) * increment <= 0;
    assert 0 * (increment * stepScale) == 0;
    output := [];
    ghost var pieces: seq<Bytes> := [];
    while more
      invariant term == Term(b, count)
      invariant more == NotPast(b, count)
      invariant forall i: nat | i < count :: NotPast(b, i)
      invariant |pieces| == count && output == Concat(pieces)
      invariant forall i: nat | i < count ::
                  pieces[i] == TermText(b, equalWidth, i) + if i + 1 == count && !more then "\n" else separator
      decreases if more then 1 - (term * lastScale - bound) * increment else 0
    {
      var text := RenderUnits(term, precision, scale, count == 0 && b.first.negativeZero);
      if equalWidth {
        text := Padded(text, width);
      }
      assert text == TermText(b, equalWidth, count);
      TermNext(b, count);
      Progress(term, increment, stepScale, lastScale, bound);
      term := term + increment * stepScale;
      var next := (term * lastScale - bound) * increment <= 0;
      var piece := text + if next then separator else "\n";
      assert (pieces + [piece])[..|pieces|] == pieces;
      pieces := pieces + [piece];
      output := output + piece;
      count := count + 1;
      more := next;
    }
    assert SequenceLength(b, count);
  }

  method ReportOperands(raw: SeqCmdRaw) returns (report: Report)
    requires 1 <= |raw.operands| <= 3
    ensures OperandsReported(raw, report)
  {
    hide *;
    reveal OperandsReported, FirstRejected, FirstLeftOut, Rejection, RejectionText, UsageText, BoundsOf, One;
    var operands := raw.operands;
    var meanings: seq<Meaning> := [];
    for i := 0 to |operands|
      invariant |meanings| == i
      invariant forall j | 0 <= j < i :: Means(operands[j], meanings[j])
    {
      var meaning := ReadOperand(operands[i]);
      meanings := meanings + [meaning];
    }
    for i := 0 to |operands|
      invariant forall j: nat | j < i :: Rejection(operands, meanings, j) == []
    {
      var text := Rejection(operands, meanings, i);
      if text != [] {
        assert FirstRejected(operands, meanings, i);
        return Rejected(text, 1);
      }
    }
    for i := 0 to |operands|
      invariant forall j: nat | j < i :: !meanings[j].LeftOut?
    {
      if meanings[i].LeftOut? {
        assert FirstLeftOut(meanings, i);
        return Rejected(LeftOutText(operands[i]), 1);
      }
    }
    forall i | 0 <= i < |operands|
      ensures meanings[i].Finite?
    {
      assert Rejection(operands, meanings, i) == [] && !meanings[i].LeftOut?;
    }
    var numbers := seq(|operands|, i requires 0 <= i < |operands| && meanings[i].Finite? => meanings[i].number);
    var bounds := BoundsOf(numbers);
    assert bounds.increment.units != 0 by {
      if |operands| == 3 {
        assert Rejection(operands, meanings, 1) == [];
      }
    }
    var output := PrintSequence(bounds, raw.equalWidth, Separator(raw));
    report := Printed(output, 0);
  }

  method Prepare(raw: SeqCmdRaw) returns (report: Report)
    ensures PreparedSpec(raw, report)
  {
    hide HelpText, VersionText, OperandsReported;
    match raw.mode
    case ModeHelp => report := Printed(HelpText(), 0);
    case ModeVersion => report := Printed(VersionText(), 0);
    case ModeRun =>
      if |raw.operands| == 0 {
        report := Rejected(UsageText("missing operand"), 1);
      } else if |raw.operands| > 3 {
        report := Rejected(UsageText("extra operand " + Quoted(raw.operands[3])), 1);
      } else {
        report := ReportOperands(raw);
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

  method RunCore(raw: SeqCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.stdoutRegion, io.stderrRegion
    ensures PreparedSpec(raw, report) && Emitted(io, report, OnWriteError, exit)
  {
    var prepared := Prepare(raw);
    exit := Print(prepared, io);
    report := prepared;
  }
}
