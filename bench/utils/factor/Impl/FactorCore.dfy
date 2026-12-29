include "../Proof/FactorProof.dfy"

module FactorCore {
  import BenchIO
  import C = IOContract
  import Decimal
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened Emission
  import opened Sequences
  import opened FactorSchema
  import opened FactorSpec
  import opened FactorProof

  method DigitsOf(value: nat) returns (text: Bytes)
    ensures text == NumberText(value)
  {
    var rest: nat := value;
    var digits: string := [];
    while rest >= 10
      invariant Decimal.NatText(value) == Decimal.NatText(rest) + digits
      invariant forall i | 0 <= i < |digits| :: '0' <= digits[i] <= '9'
    {
      LastDigit(rest);
      digits := [DigitChar(rest % 10)] + digits;
      rest := rest / 10;
    }
    LastDigit(rest);
    digits := [DigitChar(rest)] + digits;
    AsciiBytes(digits);
    text := digits;
  }

  method ValueOf(digits: Bytes) returns (value: nat)
    requires AllDigits(digits)
    ensures value == DigitsValue(digits)
  {
    value := 0;
    for i := 0 to |digits|
      invariant AllDigits(digits[..i])
      invariant value == DigitsValue(digits[..i])
    {
      assert digits[..i + 1][..i] == digits[..i];
      value := 10 * value + (digits[i] as int - '0' as int);
    }
    assert digits[..|digits|] == digits;
  }

  // The number of bytes at the start of `text` that are digits.
  method DigitRun(text: Bytes) returns (end: nat)
    ensures end <= |text| && AllDigits(text[..end])
    ensures end == |text| || !('0' <= text[end] <= '9')
  {
    end := 0;
    while end < |text| && '0' <= text[end] <= '9'
      invariant end <= |text| && AllDigits(text[..end])
    {
      end := end + 1;
    }
  }

  method DropSpaces(text: Bytes) returns (kept: Bytes)
    ensures kept == WithoutSpaces(text)
  {
    kept := [];
    for i := 0 to |text|
      invariant kept == WithoutSpaces(text[..i])
    {
      assert text[..i + 1][..i] == text[..i];
      if !IsSpace(text[i]) {
        kept := kept + [text[i]];
      }
    }
    assert text[..|text|] == text;
  }

  method ReadNumber(text: Bytes) returns (reading: Reading)
    ensures reading == ReadingOf(text)
  {
    var end := DigitRun(text);
    var value := ValueOf(text[..end]);
    if end == |text| && text != [] {
      assert text[..end] == text;
      return Number(value);
    }
    assert text != [] ==> !AllDigits(text);
    if value >= TwoTo128 {
      assert HugeStart(text);
      var digits := DropSpaces(text);
      var run := DigitRun(digits);
      if run == |digits| {
        assert digits[..run] == digits;
        var huge := ValueOf(digits);
        return Number(huge);
      }
      return Number(0);
    }
    SmallStart(text, end);
    return Invalid;
  }

  // Trial division: 2 first, then the odd numbers.
  method PrimeFactors(n: nat) returns (factors: seq<nat>)
    ensures Factorization(n, factors)
  {
    hide *;
    factors := [];
    if n == 0 {
      assert Factorization(n, factors) by {
        reveal Factorization;
      }
      return;
    }
    var remaining: nat := n;
    var divisor: nat := 2;
    TrialStart(n);
    while divisor * divisor <= remaining
      invariant Trial(n, factors, remaining, divisor)
      invariant divisor >= 2
      decreases remaining, remaining - divisor
    {
      assert divisor <= remaining by {
        assert divisor * 2 <= divisor * divisor;
      }
      if remaining % divisor == 0 {
        assert Divides(divisor, remaining) by {
          reveal Divides;
        }
        TrialDivide(n, factors, remaining, divisor);
        factors := factors + [divisor];
        remaining := remaining / divisor;
      } else {
        assert !Divides(divisor, remaining) by {
          reveal Divides;
        }
        TrialSkip(n, factors, remaining, divisor);
        divisor := if divisor == 2 then 3 else divisor + 2;
      }
    }
    TrialEnd(n, factors, remaining, divisor);
    if remaining > 1 {
      factors := factors + [remaining];
    }
  }

  method PlainFactors(factors: seq<nat>) returns (text: Bytes)
    ensures FactorsText(factors, false, text)
  {
    text := [];
    ghost var pieces: seq<Bytes> := [];
    for i := 0 to |factors|
      invariant |pieces| == i
      invariant forall k | 0 <= k < i :: pieces[k] == " " + NumberText(factors[k])
      invariant text == Concat(pieces)
    {
      var number := DigitsOf(factors[i]);
      ConcatAppend(pieces, " " + number);
      pieces := pieces + [" " + number];
      text := text + (" " + number);
    }
  }

  // -h: one power for each run of equal factors.
  method PowerFactors(factors: seq<nat>) returns (text: Bytes)
    requires Ascending(factors)
    ensures FactorsText(factors, true, text)
  {
    text := [];
    ghost var primes: seq<nat> := [];
    ghost var pieces: seq<Bytes> := [];
    var from := 0;
    RunStart(factors);
    while from < |factors|
      invariant 0 <= from <= |factors| && Runs(factors, from, primes)
      invariant |pieces| == |primes|
      invariant forall k | 0 <= k < |primes| :: pieces[k] == " " + PowerText(primes[k], multiset(factors)[primes[k]])
      invariant text == Concat(pieces)
      decreases |factors| - from
    {
      var prime := factors[from];
      var to := from + 1;
      while to < |factors| && factors[to] == prime
        invariant from < to <= |factors|
        invariant forall i | from <= i < to :: factors[i] == prime
      {
        to := to + 1;
      }
      RunStep(factors, from, to, primes);
      var piece := DigitsOf(prime);
      if to - from != 1 {
        var exponent := DigitsOf(to - from);
        piece := piece + "^" + exponent;
      }
      assert piece == PowerText(prime, multiset(factors)[prime]);
      ConcatAppend(pieces, " " + piece);
      pieces := pieces + [" " + piece];
      primes := primes + [prime];
      text := text + (" " + piece);
      from := to;
    }
    RunEnd(factors, primes);
  }

  method NumberLine(n: nat, exponents: bool) returns (line: Bytes)
    ensures FactorLine(n, exponents, line)
  {
    var factors := PrimeFactors(n);
    var text;
    if exponents {
      text := PowerFactors(factors);
    } else {
      text := PlainFactors(factors);
    }
    var number := DigitsOf(n);
    line := number + ":" + text + "\n";
  }

  method FactorText(text: Bytes, exponents: bool) returns (output: Bytes, diagnostic: Bytes)
    ensures Answered(text, exponents, output, diagnostic)
  {
    var start := 0;
    while start < |text| && text[start] == ' '
      invariant 0 <= start <= |text|
      invariant forall i | 0 <= i < start :: text[i] == ' '
    {
      start := start + 1;
    }
    var rest := text[start..];
    assert SpacesSkipped(text, rest);
    var reading := ReadNumber(WithoutPlus(rest));
    match reading
    case Number(n) =>
      output := NumberLine(n, exponents);
      diagnostic := [];
    case Invalid =>
      output := [];
      diagnostic := InvalidText(text);
  }

  method FactorAll(texts: seq<Bytes>, exponents: bool, readError: Bytes) returns (report: Report)
    ensures Factored(texts, exponents, readError, report)
  {
    hide *;
    var output: Bytes, errors: Bytes := [], [];
    ghost var outputs: seq<Bytes>, diagnostics: seq<Bytes> := [], [];
    assert Concat(outputs) == [] && Concat(diagnostics) == [] by {
      reveal Concat;
    }
    for i := 0 to |texts|
      invariant |outputs| == i && |diagnostics| == i
      invariant output == Concat(outputs) && errors == Concat(diagnostics)
      invariant forall k | 0 <= k < i :: Answered(texts[k], exponents, outputs[k], diagnostics[k])
    {
      var line, diagnostic := FactorText(texts[i], exponents);
      ConcatAppend(outputs, line);
      ConcatAppend(diagnostics, diagnostic);
      outputs, diagnostics := outputs + [line], diagnostics + [diagnostic];
      output, errors := output + line, errors + diagnostic;
    }
    errors := errors + readError;
    report := Report([Diag(errors), Out(output)], if errors == [] then 0 else 1);
    reveal Factored;
  }

  // The words of standard input as GNU passes them on.
  method SplitInput(data: Bytes) returns (texts: seq<Bytes>)
    ensures InputTexts(data, texts)
  {
    texts := [];
    ghost var words: seq<Bytes> := [];
    ghost var gaps: seq<Bytes> := [];
    ghost var joined: seq<Bytes> := [];
    var from := 0;
    while true
      invariant 0 <= from <= |data|
      invariant |gaps| == |words| && |joined| == |words| && |texts| == |words|
      invariant forall k | 0 <= k < |words| :: joined[k] == gaps[k] + words[k]
      invariant data[..from] == Concat(joined)
      invariant forall k, c | 0 <= k < |gaps| && c in gaps[k] :: IsDelimiter(c)
      invariant forall k | 0 < k < |words| :: gaps[k] != []
      invariant forall k | 0 <= k < |words| :: words[k] != [] && forall c | c in words[k] :: !IsDelimiter(c)
      invariant forall k | 0 <= k < |words| :: CString(words[k], texts[k])
      invariant words != [] && from < |data| ==> IsDelimiter(data[from])
      decreases |data| - from
    {
      var start := from;
      while start < |data| && IsDelimiter(data[start])
        invariant from <= start <= |data|
        invariant forall k | from <= k < start :: IsDelimiter(data[k])
      {
        start := start + 1;
      }
      var gap := data[from..start];
      assert forall c | c in gap :: IsDelimiter(c);
      if start == |data| {
        assert data == data[..from] + gap;
        gaps := gaps + [gap];
        assert data == Concat(joined) + gaps[|words|];
        assert Words(data, words);
        return;
      }
      var end := start;
      while end < |data| && !IsDelimiter(data[end])
        invariant start <= end <= |data|
        invariant forall k | start <= k < end :: !IsDelimiter(data[k])
      {
        end := end + 1;
      }
      var word := data[start..end];
      assert forall c | c in word :: !IsDelimiter(c);
      var cut := 0;
      while cut < |word| && word[cut] != '\0'
        invariant 0 <= cut <= |word|
        invariant '\0' !in word[..cut]
      {
        assert word[..cut + 1] == word[..cut] + [word[cut]];
        cut := cut + 1;
      }
      assert CString(word, word[..cut]);
      assert data[..end] == data[..from] + (gap + word);
      ConcatAppend(joined, gap + word);
      joined := joined + [gap + word];
      gaps := gaps + [gap];
      words := words + [word];
      texts := texts + [word[..cut]];
      from := end;
    }
  }

  method Prepare(raw: FactorCmdRaw, io: BenchIO.IO) returns (report: Report)
    modifies io.stdinRegion
    ensures PreparedSpec(raw, io, report)
  {
    hide *;
    reveal PreparedSpec, ReadErrorText, ErrorReason, C.ResultErrno;
    match raw.mode
    case ModeHelp => return Printed(HelpText(), 0);
    case ModeVersion => return Printed(VersionText(), 0);
    case ModeRun =>
      if raw.operands != [] {
        var texts := OperandTexts(raw.operands);
        report := FactorAll(texts, raw.exponents, []);
      } else {
        var read := io.ReadStdin();
        var texts := SplitInput(C.ReadResultData(read));
        var readError: Bytes := [];
        if read.Err? {
          var reason := io.GetCLocaleErrnoText(C.ResultErrno(read));
          readError := "factor: error reading input: " + Utf8.Encode(reason) + "\n";
        }
        report := FactorAll(texts, raw.exponents, readError);
      }
  }

  // The candidate's writes: standard output, then everything for standard error.
  method Print(report: Report, io: BenchIO.IO) returns (exit: int)
    modifies io.stdoutRegion, io.stderrRegion
    ensures Emitted(io, report, OnWriteError, exit)
  {
    var output := Output(report.parts);
    var committed: nat, outErr, reason := 0, 0, "";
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
    assert StdoutWritten(old(io.stdout()), old(io.trustedStreams()), io.stdout(), output, committed, outErr);
    assert StderrWritten(old(io.stderr()), old(io.trustedStreams()), io.stderr(),
                         ErrorOutput(report.parts, OnWriteError, committed, outErr, C.CLocaleErrnoTextResult(outErr)), errCommitted, errErr);
  }

  method RunCore(raw: FactorCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.stdinRegion, io.stdoutRegion, io.stderrRegion
    ensures PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  {
    var prepared := Prepare(raw, io);
    exit := Print(prepared, io);
    report := prepared;
  }
}
