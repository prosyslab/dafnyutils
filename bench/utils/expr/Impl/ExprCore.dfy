include "../Spec/ExprSpec.dfy"
include "../Proof/ExprProof.dfy"

module ExprCore {
  import BenchIO
  import C = IOContract
  import Decimal
  import Utf8 = Utf8Semantics
  import Proof = ExprProof
  import opened BenchWorld
  import opened Emission
  import opened ExprSchema
  import opened ExprSpec

  // What reading a part gave. `outcome` is the meaning of the part if it was wanted, and else what is left of
  // the value "" after reading it.
  datatype Reading = Reading(end: int, broken: bool, outcome: Outcome)

  ghost function Expected(term: Term, wanted: bool): Outcome
  {
    if wanted then Meaning(term) else Skipped(term, Value([]))
  }

  method IsIntegerText(text: Bytes) returns (integer: bool)
    ensures integer == IsInteger(text)
  {
    var digits := Unsigned(text);
    if digits == [] {
      return false;
    }
    for i := 0 to |digits|
      invariant AllDigits(digits[..i])
    {
      if !('0' <= digits[i] <= '9') {
        return false;
      }
      assert digits[..i + 1] == digits[..i] + [digits[i]];
    }
    assert digits[..|digits|] == digits;
    return true;
  }

  method ReadDigits(digits: Bytes) returns (value: nat)
    requires AllDigits(digits)
    ensures value == DecimalValue(digits)
  {
    value := 0;
    for i := 0 to |digits|
      invariant AllDigits(digits[..i]) && value == DecimalValue(digits[..i])
    {
      assert digits[..i + 1][..i] == digits[..i];
      value := value * 10 + (digits[i] as int - '0' as int);
    }
    assert digits[..|digits|] == digits;
  }

  method ReadInteger(text: Bytes) returns (value: int)
    requires IsInteger(text)
    ensures value == IntegerValue(text)
  {
    var magnitude := ReadDigits(Unsigned(text));
    value := if text[0] == '-' then -(magnitude as int) else magnitude;
  }

  method NaturalText(value: nat) returns (text: Bytes)
    ensures text == Utf8.Encode(Decimal.NatText(value))
  {
    var digits: string := [];
    var rest: nat := value;
    while rest >= 10
      invariant Decimal.NatText(value) == Decimal.NatText(rest) + digits
      decreases rest
    {
      digits := ["0123456789"[rest % 10]] + digits;
      rest := rest / 10;
    }
    text := Utf8.Encode(["0123456789"[rest]] + digits);
  }

  method IntegerText(value: int) returns (text: Bytes)
    ensures text == Utf8.Encode(Decimal.IntText(value))
  {
    if value < 0 {
      var digits := NaturalText(-value);
      Proof.EncodeMinus(Decimal.NatText(-value));
      return "-" + digits;
    }
    text := NaturalText(value);
  }

  method IsNull(text: Bytes) returns (isNull: bool)
    ensures isNull == Null(text)
  {
    if text == [] {
      return true;
    }
    var digits := Unsigned(text);
    if digits == [] {
      return false;
    }
    for i := 0 to |digits|
      invariant forall j | 0 <= j < i :: digits[j] == '0'
    {
      if digits[i] != '0' {
        return false;
      }
    }
    return true;
  }

  method IsLess(a: Bytes, b: Bytes) returns (less: bool)
    ensures less == Less(a, b)
  {
    var n: nat := 0;
    while n < |a| && n < |b| && a[n] == b[n]
      invariant n <= |a| && n <= |b| && a[..n] == b[..n]
      decreases |a| - n
    {
      assert a[..n + 1] == a[..n] + [a[n]] && b[..n + 1] == b[..n] + [b[n]];
      n := n + 1;
    }
    less := if n < |a| && n < |b| then a[n] < b[n] else n == |a| && n < |b|;
    Proof.FirstDifference(a, b, n);
  }

  method Compare(operator: string, a: Bytes, b: Bytes) returns (holds: bool)
    ensures holds == Holds(operator, a, b)
  {
    var equal, less;
    var first := IsIntegerText(a);
    var second := IsIntegerText(b);
    if first && second {
      var left := ReadInteger(a);
      var right := ReadInteger(b);
      equal, less := left == right, left < right;
    } else {
      equal := a == b;
      less := IsLess(a, b);
    }
    holds :=
      if operator == "<" then less
      else if operator == "<=" then less || equal
      else if operator == "=" || operator == "==" then equal
      else if operator == "!=" then !equal
      else if operator == ">=" then !less
      else !less && !equal;
  }

  method Calculate(operator: string, a: Bytes, b: Bytes) returns (outcome: Outcome)
    ensures outcome == Arithmetic(operator, a, b)
  {
    var first := IsIntegerText(a);
    var second := IsIntegerText(b);
    if !first || !second {
      return Failed(NonIntegerText());
    }
    var left := ReadInteger(a);
    var right := ReadInteger(b);
    if (operator == "/" || operator == "%") && right == 0 {
      return Failed(DivisionByZeroText());
    }
    var result: int;
    if operator == "+" {
      result := left + right;
    } else if operator == "-" {
      result := left - right;
    } else if operator == "*" {
      result := left * right;
    } else if right == 0 {
      result := 0;
    } else {
      var quotient := Quotient(left, right);
      result := if operator == "/" then quotient else left - quotient * right;
    }
    var text := IntegerText(result);
    return Value(text);
  }

  method Find(text: Bytes, chars: Bytes) returns (place: nat)
    ensures place == Position(text, chars)
  {
    var members: set<RawByte> := {};
    for i := 0 to |chars|
      invariant forall c :: c in members <==> c in chars[..i]
    {
      assert chars[..i + 1] == chars[..i] + [chars[i]];
      members := members + {chars[i]};
    }
    assert chars[..|chars|] == chars;
    place := 0;
    for i := 0 to |text|
      invariant place == Position(text[..i], chars)
    {
      assert text[..i + 1][..i] == text[..i];
      if place == 0 && text[i] in members {
        place := i + 1;
      }
    }
    assert text[..|text|] == text;
  }

  method Cut(text: Bytes, place: Bytes, length: Bytes) returns (part: Bytes)
    ensures part == Substring(text, place, length)
  {
    var first := IsIntegerText(place);
    var second := IsIntegerText(length);
    if !first || !second {
      return [];
    }
    var start := ReadInteger(place);
    var count := ReadInteger(length);
    if !(1 <= start <= |text|) || !(0 < count) {
      return [];
    }
    var rest := text[start - 1..];
    part := if count < |rest| then rest[..count] else rest;
  }

  method Apply(operator: string, texts: seq<Bytes>) returns (outcome: Outcome)
    ensures outcome == Applied(operator, texts)
  {
    if operator == "length" && |texts| == 1 {
      var digits := NaturalText(|texts[0]|);
      return Value(digits);
    }
    if operator == "substr" && |texts| == 3 {
      var part := Cut(texts[0], texts[1], texts[2]);
      return Value(part);
    }
    if |texts| != 2 {
      return Unsupported;
    }
    var a, b := texts[0], texts[1];
    if operator == "index" {
      var place := Find(a, b);
      var digits := NaturalText(place);
      return Value(digits);
    }
    if operator == "|" || operator == "&" {
      var isNull := IsNull(b);
      return Value(if isNull then "0" else if operator == "|" then b else a);
    }
    if operator in Levels[2] {
      var holds := Compare(operator, a, b);
      return Value(if holds then "1" else "0");
    }
    if operator in Levels[3] + Levels[4] {
      outcome := Calculate(operator, a, b);
      return;
    }
    return Unsupported;
  }

  // The argument first and then one level after the other, so that only a right operand and the inside of an
  // argument take stack.
  method ReadLevel(tokens: seq<string>, level: nat, at: int, wanted: bool)
    returns (reading: Reading, ghost term: Term)
    requires level <= |Levels| && 0 <= at <= |tokens| && tokens != []
    ensures Reads(tokens, level, at, term, reading.end) && at <= reading.end <= |tokens|
    ensures reading.broken == Broken(term) && reading.outcome == Expected(term, wanted)
    decreases |tokens| - at, |Levels| - level, 2
  {
    reading, term := ReadArgument(tokens, at, wanted);
    var current: nat := |Levels|;
    while current > level
      invariant level <= current <= |Levels|
      invariant Reads(tokens, current, at, term, reading.end) && at <= reading.end <= |tokens|
      invariant reading.broken == Broken(term) && reading.outcome == Expected(term, wanted)
    {
      current := current - 1;
      if !reading.broken && reading.end < |tokens| && tokens[reading.end] in Levels[current] {
        reading, term := ReadSeries(tokens, current, at, wanted, reading, term);
      } else {
        assert Series(tokens, current, at, [term], [], [reading.end]);
        assert LeftAssociated([term], []) == term;
      }
    }
  }

  // "|" with a left side that is not null and "&" with a null one do not evaluate the right side.
  ghost predicate Shortcut(operator: string, left: Outcome)
  {
    left.Value? && ((operator == "|" && !Null(left.text)) || (operator == "&" && Null(left.text)))
  }

  method WantsRight(operator: string, wanted: bool, left: Outcome) returns (wantedRight: bool)
    ensures wantedRight == (wanted && left.Value? && !Shortcut(operator, left))
  {
    wantedRight := wanted && left.Value?;
    if wantedRight && (operator == "|" || operator == "&") {
      var isNull := IsNull(left.text);
      wantedRight := if operator == "|" then isNull else !isNull;
    }
  }

  // The value of an infix operator from what reading its two sides gave.
  method Combine(operator: string, wanted: bool, left: Outcome, right: Outcome, ghost before: Term,
                 ghost operand: Term)
    returns (outcome: Outcome)
    requires operator !in Keywords && !Broken(before)
    requires left == Expected(before, wanted)
    requires right == Expected(operand, wanted && left.Value? && !Shortcut(operator, left))
    ensures outcome == Expected(Operation(operator, [before, operand]), wanted)
  {
    Proof.SkippedComplete(before, Value([]));
    if !wanted {
      return right;
    }
    ghost var term := Operation(operator, [before, operand]);
    assert Meaning(term) == Joined(operator, left, operand);
    match left
    case Failed(_) =>
      outcome := left;
    case Unsupported =>
      Proof.SkippedOutcome(operand, left);
      outcome := if right.Failed? then right else left;
    case Value(text) =>
      var wantedRight := WantsRight(operator, wanted, left);
      if !wantedRight {
        var kept := if operator == "|" then left else Value("0");
        Proof.SkippedOutcome(operand, kept);
        outcome := if right.Failed? then right else kept;
      } else if right.Value? {
        outcome := Apply(operator, [text, right.text]);
      } else {
        outcome := right;
      }
  }

  method ReadSeries(tokens: seq<string>, level: nat, at: int, wanted: bool, first: Reading, ghost firstTerm: Term)
    returns (reading: Reading, ghost term: Term)
    requires level < |Levels| && 0 <= at <= |tokens| && tokens != []
    requires Reads(tokens, level + 1, at, firstTerm, first.end) && at <= first.end <= |tokens|
    requires first.broken == Broken(firstTerm) && first.outcome == Expected(firstTerm, wanted)
    ensures Reads(tokens, level, at, term, reading.end) && at <= reading.end <= |tokens|
    ensures reading.broken == Broken(term) && reading.outcome == Expected(term, wanted)
    decreases |tokens| - at, |Levels| - level, 1
  {
    term := firstTerm;
    var end, broken, outcome := first.end, first.broken, first.outcome;
    ghost var operands: seq<Term> := [term];
    ghost var operators: seq<string> := [];
    ghost var ends: seq<int> := [end];
    while !broken && end < |tokens| && tokens[end] in Levels[level]
      invariant at <= end <= |tokens|
      invariant Proof.Started(tokens, level, at, operands, operators, ends) && ends[|operators|] == end
      invariant broken == Broken(operands[|operators|]) && broken == Broken(term)
      invariant term == LeftAssociated(operands, operators)
      invariant outcome == Expected(term, wanted)
      decreases |tokens| - end
    {
      var operator := tokens[end];
      Proof.OperatorIsNotKeyword(operator, level);
      var wantedRight := WantsRight(operator, wanted, outcome);
      var right, operand := ReadLevel(tokens, level + 1, end + 1, wantedRight);
      outcome := Combine(operator, wanted, outcome, right.outcome, term, operand);
      Proof.Extended(tokens, level, at, operands, operators, ends, operand, right.end);
      term := Operation(operator, [term, operand]);
      operands, operators := operands + [operand], operators + [operator];
      end, broken := right.end, right.broken;
      ends := ends + [end];
    }
    assert Series(tokens, level, at, operands, operators, ends);
    reading := Reading(end, broken, outcome);
  }

  // A syntax error before anything was read for this argument.
  method Stop(end: int, line: Bytes) returns (reading: Reading, ghost term: Term)
    ensures reading == Reading(end, true, Failed(line)) && term == SyntaxError([], line)
    ensures Broken(term) && Meaning(term) == Failed(line) && Skipped(term, Value([])) == Failed(line)
  {
    reading, term := Reading(end, true, Failed(line)), SyntaxError([], line);
    assert Evaluated([]) == Texts([]);
  }

  // A syntax error after a part that was read completely: a failure of that part comes first.
  method StopAfter(end: int, line: Bytes, wanted: bool, outcome: Outcome, ghost read: Term)
    returns (reading: Reading, ghost term: Term)
    requires outcome == Expected(read, wanted) && !Broken(read)
    ensures term == SyntaxError([read], line) && Broken(term)
    ensures reading.end == end && reading.broken && reading.outcome == Expected(term, wanted)
  {
    term := SyntaxError([read], line);
    assert Evaluated([]) == Texts([]) && [read][..0] == [] && [read][0] == read;
    assert wanted && outcome.Value? ==> Evaluated([read]) == Texts([outcome.text]);
    assert wanted && outcome.Failed? ==> Evaluated([read]) == Stopped(outcome);
    assert wanted && outcome.Unsupported? ==> Evaluated([read]) == Stopped(outcome);
    Proof.SkippedComplete(read, Value([]));
    reading := Reading(end, true, if wanted && outcome.Failed? then outcome else Failed(line));
  }

  method Append(values: Values, outcome: Outcome, ghost terms: seq<Term>, ghost argument: Term)
    returns (appended: Values)
    requires values == Evaluated(terms)
    requires outcome == Expected(argument, values.Texts?)
    ensures appended == Evaluated(terms + [argument])
  {
    assert (terms + [argument])[..|terms|] == terms;
    match values
    case Texts(texts) =>
      appended := if outcome.Value? then Texts(texts + [outcome.text]) else Stopped(outcome);
    case Stopped(stopped) =>
      appended := values;
      if stopped.Unsupported? {
        Proof.SkippedOutcome(argument, stopped);
        if outcome.Failed? {
          appended := Stopped(outcome);
        }
      }
  }

  method ReadArgument(tokens: seq<string>, at: int, wanted: bool) returns (reading: Reading, ghost term: Term)
    requires 0 <= at <= |tokens| && tokens != []
    ensures Argument(tokens, at, term, reading.end) && at <= reading.end <= |tokens|
    ensures reading.broken == Broken(term) && reading.outcome == Expected(term, wanted)
    decreases |tokens| - at, 0, 1
  {
    if at == |tokens| {
      reading, term := Stop(at, MissingArgumentText(tokens[at - 1]));
      return;
    }
    var token := tokens[at];
    if token == "+" {
      if at + 1 == |tokens| {
        reading, term := Stop(|tokens|, MissingArgumentText(token));
        return;
      }
      var text := Utf8.Encode(tokens[at + 1]);
      return Reading(at + 2, false, Value(if wanted then text else [])), Word(text);
    }
    if token in Keywords {
      reading, term := ReadKeyword(tokens, at, wanted);
      return;
    }
    if token == "(" {
      var inner, read := ReadLevel(tokens, 0, at + 1, wanted);
      var close := inner.end;
      if inner.broken {
        reading, term := Reading(|tokens|, true, inner.outcome), read;
      } else if close < |tokens| && tokens[close] == ")" {
        reading, term := Reading(close + 1, false, inner.outcome), read;
      } else {
        var line := if close < |tokens| then MissingCloseInsteadText(tokens[close])
        else MissingCloseAfterText(tokens[|tokens| - 1]);
        reading, term := StopAfter(|tokens|, line, wanted, inner.outcome, read);
      }
      assert Parenthesized(tokens, read, close, term, reading.end);
      return;
    }
    if token == ")" {
      reading, term := Stop(|tokens|, UnexpectedCloseText());
      return;
    }
    var text := Utf8.Encode(token);
    return Reading(at + 1, false, Value(if wanted then text else [])), Word(text);
  }

  method ReadKeyword(tokens: seq<string>, at: int, wanted: bool) returns (reading: Reading, ghost term: Term)
    requires 0 <= at < |tokens| && tokens[at] in Keywords && tokens[at] != "+" && tokens[at] != "("
    ensures Argument(tokens, at, term, reading.end) && at <= reading.end <= |tokens|
    ensures reading.broken == Broken(term) && reading.outcome == Expected(term, wanted)
    decreases |tokens| - at, 0, 0
  {
    var token := tokens[at];
    var count := Keywords[token];
    var end, broken := at + 1, false;
    var values := Texts([]);
    var last := Value([]);
    ghost var arguments: seq<Term> := [];
    ghost var ends: seq<int> := [];
    var read := 0;
    while read < count && !broken
      invariant 0 <= read <= count && |arguments| == |ends| == read
      invariant at + 1 <= end <= |tokens| && (read == 0 ==> end == at + 1 && !broken)
      invariant read > 0 ==> end == ends[read - 1] && broken == Broken(arguments[read - 1])
      invariant read > 0 ==> Argument(tokens, at + 1, arguments[0], ends[0])
      invariant forall i {:trigger arguments[i]} | 0 < i < read ::
                  !Broken(arguments[i - 1]) && at + 1 <= ends[i - 1] <= |tokens| &&
                  Argument(tokens, ends[i - 1], arguments[i], ends[i])
      invariant wanted ==> values == Evaluated(arguments)
      invariant !wanted && read > 0 ==> last == Skipped(arguments[read - 1], Value([]))
      decreases count - read
    {
      var next, argument := ReadArgument(tokens, end, wanted && values.Texts?);
      if wanted {
        values := Append(values, next.outcome, arguments, argument);
      } else {
        last := next.outcome;
      }
      assert (arguments + [argument])[..read] == arguments;
      arguments := arguments + [argument];
      end, broken := next.end, next.broken;
      ends := ends + [end];
      read := read + 1;
    }
    term := Operation(token, arguments);
    assert KeywordArguments(tokens, at + 1, count, arguments, ends);
    var outcome := last;
    if wanted {
      match values
      case Texts(texts) =>
        outcome := Apply(token, texts);
      case Stopped(stopped) =>
        outcome := stopped;
    }
    reading := Reading(end, broken, outcome);
  }

  method Prepare(raw: ExprCmdRaw) returns (report: Report)
    ensures PreparedSpec(raw, report)
  {
    var arguments := raw.arguments;
    if |arguments| == 1 && Abbreviates(arguments[0], "--help") {
      return Printed(HelpText(), 0);
    }
    if |arguments| == 1 && Abbreviates(arguments[0], "--version") {
      return Printed(VersionText(), 0);
    }
    var tokens := if arguments != [] && arguments[0] == "--" then arguments[1..] else arguments;
    if tokens == [] {
      return Rejected(MissingOperandText(), 2);
    }
    var reading, term := ReadLevel(tokens, 0, 0, true);
    if reading.outcome.Failed? {
      report := Rejected(reading.outcome.line, 2);
    } else if reading.end < |tokens| {
      report := Rejected(UnexpectedArgumentText(tokens[reading.end]), 2);
    } else if reading.outcome.Unsupported? {
      report := Rejected(RegexText(), 2);
    } else {
      var isNull := IsNull(reading.outcome.text);
      report := Report([Out(reading.outcome.text + "\n")], if isNull then 1 else 0);
    }
    assert Concludes(tokens, term, reading.end, report);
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

  method RunCore(raw: ExprCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.stdoutRegion, io.stderrRegion
    ensures PreparedSpec(raw, report) && Emitted(io, report, OnWriteError, exit)
  {
    var prepared := Prepare(raw);
    exit := Print(prepared, io);
    report := prepared;
  }
}
