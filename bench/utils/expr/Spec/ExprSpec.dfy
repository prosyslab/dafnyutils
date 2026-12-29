include "ExprSchema.dfy"
include "../../../core/CliText.dfy"
include "../../../core/Decimal.dfy"
include "../../../core/Emission.dfy"
include "../../../core/StringEscaping.dfy"

module ExprSpec {
  import BenchIO
  import CliText
  import Decimal
  import StringEscaping
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened Emission
  import opened ExprSchema

  function HelpText(): Bytes
  {
    "Usage: expr EXPRESSION\n"
    + "  or:  expr OPTION\n"
    + "\n"
    + "      --help\n"
    + "         display this help and exit\n"
    + "      --version\n"
    + "         output version information and exit\n"
    + "\n"
    + "Print the value of EXPRESSION to standard output.  A blank line below\n"
    + "separates increasing precedence groups.  EXPRESSION may be:\n"
    + "\n"
    + "  ARG1 | ARG2       ARG1 if it is neither null nor 0, otherwise ARG2\n"
    + "\n"
    + "  ARG1 & ARG2       ARG1 if neither argument is null or 0, otherwise 0\n"
    + "\n"
    + "  ARG1 < ARG2       ARG1 is less than ARG2\n"
    + "  ARG1 <= ARG2      ARG1 is less than or equal to ARG2\n"
    + "  ARG1 = ARG2       ARG1 is equal to ARG2\n"
    + "  ARG1 != ARG2      ARG1 is unequal to ARG2\n"
    + "  ARG1 >= ARG2      ARG1 is greater than or equal to ARG2\n"
    + "  ARG1 > ARG2       ARG1 is greater than ARG2\n"
    + "\n"
    + "  ARG1 + ARG2       arithmetic sum of ARG1 and ARG2\n"
    + "  ARG1 - ARG2       arithmetic difference of ARG1 and ARG2\n"
    + "\n"
    + "  ARG1 * ARG2       arithmetic product of ARG1 and ARG2\n"
    + "  ARG1 / ARG2       arithmetic quotient of ARG1 divided by ARG2\n"
    + "  ARG1 % ARG2       arithmetic remainder of ARG1 divided by ARG2\n"
    + "\n"
    + "  STRING : REGEXP   anchored pattern match of REGEXP in STRING\n"
    + "\n"
    + "  match STRING REGEXP        same as STRING : REGEXP\n"
    + "  substr STRING POS LENGTH   substring of STRING, POS counted from 1\n"
    + "  index STRING CHARS         index in STRING where any CHARS is found, or 0\n"
    + "  length STRING              length of STRING\n"
    + "  + TOKEN                    interpret TOKEN as a string, even if it is a\n"
    + "                               keyword like 'match' or an operator like '/'\n"
    + "\n"
    + "  ( EXPRESSION )             value of EXPRESSION\n"
    + "\n"
    + "Beware that many operators need to be escaped or quoted for shells.\n"
    + "Comparisons are arithmetic if both ARGs are numbers, else lexicographical.\n"
    + "Pattern matches return the string matched between \\( and \\) or null; if\n"
    + "\\( and \\) are not used, they return the number of characters matched or 0.\n"
    + "\n"
    + "Exit status is 0 if EXPRESSION is neither null nor 0, 1 if EXPRESSION is null\n"
    + "or 0, 2 if EXPRESSION is syntactically invalid, and 3 if an error occurred.\n"
    + "\n"
    + "Report bugs to: bug-coreutils@gnu.org\n"
    + "GNU coreutils home page: <https://www.gnu.org/software/coreutils/>\n"
    + "General help using GNU software: <https://www.gnu.org/gethelp/>\n"
    + "Report any translation bugs to <https://translationproject.org/team/>\n"
    + "Full documentation <https://www.gnu.org/software/coreutils/expr>\n"
    + "or available locally via: info '(coreutils) expr invocation'\n"
  }

  function VersionText(): Bytes
  {
    "expr (GNU coreutils) 9.10.13-2cf49\n"
    + "Copyright (C) 2026 Free Software Foundation, Inc.\n"
    + "License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.\n"
    + "This is free software: you are free to change and redistribute it.\n"
    + "There is NO WARRANTY, to the extent permitted by law.\n"
    + "\n"
    + "Written by Mike Parker, James Youngman, and Paul Eggert.\n"
  }

  const OnWriteError := OutputFailure("expr: write error", 3, AtExit)

  function Quoted(token: string): Bytes
  {
    StringEscaping.SpecLocaleQuoteBytes(Utf8.Encode(token))
  }

  function MissingOperandText(): Bytes
  {
    "expr: missing operand\n" + CliText.TryHelpText("expr")
  }

  function MissingArgumentText(previous: string): Bytes
  {
    "expr: syntax error: missing argument after " + Quoted(previous) + "\n"
  }

  function UnexpectedArgumentText(token: string): Bytes
  {
    "expr: syntax error: unexpected argument " + Quoted(token) + "\n"
  }

  function UnexpectedCloseText(): Bytes
  {
    "expr: syntax error: unexpected ')'\n"
  }

  function MissingCloseAfterText(last: string): Bytes
  {
    "expr: syntax error: expecting ')' after " + Quoted(last) + "\n"
  }

  function MissingCloseInsteadText(token: string): Bytes
  {
    "expr: syntax error: expecting ')' instead of " + Quoted(token) + "\n"
  }

  function NonIntegerText(): Bytes
  {
    "expr: non-integer argument\n"
  }

  function DivisionByZeroText(): Bytes
  {
    "expr: division by zero\n"
  }

  // ":" and "match" need regular expressions, which the benchmark leaves out.
  function RegexText(): Bytes
  {
    CliText.NotSupportedText("expr", "regular expression matching")
  }

  // What the tokens of an expression say.
  datatype Term =
    | Word(text: Bytes)                                // a token that stands for itself
    | Operation(operator: string, operands: seq<Term>) // an infix operator, or a keyword with its arguments
    | SyntaxError(read: seq<Term>, line: Bytes)        // what was read completely, and the line for what follows

  // The infix operators, from the loosest level to the tightest.
  const Levels: seq<set<string>> :=
    [{"|"}, {"&"}, {"<", "<=", "=", "==", "!=", ">=", ">"}, {"+", "-"}, {"*", "/", "%"}, {":"}]

  // The number of arguments of each keyword.
  const Keywords: map<string, nat> := map["length" := 1, "match" := 2, "index" := 2, "substr" := 3]

  // Reading stopped at a syntax error. It is then the last part of the term.
  predicate Broken(term: Term)
  {
    term.SyntaxError? || (term.Operation? && term.operands != [] && Broken(term.operands[|term.operands| - 1]))
  }

  // tokens[at..end] is read as `term`, an expression of the infix level `level`. Level |Levels| is a single
  // argument. After a syntax error nothing more is read, and `end` is |tokens|.
  ghost predicate Reads(tokens: seq<string>, level: nat, at: int, term: Term, end: int)
    requires level <= |Levels|
    decreases |tokens| - at, |Levels| - level, 2
  {
    0 <= at <= |tokens| &&
    if level == |Levels| then Argument(tokens, at, term, end)
    else
      exists operands: seq<Term>, operators: seq<string>, ends: seq<int> ::
        Series(tokens, level, at, operands, operators, ends) &&
        term == LeftAssociated(operands, operators) && end == ends[|ends| - 1]
  }

  // The operands of one level, joined by its operators, as far as they go.
  ghost predicate Series(tokens: seq<string>, level: nat, at: int, operands: seq<Term>, operators: seq<string>,
                         ends: seq<int>)
    requires level < |Levels| && 0 <= at <= |tokens|
    decreases |tokens| - at, |Levels| - level, 1
  {
    |operands| == |ends| == |operators| + 1 &&
    Reads(tokens, level + 1, at, operands[0], ends[0]) &&
    (forall i | 0 <= i < |operators| ::
       !Broken(operands[i]) && at <= ends[i] < |tokens| && operators[i] == tokens[ends[i]] &&
       operators[i] in Levels[level] && Reads(tokens, level + 1, ends[i] + 1, operands[i + 1], ends[i + 1])) &&
    var last := |operators|;
    (Broken(operands[last]) || !(0 <= ends[last] < |tokens| && tokens[ends[last]] in Levels[level]))
  }

  function LeftAssociated(operands: seq<Term>, operators: seq<string>): Term
    requires |operands| == |operators| + 1
  {
    if operators == [] then operands[0]
    else
      var before := LeftAssociated(operands[..|operands| - 1], operators[..|operators| - 1]);
      Operation(operators[|operators| - 1], [before, operands[|operands| - 1]])
  }

  // A keyword with its arguments, "+ TOKEN", an expression in parentheses, or a token.
  ghost predicate Argument(tokens: seq<string>, at: int, term: Term, end: int)
    requires 0 <= at <= |tokens|
    decreases |tokens| - at, 0, 1
  {
    if at == |tokens| then
      at > 0 && term == SyntaxError([], MissingArgumentText(tokens[at - 1])) && end == |tokens|
    else
      var token := tokens[at];
      if token == "+" then
        if at + 1 == |tokens| then term == SyntaxError([], MissingArgumentText(token)) && end == |tokens|
        else term == Word(Utf8.Encode(tokens[at + 1])) && end == at + 2
      else if token in Keywords then
        exists arguments: seq<Term>, ends: seq<int> ::
          KeywordArguments(tokens, at + 1, Keywords[token], arguments, ends) &&
          term == Operation(token, arguments) && end == ends[|ends| - 1]
      else if token == "(" then
        exists inner: Term, close: int :: Reads(tokens, 0, at + 1, inner, close) && Parenthesized(tokens, inner, close, term, end)
      else if token == ")" then term == SyntaxError([], UnexpectedCloseText()) && end == |tokens|
      else term == Word(Utf8.Encode(token)) && end == at + 1
  }

  // The `count` arguments of a keyword, one after the other. Nothing follows a broken one.
  ghost predicate KeywordArguments(tokens: seq<string>, at: int, count: nat, arguments: seq<Term>, ends: seq<int>)
    requires 0 <= at <= |tokens|
    decreases |tokens| - at, 1, 0
  {
    1 <= |arguments| == |ends| <= count &&
    Argument(tokens, at, arguments[0], ends[0]) &&
    (forall i {:trigger arguments[i]} | 0 < i < |arguments| ::
       !Broken(arguments[i - 1]) && at <= ends[i - 1] <= |tokens| &&
       Argument(tokens, ends[i - 1], arguments[i], ends[i])) &&
    (|arguments| == count || Broken(arguments[|arguments| - 1]))
  }

  // What "(" and the expression after it give. A ")" must follow the expression.
  ghost predicate Parenthesized(tokens: seq<string>, inner: Term, close: int, term: Term, end: int)
  {
    if Broken(inner) then term == inner && end == |tokens|
    else if 0 <= close < |tokens| && tokens[close] == ")" then term == inner && end == close + 1
    else
      end == |tokens| && tokens != [] &&
      term == SyntaxError([inner], if 0 <= close < |tokens| then MissingCloseInsteadText(tokens[close])
                          else MissingCloseAfterText(tokens[|tokens| - 1]))
  }

  // The value of a term, or what ends the run.
  datatype Outcome = Value(text: Bytes) | Failed(line: Bytes) | Unsupported

  datatype Values = Texts(texts: seq<Bytes>) | Stopped(outcome: Outcome)

  // The parts of a term are evaluated from the left.
  ghost function Meaning(term: Term): Outcome
    decreases term, 0
  {
    match term
    case Word(text) => Value(text)
    case SyntaxError(read, line) =>
      var before := Evaluated(read);
      if before.Stopped? && before.outcome.Failed? then before.outcome else Failed(line)
    case Operation(operator, operands) =>
      if operator !in Keywords && |operands| == 2 then Joined(operator, Meaning(operands[0]), operands[1])
      else
        match Evaluated(operands)
        case Texts(texts) => Applied(operator, texts)
        case Stopped(outcome) => outcome
  }

  ghost function Evaluated(terms: seq<Term>): Values
    decreases terms
  {
    if terms == [] then Texts([])
    else
      var last := terms[|terms| - 1];
      match Evaluated(terms[..|terms| - 1])
      case Texts(texts) =>
        (match Meaning(last)
         case Value(text) => Texts(texts + [text])
         case Failed(line) => Stopped(Failed(line))
         case Unsupported => Stopped(Unsupported))
      case Stopped(outcome) => Stopped(if outcome.Unsupported? then Skipped(last, outcome) else outcome)
  }

  // An infix operator with the outcome of its left side. "|" and "&" may leave the right side unevaluated.
  ghost function Joined(operator: string, left: Outcome, right: Term): Outcome
    decreases right, 1
  {
    match left
    case Failed(_) => left
    case Unsupported => Skipped(right, left)
    case Value(text) =>
      if operator == "|" && !Null(text) then Skipped(right, left)
      else if operator == "&" && Null(text) then Skipped(right, Value("0"))
      else
        var other := Meaning(right);
        if other.Value? then Applied(operator, [text, other.text]) else other
  }

  // A part that is read without being evaluated: only a syntax error in it counts.
  function Skipped(term: Term, outcome: Outcome): Outcome
  {
    match term
    case Word(_) => outcome
    case Operation(_, operands) => if operands == [] then outcome else Skipped(operands[|operands| - 1], outcome)
    case SyntaxError(_, line) => Failed(line)
  }

  // What an operator gives for the texts of its operands. "|" gets here with a null left text and "&" with
  // one that is not null.
  ghost function Applied(operator: string, texts: seq<Bytes>): Outcome
  {
    if operator == "length" && |texts| == 1 then Value(Utf8.Encode(Decimal.NatText(|texts[0]|)))
    else if operator == "substr" && |texts| == 3 then Value(Substring(texts[0], texts[1], texts[2]))
    else if |texts| != 2 then Unsupported
    else
      var a, b := texts[0], texts[1];
      if operator == "index" then Value(Utf8.Encode(Decimal.NatText(Position(a, b))))
      else if operator == "|" then Value(if Null(b) then "0" else b)
      else if operator == "&" then Value(if Null(b) then "0" else a)
      else if operator in Levels[2] then Value(if Holds(operator, a, b) then "1" else "0")
      else if operator in Levels[3] + Levels[4] then Arithmetic(operator, a, b)
      else Unsupported
  }

  predicate AllDigits(text: Bytes)
  {
    forall i | 0 <= i < |text| :: '0' <= text[i] <= '9'
  }

  function Unsigned(text: Bytes): Bytes
  {
    if text != [] && text[0] == '-' then text[1..] else text
  }

  // Digits, with an optional "-" before them.
  predicate IsInteger(text: Bytes)
  {
    Unsigned(text) != [] && AllDigits(Unsigned(text))
  }

  function DecimalValue(digits: Bytes): nat
    requires AllDigits(digits)
  {
    if digits == [] then 0
    else DecimalValue(digits[..|digits| - 1]) * 10 + (digits[|digits| - 1] as int - '0' as int)
  }

  function IntegerValue(text: Bytes): int
    requires IsInteger(text)
  {
    if text[0] == '-' then -(DecimalValue(Unsigned(text)) as int) else DecimalValue(text)
  }

  // The empty text, and zero in every spelling.
  predicate Null(text: Bytes)
  {
    text == [] || (Unsigned(text) != [] && forall i | 0 <= i < |Unsigned(text)| :: Unsigned(text)[i] == '0')
  }

  // The order of the C locale: by bytes, and a prefix comes first.
  ghost predicate Less(a: Bytes, b: Bytes)
  {
    (exists n: nat :: n < |a| && n < |b| && a[..n] == b[..n] && a[n] < b[n]) ||
    (|a| < |b| && a == b[..|a|])
  }

  // Two integers compare as numbers, all other texts as bytes.
  ghost predicate Holds(operator: string, a: Bytes, b: Bytes)
  {
    var numbers := IsInteger(a) && IsInteger(b);
    var equal := if numbers then IntegerValue(a) == IntegerValue(b) else a == b;
    var less := if numbers then IntegerValue(a) < IntegerValue(b) else Less(a, b);
    if operator == "<" then less
    else if operator == "<=" then less || equal
    else if operator == "=" || operator == "==" then equal
    else if operator == "!=" then !equal
    else if operator == ">=" then !less
    else !less && !equal
  }

  // Division rounds toward zero.
  function Quotient(a: int, b: int): int
    requires b != 0
  {
    var magnitude := (if a < 0 then -a else a) / (if b < 0 then -b else b);
    if (a < 0) != (b < 0) then -magnitude else magnitude
  }

  // Integers have any size.
  function Arithmetic(operator: string, a: Bytes, b: Bytes): Outcome
  {
    if !IsInteger(a) || !IsInteger(b) then Failed(NonIntegerText())
    else
      var left, right := IntegerValue(a), IntegerValue(b);
      if (operator == "/" || operator == "%") && right == 0 then Failed(DivisionByZeroText())
      else
        var result :=
          if operator == "+" then left + right
          else if operator == "-" then left - right
          else if operator == "*" then left * right
          else if right == 0 then 0
          else if operator == "/" then Quotient(left, right)
          else left - Quotient(left, right) * right;
        Value(Utf8.Encode(Decimal.IntText(result)))
  }

  // The place of the first byte of `text` that is one of `chars`, counted from 1, or 0.
  function Position(text: Bytes, chars: Bytes): nat
  {
    if text == [] then 0
    else
      var before := Position(text[..|text| - 1], chars);
      if before == 0 && text[|text| - 1] in chars then |text| else before
  }

  // Places count from 1. A place or a length that is not a positive integer gives the empty text.
  function Substring(text: Bytes, place: Bytes, length: Bytes): Bytes
  {
    if IsInteger(place) && IsInteger(length) && 1 <= IntegerValue(place) <= |text| && 0 < IntegerValue(length) then
      var rest := text[IntegerValue(place) - 1..];
      if IntegerValue(length) < |rest| then rest[..IntegerValue(length)] else rest
    else []
  }

  // The whole command line must be one expression. Its value is printed, and a null value gives status 1.
  ghost predicate Concludes(tokens: seq<string>, term: Term, end: int, report: Report)
  {
    var outcome := Meaning(term);
    if outcome.Failed? then report == Rejected(outcome.line, 2)
    else if 0 <= end < |tokens| then report == Rejected(UnexpectedArgumentText(tokens[end]), 2)
    else if outcome.Unsupported? then report == Rejected(RegexText(), 2)
    else report == Report([Out(outcome.text + "\n")], if Null(outcome.text) then 1 else 0)
  }

  // A shortened long option, as getopt_long accepts it.
  predicate Abbreviates(argument: string, option: string)
  {
    2 < |argument| <= |option| && argument == option[..|argument|]
  }

  // "--help" and "--version" count only as the whole command line. A first "--" is dropped.
  ghost predicate PreparedSpec(raw: ExprCmdRaw, report: Report)
  {
    var arguments := raw.arguments;
    if |arguments| == 1 && Abbreviates(arguments[0], "--help") then report == Printed(HelpText(), 0)
    else if |arguments| == 1 && Abbreviates(arguments[0], "--version") then report == Printed(VersionText(), 0)
    else
      var tokens := if arguments != [] && arguments[0] == "--" then arguments[1..] else arguments;
      if tokens == [] then report == Rejected(MissingOperandText(), 2)
      else exists term: Term, end: int :: Reads(tokens, 0, 0, term, end) && Concludes(tokens, term, end, report)
  }

  twostate predicate Spec(raw: ExprCmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, report) && Emitted(io, report, OnWriteError, exit)
  }
}
