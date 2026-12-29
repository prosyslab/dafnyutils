include "SeqSchema.dfy"
include "../../../core/CliText.dfy"
include "../../../core/Decimal.dfy"
include "../../../core/Emission.dfy"
include "../../../core/Sequences.dfy"
include "../../../core/StringEscaping.dfy"

module SeqSpec {
  import BenchIO
  import CliText
  import CliTypes
  import Decimal
  import Quote = StringEscaping
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened Emission
  import opened Sequences
  import opened SeqSchema

  function HelpText(): Bytes
  {
    "Usage: seq [OPTION]... LAST\n"
    + "  or:  seq [OPTION]... FIRST LAST\n"
    + "  or:  seq [OPTION]... FIRST INCREMENT LAST\n"
    + "Print numbers from FIRST to LAST, in steps of INCREMENT.\n"
    + "\n"
    + "Mandatory arguments to long options are mandatory for short options too.\n"
    + "  -f, --format=FORMAT\n"
    + "         use printf style floating-point FORMAT\n"
    + "  -s, --separator=STRING\n"
    + "         use STRING to separate numbers (default: \\n)\n"
    + "  -w, --equal-width\n"
    + "         equalize width by padding with leading zeroes\n"
    + "      --help\n"
    + "         display this help and exit\n"
    + "      --version\n"
    + "         output version information and exit\n"
    + "\n"
    + "If FIRST or INCREMENT is omitted, it defaults to 1.  That is, an\n"
    + "omitted INCREMENT defaults to 1 even when LAST is smaller than FIRST.\n"
    + "The sequence of numbers ends when the sum of the current number and\n"
    + "INCREMENT would become greater than LAST.\n"
    + "FIRST, INCREMENT, and LAST are interpreted as floating point values.\n"
    + "INCREMENT is usually positive if FIRST is smaller than LAST, and\n"
    + "INCREMENT is usually negative if FIRST is greater than LAST.\n"
    + "INCREMENT must not be 0; none of FIRST, INCREMENT and LAST may be NaN.\n"
    + "FORMAT must be suitable for printing one argument of type 'double';\n"
    + "it defaults to %.PRECf if FIRST, INCREMENT, and LAST are all fixed point\n"
    + "decimal numbers with maximum precision PREC, and to %g otherwise.\n"
    + "\n"
    + "Report bugs to: bug-coreutils@gnu.org\n"
    + "GNU coreutils home page: <https://www.gnu.org/software/coreutils/>\n"
    + "General help using GNU software: <https://www.gnu.org/gethelp/>\n"
    + "Report any translation bugs to <https://translationproject.org/team/>\n"
    + "Full documentation <https://www.gnu.org/software/coreutils/seq>\n"
    + "or available locally via: info '(coreutils) seq invocation'\n"
  }

  function VersionText(): Bytes
  {
    "seq (GNU coreutils) 9.10.13-2cf49\n"
    + "Copyright (C) 2026 Free Software Foundation, Inc.\n"
    + "License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.\n"
    + "This is free software: you are free to change and redistribute it.\n"
    + "There is NO WARRANTY, to the extent permitted by law.\n"
    + "\n"
    + "Written by Ulrich Drepper.\n"
  }

  const OnWriteError := OutputFailure("seq: write error", 1, AtExit)

  // The separator of the last -s. Without one it is a newline.
  function Separator(raw: SeqCmdRaw): Bytes
  {
    match raw.separator
    case None => "\n"
    case Some(text) => Utf8.Encode(text)
  }

  // An operand as GNU quote() prints it.
  function Quoted(text: string): Bytes
  {
    Quote.SpecLocaleQuoteBytes(Utf8.Encode(text))
  }

  function UsageText(line: Bytes): Bytes
  {
    "seq: " + line + "\n" + CliText.TryHelpText("seq")
  }

  function LeftOutText(operand: string): Bytes
  {
    CliText.NotSupportedText("seq", "operand " + Quoted(operand))
  }

  // An operand is what strtold reads in the C locale: white space, at most one sign and a number or a word.

  predicate IsBlank(c: char)
  {
    c == ' ' || '\t' <= c <= '\r'
  }

  predicate IsDigit(hex: bool, c: char)
  {
    '0' <= c <= '9' || (hex && ('a' <= c <= 'f' || 'A' <= c <= 'F'))
  }

  predicate AllDigits(hex: bool, text: string)
  {
    forall i | 0 <= i < |text| :: IsDigit(hex, text[i])
  }

  function Lower(c: char): char
  {
    if 'A' <= c <= 'Z' then (c as int - 'A' as int + 'a' as int) as char else c
  }

  // `text` is `word` in any mix of capital and small letters.
  predicate IsWord(text: string, word: string)
  {
    |text| == |word| && forall i | 0 <= i < |text| :: Lower(text[i]) == word[i]
  }

  // "nan", or "nan(...)" with letters, digits and underscores between the parentheses.
  predicate NanWord(text: string)
  {
    IsWord(text, "nan") ||
    (|text| >= 5 && IsWord(text[..4], "nan(") && text[|text| - 1] == ')' &&
     forall i | 4 <= i < |text| - 1 :: IsDigit(false, text[i]) || 'a' <= Lower(text[i]) <= 'z' || text[i] == '_')
  }

  predicate InfinityWord(text: string)
  {
    IsWord(text, "inf") || IsWord(text, "infinity")
  }

  datatype Exponent = NoExponent | Exponent(marker: char, sign: string, digits: string)
  datatype Numeral = Numeral(whole: string, point: bool, fraction: string, exponent: Exponent)

  function Spelled(n: Numeral): string
  {
    n.whole + (if n.point then "." + n.fraction else "") +
    (if n.exponent.NoExponent? then "" else [n.exponent.marker] + n.exponent.sign + n.exponent.digits)
  }

  // Digits with at most one point and at least one digit, then an optional exponent. A hexadecimal numeral has
  // hexadecimal digits and a binary exponent "p".
  predicate WellFormed(hex: bool, n: Numeral)
  {
    AllDigits(hex, n.whole) && AllDigits(hex, n.fraction) && (n.point || n.fraction == "") &&
    n.whole + n.fraction != "" &&
    (n.exponent.Exponent? ==>
       n.exponent.marker in (if hex then "pP" else "eE") && n.exponent.sign in ["", "+", "-"] &&
       n.exponent.digits != "" && AllDigits(false, n.exponent.digits))
  }

  ghost predicate Hexadecimal(text: string)
  {
    |text| > 2 && text[0] == '0' && Lower(text[1]) == 'x' &&
    exists n: Numeral :: WellFormed(true, n) && text[2..] == Spelled(n)
  }

  ghost predicate DecimalSpelling(text: string, n: Numeral)
  {
    WellFormed(false, n) && text == Spelled(n)
  }

  function DigitsValue(digits: string): int
  {
    if digits == "" then 0
    else 10 * DigitsValue(digits[..|digits| - 1]) + (digits[|digits| - 1] as int - '0' as int)
  }

  function ExponentValue(n: Numeral): int
  {
    if n.exponent.NoExponent? then 0
    else if n.exponent.sign == "-" then -DigitsValue(n.exponent.digits)
    else DigitsValue(n.exponent.digits)
  }

  function Pow10(n: nat): (power: nat)
    ensures power > 0
  {
    if n == 0 then 1 else 10 * Pow10(n - 1)
  }

  // GNU reads numbers as long double, whose decimal exponents end here.
  const ExponentLimit: int := 4932

  // A number. Its value is units / 10^decimals, and `decimals` digits after the point show it exactly.
  // `columns` is what GNU counts before the point when -w chooses a width: the sign, the integer digits as typed
  // (at least one) and the zeros that a positive exponent adds.
  datatype Number = Number(units: int, decimals: nat, columns: nat, negativeZero: bool)

  function NumberOf(negative: bool, n: Numeral): Number
  {
    var exponent := ExponentValue(n);
    var shift := exponent - |n.fraction|;
    var magnitude := DigitsValue(n.whole + n.fraction) * Pow10(if shift > 0 then shift else 0);
    Number(if negative then -magnitude else magnitude,
           if shift < 0 then -shift else 0,
           (if negative then 1 else 0) + (if |n.whole| > 1 then |n.whole| else 1) + (if exponent > 0 then exponent else 0),
           negative && magnitude == 0)
  }

  // What an operand stands for. LeftOut is a number that GNU accepts and this benchmark does not: infinity,
  // hexadecimal notation, or a decimal exponent beyond ExponentLimit.
  datatype Meaning = Finite(number: Number) | NotANumber | LeftOut | Malformed

  // `text` is white space, at most one sign and `body`.
  predicate Split(text: string, blanks: string, sign: string, body: string)
  {
    text == blanks + sign + body && (forall i | 0 <= i < |blanks| :: IsBlank(blanks[i])) && sign in ["", "+", "-"] &&
    (sign == "" && body != "" ==> !IsBlank(body[0]) && body[0] != '+' && body[0] != '-')
  }

  ghost predicate BodyMeans(negative: bool, body: string, meaning: Meaning)
  {
    if NanWord(body) then meaning == NotANumber
    else if InfinityWord(body) || Hexadecimal(body) then meaning == LeftOut
    else if exists n: Numeral :: DecimalSpelling(body, n) then
      exists n: Numeral :: DecimalSpelling(body, n) &&
                           meaning == if -ExponentLimit <= ExponentValue(n) <= ExponentLimit
                           then Finite(NumberOf(negative, n)) else LeftOut
    else meaning == Malformed
  }

  ghost predicate Means(text: string, meaning: Meaning)
  {
    exists blanks: string, sign: string, body: string ::
      Split(text, blanks, sign, body) && BodyMeans(sign == "-", body, meaning)
  }

  // The diagnostic with which GNU rejects an operand, or nothing. `isIncrement`: the operand is INCREMENT.
  function RejectionText(text: string, meaning: Meaning, isIncrement: bool): Bytes
  {
    match meaning
    case Malformed => UsageText("invalid floating point argument: " + Quoted(text))
    case NotANumber => UsageText("invalid 'not-a-number' argument: " + Quoted(text))
    case Finite(number) =>
      if isIncrement && number.units == 0 then UsageText("invalid Zero increment value: " + Quoted(text)) else []
    case LeftOut => []
  }

  // FIRST, INCREMENT and LAST. FIRST and INCREMENT are 1 when they are not given.
  datatype Bounds = Bounds(first: Number, increment: Number, last: Number)

  const One := Number(1, 0, 1, false)

  function BoundsOf(numbers: seq<Number>): Bounds
    requires 1 <= |numbers| <= 3
  {
    if |numbers| == 1 then Bounds(One, One, numbers[0])
    else if |numbers| == 2 then Bounds(numbers[0], One, numbers[1])
    else Bounds(numbers[0], numbers[1], numbers[2])
  }

  // Every number is printed with the decimals of FIRST or of INCREMENT, whichever has more.
  function Precision(b: Bounds): nat
  {
    if b.first.decimals > b.increment.decimals then b.first.decimals else b.increment.decimals
  }

  // Number i of the sequence, counted in units of 10^-Precision(b).
  function Term(b: Bounds, i: nat): int
  {
    b.first.units * Pow10(Precision(b) - b.first.decimals) +
    i * (b.increment.units * Pow10(Precision(b) - b.increment.decimals))
  }

  // Number i is not beyond LAST in the direction of the increment.
  predicate NotPast(b: Bounds, i: nat)
  {
    (Term(b, i) * Pow10(b.last.decimals) - b.last.units * Pow10(Precision(b))) * b.increment.units <= 0
  }

  // The sequence has `count` numbers.
  ghost predicate SequenceLength(b: Bounds, count: nat)
  {
    (forall i: nat | i < count :: NotPast(b, i)) && !NotPast(b, count)
  }

  function Zeros(count: int): Bytes
  {
    seq(if count > 0 then count else 0, _ => '0')
  }

  // units / 10^precision with `precision` digits after the point.
  function FixedText(units: int, precision: nat, negativeZero: bool): Bytes
  {
    var magnitude := if units < 0 then -units else units;
    var fraction := Utf8.Encode(Decimal.NatText(magnitude % Pow10(precision)));
    (if units < 0 || negativeZero then "-" else "") +
    Utf8.Encode(Decimal.NatText(magnitude / Pow10(precision))) +
    (if precision == 0 then "" else "." + Zeros(precision - |fraction|) + fraction)
  }

  // -w: zeros after the sign fill the number up to the width.
  function Padded(text: Bytes, width: nat): Bytes
  {
    if |text| >= width then text
    else if text != [] && text[0] == '-' then "-" + Zeros(width - |text|) + text[1..]
    else Zeros(width - |text|) + text
  }

  // The width of -w: what FIRST or LAST needs before the point, whichever is wider, then the point and the decimals.
  function EqualWidth(b: Bounds): nat
  {
    (if b.first.columns > b.last.columns then b.first.columns else b.last.columns) +
    (if Precision(b) > 0 then 1 + Precision(b) else 0)
  }

  // Only the first number can be -0.
  function TermText(b: Bounds, equalWidth: bool, i: nat): Bytes
  {
    var text := FixedText(Term(b, i), Precision(b), i == 0 && b.first.negativeZero);
    if equalWidth then Padded(text, EqualWidth(b)) else text
  }

  // The numbers in order. A newline follows the last one and the separator every other one.
  ghost predicate SequenceText(b: Bounds, equalWidth: bool, separator: Bytes, output: Bytes)
  {
    exists count: nat, pieces: seq<Bytes> ::
      SequenceLength(b, count) && |pieces| == count &&
      (forall i: nat | i < count ::
         pieces[i] == TermText(b, equalWidth, i) + if i + 1 == count then "\n" else separator) &&
      output == Concat(pieces)
  }

  function Rejection(operands: seq<string>, meanings: seq<Meaning>, i: nat): Bytes
    requires i < |operands| == |meanings|
  {
    RejectionText(operands[i], meanings[i], |operands| == 3 && i == 1)
  }

  // Operand i is the first one that GNU rejects.
  ghost predicate FirstRejected(operands: seq<string>, meanings: seq<Meaning>, i: nat)
    requires |operands| == |meanings|
  {
    i < |operands| && Rejection(operands, meanings, i) != [] &&
    forall j: nat | j < i :: Rejection(operands, meanings, j) == []
  }

  ghost predicate FirstLeftOut(meanings: seq<Meaning>, i: nat)
  {
    i < |meanings| && meanings[i].LeftOut? && forall j: nat | j < i :: !meanings[j].LeftOut?
  }

  // One to three operands. The run ends at the first operand that GNU rejects; if it rejects none, at the first
  // one that is left out; otherwise it prints the sequence.
  ghost predicate OperandsReported(raw: SeqCmdRaw, report: Report)
    requires 1 <= |raw.operands| <= 3
  {
    var operands := raw.operands;
    exists meanings: seq<Meaning> ::
      |meanings| == |operands| && (forall i | 0 <= i < |operands| :: Means(operands[i], meanings[i])) &&
      if exists i: nat :: FirstRejected(operands, meanings, i) then
        exists i: nat :: FirstRejected(operands, meanings, i) &&
                         report == Rejected(Rejection(operands, meanings, i), 1)
      else if exists i: nat :: FirstLeftOut(meanings, i) then
        exists i: nat :: FirstLeftOut(meanings, i) && report == Rejected(LeftOutText(operands[i]), 1)
      else
        exists numbers: seq<Number>, output: Bytes ::
          |numbers| == |operands| && (forall i | 0 <= i < |operands| :: meanings[i] == Finite(numbers[i])) &&
          SequenceText(BoundsOf(numbers), raw.equalWidth, Separator(raw), output) &&
          report == Printed(output, 0)
  }

  ghost predicate PreparedSpec(raw: SeqCmdRaw, report: Report)
  {
    match raw.mode
    case ModeHelp => report == Printed(HelpText(), 0)
    case ModeVersion => report == Printed(VersionText(), 0)
    case ModeRun =>
      if raw.operands == [] then report == Rejected(UsageText("missing operand"), 1)
      else if |raw.operands| > 3 then
        report == Rejected(UsageText("extra operand " + Quoted(raw.operands[3])), 1)
      else OperandsReported(raw, report)
  }

  twostate predicate Spec(raw: SeqCmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, report) && Emitted(io, report, OnWriteError, exit)
  }
}
