include "FactorSchema.dfy"
include "../../../core/Decimal.dfy"
include "../../../core/Emission.dfy"
include "../../../core/Sequences.dfy"
include "../../../core/StringEscaping.dfy"

module FactorSpec {
  import BenchIO
  import C = IOContract
  import Decimal
  import Quote = StringEscaping
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened Emission
  import opened Sequences
  import opened FactorSchema

  function HelpText(): Bytes
  {
    "Usage: factor [OPTION] [NUMBER]...\n"
    + "Print the prime factors of each specified integer NUMBER.  If none\n"
    + "are specified on the command line, read them from standard input.\n"
    + "\n"
    + "  -h, --exponents\n"
    + "         print repeated factors in form p^e unless e is 1\n"
    + "      --help\n"
    + "         display this help and exit\n"
    + "      --version\n"
    + "         output version information and exit\n"
    + "\n"
    + "Report bugs to: bug-coreutils@gnu.org\n"
    + "GNU coreutils home page: <https://www.gnu.org/software/coreutils/>\n"
    + "General help using GNU software: <https://www.gnu.org/gethelp/>\n"
    + "Report any translation bugs to <https://translationproject.org/team/>\n"
    + "Full documentation <https://www.gnu.org/software/coreutils/factor>\n"
    + "or available locally via: info '(coreutils) factor invocation'\n"
  }

  function VersionText(): Bytes
  {
    "factor (GNU coreutils) 9.10.13-2cf49\n"
    + "Copyright (C) 2026 Free Software Foundation, Inc.\n"
    + "License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.\n"
    + "This is free software: you are free to change and redistribute it.\n"
    + "There is NO WARRANTY, to the extent permitted by law.\n"
    + "\n"
    + "Written by Paul Rubin, Torbjorn Granlund, and Niels Moller.\n"
  }

  const OnWriteError := OutputFailure("factor: write error", 1, AtExit)

  // The texts to factor are the operands. Without operands they are the words of standard input, which newlines,
  // tabs and spaces separate. GNU passes a word on as a C string, so it ends at its first NUL.

  predicate IsDelimiter(c: char)
  {
    c == '\n' || c == '\t' || c == ' '
  }

  // `words` are the longest runs of other characters in `data`, in order. Delimiters stand between them.
  ghost predicate Words(data: Bytes, words: seq<Bytes>)
  {
    exists gaps: seq<Bytes>, joined: seq<Bytes> ::
      |gaps| == |words| + 1 && |joined| == |words| &&
      (forall i, c | 0 <= i < |gaps| && c in gaps[i] :: IsDelimiter(c)) &&
      (forall i | 0 < i < |words| :: gaps[i] != []) &&
      (forall i | 0 <= i < |words| :: words[i] != [] && forall c | c in words[i] :: !IsDelimiter(c)) &&
      (forall i | 0 <= i < |words| :: joined[i] == gaps[i] + words[i]) &&
      data == Concat(joined) + gaps[|words|]
  }

  predicate CString(word: Bytes, text: Bytes)
  {
    text <= word && '\0' !in text && (text == word || word[|text|] == '\0')
  }

  ghost predicate InputTexts(data: Bytes, texts: seq<Bytes>)
  {
    exists words: seq<Bytes> ::
      Words(data, words) && |texts| == |words| && forall i | 0 <= i < |words| :: CString(words[i], texts[i])
  }

  function OperandTexts(operands: seq<string>): seq<Bytes>
  {
    seq(|operands|, i requires 0 <= i < |operands| => Utf8.Encode(operands[i]))
  }

  // A text is read as spaces, at most one "+" and a number.

  // `rest` is `text` without its leading spaces.
  predicate SpacesSkipped(text: Bytes, rest: Bytes)
  {
    exists n: nat | n <= |text| ::
      rest == text[n..] && (forall i | 0 <= i < n :: text[i] == ' ') && (rest == [] || rest[0] != ' ')
  }

  function WithoutPlus(text: Bytes): Bytes
  {
    if text != [] && text[0] == '+' then text[1..] else text
  }

  predicate AllDigits(text: Bytes)
  {
    forall i | 0 <= i < |text| :: '0' <= text[i] <= '9'
  }

  function DigitsValue(digits: Bytes): nat
    requires AllDigits(digits)
  {
    if digits == [] then 0
    else 10 * DigitsValue(digits[..|digits| - 1]) + (digits[|digits| - 1] as int - '0' as int)
  }

  // GNU reads a number itself while its value is below 2^128. From there on the GMP library reads the whole text:
  // it skips white space, and it reads 0 if another character is not a digit.
  const TwoTo128: nat := 340282366920938463463374607431768211456

  // The text starts with digits whose value is 2^128 or more.
  ghost predicate HugeStart(text: Bytes)
  {
    exists n: nat | n <= |text| :: AllDigits(text[..n]) && DigitsValue(text[..n]) >= TwoTo128
  }

  // The white space of the C locale.
  predicate IsSpace(c: char)
  {
    c == ' ' || '\t' <= c <= '\r'
  }

  function WithoutSpaces(text: Bytes): Bytes
  {
    if text == [] then []
    else
      var last := text[|text| - 1];
      WithoutSpaces(text[..|text| - 1]) + if IsSpace(last) then [] else [last]
  }

  datatype Reading = Number(value: nat) | Invalid

  // What GNU reads after the spaces and the "+".
  ghost function ReadingOf(text: Bytes): Reading
  {
    if text != [] && AllDigits(text) then Number(DigitsValue(text))
    else if HugeStart(text) then
      var digits := WithoutSpaces(text);
      Number(if AllDigits(digits) then DigitsValue(digits) else 0)
    else Invalid
  }

  // The prime factors of a number. 0 has none, and neither has 1.

  predicate Divides(d: nat, n: nat)
    requires d > 0
  {
    n % d == 0
  }

  ghost predicate Prime(p: nat)
  {
    p >= 2 && forall d: nat {:trigger Divides(d, p)} | 2 <= d < p :: !Divides(d, p)
  }

  function Product(values: seq<nat>): nat
  {
    if values == [] then 1 else Product(values[..|values| - 1]) * values[|values| - 1]
  }

  predicate Ascending(values: seq<nat>)
  {
    forall i, j | 0 <= i < j < |values| :: values[i] <= values[j]
  }

  ghost predicate Factorization(n: nat, factors: seq<nat>)
  {
    if n == 0 then factors == []
    else Product(factors) == n && Ascending(factors) && forall p | p in factors :: Prime(p)
  }

  function NumberText(value: nat): Bytes
  {
    Utf8.Encode(Decimal.NatText(value))
  }

  // "p", or "p^e" if the exponent e is not 1.
  function PowerText(prime: nat, exponent: nat): Bytes
  {
    if exponent == 1 then NumberText(prime) else NumberText(prime) + "^" + NumberText(exponent)
  }

  // Each factor after a space. With -h each prime appears once, with the number of times that it is a factor.
  ghost predicate FactorsText(factors: seq<nat>, exponents: bool, text: Bytes)
  {
    if !exponents then
      exists pieces: seq<Bytes> ::
        |pieces| == |factors| && (forall i | 0 <= i < |factors| :: pieces[i] == " " + NumberText(factors[i])) &&
        text == Concat(pieces)
    else
      exists primes: seq<nat>, pieces: seq<Bytes> ::
        (forall i, j | 0 <= i < j < |primes| :: primes[i] < primes[j]) &&
        (forall p: nat :: p in primes <==> p in factors) &&
        |pieces| == |primes| &&
        (forall i | 0 <= i < |primes| :: pieces[i] == " " + PowerText(primes[i], multiset(factors)[primes[i]])) &&
        text == Concat(pieces)
  }

  // The number, a colon, the factors and a newline.
  ghost predicate FactorLine(n: nat, exponents: bool, line: Bytes)
  {
    exists factors: seq<nat>, text: Bytes ::
      Factorization(n, factors) && FactorsText(factors, exponents, text) && line == NumberText(n) + ":" + text + "\n"
  }

  function InvalidText(text: Bytes): Bytes
  {
    "factor: " + Quote.SpecLocaleQuoteBytes(text) + " is not a valid positive integer\n"
  }

  // One text gives a line on standard output, or a diagnostic.
  ghost predicate Answered(text: Bytes, exponents: bool, output: Bytes, diagnostic: Bytes)
  {
    exists rest: Bytes ::
      SpacesSkipped(text, rest) &&
      match ReadingOf(WithoutPlus(rest))
      case Number(n) => diagnostic == [] && FactorLine(n, exponents, output)
      case Invalid => output == [] && diagnostic == InvalidText(text)
  }

  // All texts in order. GNU writes the diagnostics at once, while the lines wait in its output buffer.
  ghost predicate Factored(texts: seq<Bytes>, exponents: bool, readError: Bytes, report: Report)
  {
    exists outputs: seq<Bytes>, diagnostics: seq<Bytes> ::
      |outputs| == |texts| && |diagnostics| == |texts| &&
      (forall i | 0 <= i < |texts| :: Answered(texts[i], exponents, outputs[i], diagnostics[i])) &&
      var errors := Concat(diagnostics) + readError;
      report == Report([Diag(errors), Out(Concat(outputs))], if errors == [] then 0 else 1)
  }

  ghost function ReadErrorText(read: IOResult<Bytes>): Bytes
  {
    match read
    case Ok(_) => []
    case Err(error) => "factor: error reading input: " + Utf8.Encode(ErrorReason(error)) + "\n"
  }

  twostate predicate PreparedSpec(raw: FactorCmdRaw, io: BenchIO.IO, report: Report)
    reads io.stdinRegion
  {
    match raw.mode
    case ModeHelp => io.stdin().bytes == old(io.stdin()).bytes && report == Printed(HelpText(), 0)
    case ModeVersion => io.stdin().bytes == old(io.stdin()).bytes && report == Printed(VersionText(), 0)
    case ModeRun =>
      if raw.operands != [] then
        io.stdin().bytes == old(io.stdin()).bytes &&
        Factored(OperandTexts(raw.operands), raw.exponents, [], report)
      else
        var read := C.ObservedReadStdinResultFields(old(io.stdin()), old(io.trustedStreams()));
        io.stdin().bytes == C.ObservedReadStdinRemainingFields(old(io.stdin()), old(io.trustedStreams())).bytes &&
        exists texts: seq<Bytes> ::
          InputTexts(C.ReadResultData(read), texts) && Factored(texts, raw.exponents, ReadErrorText(read), report)
  }

  twostate predicate Spec(raw: FactorCmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdinRegion, io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  }
}
