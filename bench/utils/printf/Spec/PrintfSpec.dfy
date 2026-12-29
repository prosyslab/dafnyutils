include "PrintfSchema.dfy"
include "../../../core/CliText.dfy"
include "../../../core/Emission.dfy"
include "../../../core/Sequences.dfy"
include "../../../core/StringEscaping.dfy"

module PrintfSpec {
  import BenchIO
  import CliText
  import Sequences
  import StringEscaping
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened Emission
  import opened PrintfSchema

  function HelpText(): Bytes
  {
    "Usage: printf FORMAT [ARGUMENT]...\n"
    + "  or:  printf OPTION\n"
    + "Print ARGUMENT(s) according to FORMAT, or execute according to OPTION:\n"
    + "\n"
    + "      --help\n"
    + "         display this help and exit\n"
    + "      --version\n"
    + "         output version information and exit\n"
    + "\n"
    + "FORMAT controls the output as in C printf.  Interpreted sequences are:\n"
    + "\n"
    + "  \\\"      double quote\n"
    + "  \\\\      backslash\n"
    + "  \\a      alert (BEL)\n"
    + "  \\b      backspace\n"
    + "  \\c      produce no further output\n"
    + "  \\e      escape\n"
    + "  \\f      form feed\n"
    + "  \\n      new line\n"
    + "  \\r      carriage return\n"
    + "  \\t      horizontal tab\n"
    + "  \\v      vertical tab\n"
    + "  \\NNN    byte with octal value NNN (1 to 3 digits)\n"
    + "  \\xHH    byte with hexadecimal value HH (1 to 2 digits)\n"
    + "  \\uHHHH  Unicode (ISO/IEC 10646) character with hex value HHHH (4 digits)\n"
    + "  \\UHHHHHHHH  Unicode character with hex value HHHHHHHH (8 digits)\n"
    + "  %%      a single %\n"
    + "  %b      ARGUMENT as a string with '\\' escapes interpreted,\n"
    + "          except that octal escapes should have a leading 0 like \\0NNN\n"
    + "  %q      ARGUMENT is printed in a format that can be reused as shell input,\n"
    + "          escaping non-printable characters with the POSIX $'' syntax\n"
    + "\n"
    + "and all C format specifications ending with one of diouxXfeEgGcs, with\n"
    + "ARGUMENTs converted to proper type first.  Variable widths are handled.\n"
    + "\n"
    + "Your shell may have its own version of printf, which usually supersedes\n"
    + "the version described here.  Please refer to your shell's documentation\n"
    + "for details about the options it supports.\n"
    + "\n"
    + "Report bugs to: bug-coreutils@gnu.org\n"
    + "GNU coreutils home page: <https://www.gnu.org/software/coreutils/>\n"
    + "General help using GNU software: <https://www.gnu.org/gethelp/>\n"
    + "Report any translation bugs to <https://translationproject.org/team/>\n"
    + "Full documentation <https://www.gnu.org/software/coreutils/printf>\n"
    + "or available locally via: info '(coreutils) printf invocation'\n"
  }

  function VersionText(): Bytes
  {
    "printf (GNU coreutils) 9.10.13-2cf49\n"
    + "Copyright (C) 2026 Free Software Foundation, Inc.\n"
    + "License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.\n"
    + "This is free software: you are free to change and redistribute it.\n"
    + "There is NO WARRANTY, to the extent permitted by law.\n"
    + "\n"
    + "Written by David MacKenzie.\n"
  }

  const OnWriteError := OutputFailure("printf: write error", 1, AtExit)

  function MissingOperandText(): Bytes
  {
    "printf: missing operand\n" + CliText.TryHelpText("printf")
  }

  function ExcessArgumentsText(argument: string): Bytes
  {
    "printf: warning: ignoring excess arguments, starting with " +
    StringEscaping.SpecLocaleQuoteBytes(Utf8.Encode(argument)) + "\n"
  }

  function MissingHexText(): Bytes
  {
    "printf: missing hexadecimal number in escape\n"
  }

  // `escape` is "u" or "U" and `digits` are the lower case digits of the code.
  function InvalidUniversalText(escape: RawByte, digits: Bytes): Bytes
  {
    "printf: invalid universal character name \\" + [escape] + digits + "\n"
  }

  // GNU prints the bytes of a directive that it rejects.
  function InvalidConversionText(directive: Bytes): Bytes
  {
    "printf: " + directive + ": invalid conversion specification\n"
  }

  // The line for a directive that GNU accepts and the benchmark leaves out.
  function UnsupportedConversionText(directive: Bytes): Bytes
  {
    CliText.NotSupportedText("printf", "conversion '" + directive + "'")
  }

  const Digits: Bytes := "0123456789"
  const HexDigits: Bytes := "0123456789abcdefABCDEF"

  // The escapes that stand for one fixed byte.
  const NamedEscapes: map<RawByte, RawByte> :=
    map['a' := 7 as char, 'b' := 8 as char, 'e' := 27 as char, 'f' := 12 as char, 'v' := 11 as char,
        'n' := '\n', 'r' := '\r', 't' := '\t', '\\' := '\\', '"' := '"']

  function DigitValue(digit: RawByte): nat
  {
    if '0' <= digit <= '9' then digit as int - '0' as int
    else if 'a' <= digit <= 'f' then digit as int - 'a' as int + 10
    else if 'A' <= digit <= 'F' then digit as int - 'A' as int + 10
    else 0
  }

  // The number that the digits stand for in the given base.
  function Number(digits: Bytes, base: nat): nat
    decreases |digits|
  {
    if digits == [] then 0
    else Number(digits[..|digits| - 1], base) * base + DigitValue(digits[|digits| - 1])
  }

  // The `width` lowest hexadecimal digits of `value`, with the letters of `table`.
  function HexText(value: nat, width: nat, table: Bytes): Bytes
    requires |table| == 16
    decreases width
  {
    if width == 0 then [] else HexText(value / 16, width - 1, table) + [table[value % 16]]
  }

  // What "\u" and "\U" print in the C locale: ASCII as it is and every other code as an escape.
  function UniversalBytes(code: nat): Bytes
  {
    if code < 128 then [code as char]
    else if code < 0x10000 then "\\u" + HexText(code, 4, "0123456789ABCDEF")
    else "\\U" + HexText(code, 8, "0123456789ABCDEF")
  }

  // data[from..to] consists of bytes of `chars`.
  predicate Span(data: Bytes, from: int, to: int, chars: Bytes)
  {
    0 <= from <= to <= |data| && forall i | from <= i < to :: data[i] in chars
  }

  // data[from..to] is the longest run of bytes of `chars` that starts at `from`.
  predicate Run(data: Bytes, from: int, to: int, chars: Bytes)
  {
    Span(data, from, to, chars) && (to == |data| || data[to] !in chars)
  }

  // What the format prints in each pass: fixed bytes, or the next argument for "%s".
  datatype Piece = Text(bytes: Bytes) | StringArgument

  // The unit data[lo..hi] is a byte that stands for itself, an escape, "%%" or "%s".
  ghost predicate FormatUnit(data: Bytes, lo: int, hi: int, piece: Piece)
  {
    0 <= lo < |data| &&
    if data[lo] == '\\' then EscapeUnit(data, lo, hi, piece)
    else if data[lo] == '%' then
      hi == lo + 2 && hi <= |data| &&
      ((data[lo + 1] == '%' && piece == Text("%")) || (data[lo + 1] == 's' && piece == StringArgument))
    else hi == lo + 1 && piece == Text([data[lo]])
  }

  // An escape of the format. A backslash before an unknown byte, or at the end, is printed with it.
  ghost predicate EscapeUnit(data: Bytes, lo: int, hi: int, piece: Piece)
    requires 0 <= lo < |data|
  {
    if lo + 1 == |data| then hi == lo + 1 && piece == Text("\\")
    else
      var e := data[lo + 1];
      if e == 'c' then false
      else if e in NamedEscapes then hi == lo + 2 && piece == Text([NamedEscapes[e]])
      else if IsOctalDigit(e) then
        // one to three digits
        hi <= lo + 4 && (Run(data, lo + 1, hi, "01234567") || (hi == lo + 4 && Span(data, lo + 1, hi, "01234567"))) &&
        piece == Text([(Number(data[lo + 1..hi], 8) % 256) as char])
      else if e == 'x' then
        // one or two digits
        lo + 3 <= hi <= lo + 4 && (Run(data, lo + 2, hi, HexDigits) || (hi == lo + 4 && Span(data, lo + 2, hi, HexDigits))) &&
        piece == Text([(Number(data[lo + 2..hi], 16) % 256) as char])
      else if e == 'u' || e == 'U' then
        hi == lo + 2 + (if e == 'u' then 4 else 8) && Span(data, lo + 2, hi, HexDigits) &&
        var code := Number(data[lo + 2..hi], 16);
        !(0xd800 <= code <= 0xdfff) && piece == Text(UniversalBytes(code))
      else hi == lo + 2 && piece == Text(['\\', e])
  }

  // data[from..dollar] are digits, not all zero, and a "$" follows.
  predicate Numbered(data: Bytes, from: int, dollar: int)
  {
    Span(data, from, dollar, Digits) && dollar < |data| && data[dollar] == '$' &&
    exists i | from <= i < dollar :: data[i] != '0'
  }

  // data[from..to] is an argument number "N$", or empty if none starts at `from`.
  ghost predicate ArgumentNumber(data: Bytes, from: int, to: int)
  {
    if exists dollar: int :: Numbered(data, from, dollar) then Numbered(data, from, to - 1) else to == from
  }

  // A width or a precision: digits, or "*" with an optional argument number.
  ghost predicate Width(data: Bytes, from: int, to: int)
  {
    if 0 <= from < |data| && data[from] == '*' then ArgumentNumber(data, from + 1, to)
    else Run(data, from, to, Digits)
  }

  ghost predicate Precision(data: Bytes, from: int, to: int)
  {
    if 0 <= from < |data| && data[from] == '.' then Width(data, from + 1, to) else to == from
  }

  // Whether GNU accepts the conversion after these flags and with or without a precision.
  predicate Accepts(conversion: RawByte, flags: Bytes, precision: bool)
  {
    conversion in "aAcdeEfFgGiosuxX" &&
    (('\'' in flags || 'I' in flags) ==> conversion !in "aAceEosxX") &&
    ('#' in flags ==> conversion !in "cdisu") &&
    ('0' in flags ==> conversion !in "cs") &&
    (precision ==> conversion != 'c')
  }

  // The directive that starts with the "%" at `at`. Its conversion is at `conversion`, which is |data| if
  // the format ends before it. `starred`: the width or the precision is "*". `valid`: GNU accepts it.
  ghost predicate Directive(data: Bytes, at: int, conversion: int, starred: bool, valid: bool)
  {
    0 <= at < |data| && data[at] == '%' &&
    exists flags: int :: ArgumentNumber(data, at + 1, flags) && AfterNumber(data, flags, conversion, starred, valid)
  }

  // "%b" and "%q" take no flags. Otherwise flags, width, precision and length modifiers come first.
  ghost predicate AfterNumber(data: Bytes, flags: int, conversion: int, starred: bool, valid: bool)
  {
    if 0 <= flags < |data| && data[flags] in "bq" then conversion == flags && !starred && valid
    else
      exists width: int, precision: int, length: int ::
        Run(data, flags, width, "I'-+ #0") && Width(data, width, precision) && Precision(data, precision, length) &&
        Run(data, length, conversion, "lLhjtz") &&
        (starred <==> exists i | width <= i < length :: 0 <= i < |data| && data[i] == '*') &&
        (valid <==>
         conversion < |data| && Accepts(data[conversion], data[flags..width], precision < length))
  }

  // The bytes of a directive, as far as the format holds them.
  function DirectiveBytes(data: Bytes, at: int, conversion: int): Bytes
    requires 0 <= at <= conversion <= |data|
  {
    data[at..if conversion < |data| then conversion + 1 else |data|]
  }

  // What starts at `lo` ends the run with `line` on standard error and `status`: "\c", a wrong escape, or a
  // directive other than "%%" and "%s". A "*" is not supported, whatever follows it.
  ghost predicate Stops(data: Bytes, lo: int, line: Bytes, status: int)
  {
    0 <= lo < |data| &&
    if data[lo] == '\\' && lo + 1 < |data| then
      var e := data[lo + 1];
      if e == 'c' then line == [] && status == 0
      else if e == 'x' then
        !(lo + 2 < |data| && data[lo + 2] in HexDigits) && line == MissingHexText() && status == 1
      else if e == 'u' || e == 'U' then
        var end := lo + 2 + (if e == 'u' then 4 else 8);
        status == 1 &&
        if !Span(data, lo + 2, end, HexDigits) then line == MissingHexText()
        else
          var code := Number(data[lo + 2..end], 16);
          0xd800 <= code <= 0xdfff &&
          line == InvalidUniversalText(e, HexText(code, end - lo - 2, "0123456789abcdef"))
      else false
    else
      data[lo] == '%' && !(lo + 1 < |data| && data[lo + 1] in "%s") && status == 1 &&
      exists conversion: int, starred: bool, valid: bool ::
        Directive(data, lo, conversion, starred, valid) && lo <= conversion <= |data| &&
        line == if starred || valid then UnsupportedConversionText(DirectiveBytes(data, lo, conversion))
        else InvalidConversionText(DirectiveBytes(data, lo, conversion))
  }

  // The format is a row of units, followed by nothing or by something that ends the run.
  ghost predicate FormatParts(data: Bytes, pieces: seq<Piece>, stopped: bool, line: Bytes, status: int)
  {
    exists cuts: seq<int> ::
      |cuts| == |pieces| + 1 && cuts[0] == 0 &&
      (forall i | 0 <= i < |pieces| :: FormatUnit(data, cuts[i], cuts[i + 1], pieces[i])) &&
      if stopped then Stops(data, cuts[|pieces|], line, status)
      else cuts[|pieces|] == |data| && line == [] && status == 0
  }

  // The number of "%s" among the pieces.
  function ArgumentCount(pieces: seq<Piece>): nat
  {
    if pieces == [] then 0
    else ArgumentCount(pieces[..|pieces| - 1]) + (if pieces[|pieces| - 1].StringArgument? then 1 else 0)
  }

  // A missing argument is empty.
  function Argument(arguments: seq<string>, index: nat): Bytes
  {
    if index < |arguments| then Utf8.Encode(arguments[index]) else []
  }

  // What one pass over the pieces prints, if its first "%s" takes the argument number `first`.
  ghost function Pass(pieces: seq<Piece>, arguments: seq<string>, first: nat): Bytes
  {
    var parts: seq<Bytes> :=
      seq(|pieces|, i requires 0 <= i < |pieces| =>
        match pieces[i]
        case Text(bytes) => bytes
        case StringArgument => Argument(arguments, first + ArgumentCount(pieces[..i])));
    Sequences.Concat(parts)
  }

  // The format is used again while arguments are left, unless it takes none or ends the run.
  function PassCount(taken: nat, arguments: nat, stopped: bool): nat
  {
    if stopped || taken == 0 || arguments == 0 then 1 else (arguments - 1) / taken + 1
  }

  ghost function Passes(pieces: seq<Piece>, arguments: seq<string>, stopped: bool): Bytes
  {
    var taken := ArgumentCount(pieces);
    var passes: seq<Bytes> :=
      seq(PassCount(taken, |arguments|, stopped), pass requires 0 <= pass => Pass(pieces, arguments, pass * taken));
    Sequences.Concat(passes)
  }

  // The output of all passes, then the diagnostic that ended the run, or the warning about arguments that
  // a format without "%s" leaves.
  ghost predicate Formatted(format: string, arguments: seq<string>, report: Report)
  {
    exists pieces: seq<Piece>, stopped: bool, line: Bytes, status: int ::
      FormatParts(Utf8.Encode(format), pieces, stopped, line, status) &&
      var warning := if !stopped && ArgumentCount(pieces) == 0 && arguments != []
                     then ExcessArgumentsText(arguments[0]) else [];
      report == Report([Out(Passes(pieces, arguments, stopped)), Diag(line + warning)], status)
  }

  // --help and --version count only as the whole command line. "--" may stand before the format.
  ghost predicate PreparedSpec(raw: PrintfCmdRaw, report: Report)
  {
    var arguments := raw.arguments;
    if arguments == ["--help"] then report == Printed(HelpText(), 0)
    else if arguments == ["--version"] then report == Printed(VersionText(), 0)
    else
      var operands := if arguments != [] && arguments[0] == "--" then arguments[1..] else arguments;
      if operands == [] then report == Rejected(MissingOperandText(), 1)
      else Formatted(operands[0], operands[1..], report)
  }

  twostate predicate Spec(raw: PrintfCmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, report) && Emitted(io, report, OnWriteError, exit)
  }
}
