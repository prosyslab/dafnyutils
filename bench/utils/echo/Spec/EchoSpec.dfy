include "EchoSchema.dfy"
include "../../../core/Emission.dfy"
include "../../../core/Sequences.dfy"

module EchoSpec {
  import BenchIO
  import Sequences
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened Emission
  import opened EchoSchema

  function HelpText(): Bytes
  {
    "Usage: echo [SHORT-OPTION]... [STRING]...\n"
    + "  or:  echo LONG-OPTION\n"
    + "Echo the STRING(s) to standard output.\n"
    + "\n"
    + "  -n     do not output the trailing newline\n"
    + "  -e     enable interpretation of backslash escapes\n"
    + "  -E     disable interpretation of backslash escapes (default)\n"
    + "      --help\n"
    + "         display this help and exit\n"
    + "      --version\n"
    + "         output version information and exit\n"
    + "\n"
    + "If -e is in effect, the following sequences are recognized:\n"
    + "\n"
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
    + "  \\0NNN   byte with octal value NNN (1 to 3 digits)\n"
    + "  \\xHH    byte with hexadecimal value HH (1 to 2 digits)\n"
    + "\n"
    + "Your shell may have its own version of echo, which usually supersedes\n"
    + "the version described here.  Please refer to your shell's documentation\n"
    + "for details about the options it supports.\n"
    + "\n"
    + "Consider using the printf(1) command instead,\n"
    + "as it avoids problems when outputting option-like strings.\n"
    + "\n"
    + "Report bugs to: bug-coreutils@gnu.org\n"
    + "GNU coreutils home page: <https://www.gnu.org/software/coreutils/>\n"
    + "General help using GNU software: <https://www.gnu.org/gethelp/>\n"
    + "Report any translation bugs to <https://translationproject.org/team/>\n"
    + "Full documentation <https://www.gnu.org/software/coreutils/echo>\n"
    + "or available locally via: info '(coreutils) echo invocation'\n"
  }

  function VersionText(): Bytes
  {
    "echo (GNU coreutils) 9.10.13-2cf49\n"
    + "Copyright (C) 2026 Free Software Foundation, Inc.\n"
    + "License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.\n"
    + "This is free software: you are free to change and redistribute it.\n"
    + "There is NO WARRANTY, to the extent permitted by law.\n"
    + "\n"
    + "Written by Brian Fox and Chet Ramey.\n"
  }

  const OnWriteError := OutputFailure("echo: write error", 1, AtExit)

  // "-" and then one or more of the letters n, e and E.
  predicate OptionWord(word: string)
  {
    |word| > 1 && word[0] == '-' && forall i | 1 <= i < |word| :: word[i] in "neE"
  }

  // The first `count` arguments are option words, and the next argument, if there is one, is not.
  predicate LeadingOptions(arguments: seq<string>, count: nat)
  {
    count <= |arguments| &&
    (forall i | 0 <= i < count :: OptionWord(arguments[i])) &&
    (count == |arguments| || !OptionWord(arguments[count]))
  }

  // The letters of option words, in order.
  function Letters(words: seq<string>): string
    requires forall i | 0 <= i < |words| :: OptionWord(words[i])
  {
    Sequences.Concat(seq(|words|, i requires 0 <= i < |words| && OptionWord(words[i]) => words[i][1..]))
  }

  // "e" turns the escapes on and "E" turns them off. The last of these letters counts.
  predicate EscapesOn(letters: string)
  {
    exists i | 0 <= i < |letters| :: letters[i] == 'e' && 'E' !in letters[i..]
  }

  predicate IsHexDigit(c: char)
  {
    '0' <= c <= '9' || 'a' <= c <= 'f' || 'A' <= c <= 'F'
  }

  function HexValue(c: char): int
    requires IsHexDigit(c)
  {
    if c <= '9' then c as int - '0' as int
    else if c <= 'F' then c as int - 'A' as int + 10
    else c as int - 'a' as int + 10
  }

  // The number that a string of octal digits stands for.
  function OctalNumber(digits: string): int
    decreases |digits|
  {
    if digits == "" then 0
    else OctalNumber(digits[..|digits| - 1]) * 8 + (digits[|digits| - 1] as int - '0' as int)
  }

  // The escapes that stand for one fixed byte.
  const NamedEscapes: map<char, RawByte> :=
    map['a' := 7 as char, 'b' := 8 as char, 'e' := 27 as char, 'f' := 12 as char, 'v' := 11 as char,
        'n' := '\n', 'r' := '\r', 't' := '\t', '\\' := '\\']

  // The unit of `text` from `lo` to `hi`, a plain character or one backslash escape, prints `piece`.
  // `stops` is true for "\c". A backslash without a known escape after it is printed as it is.
  ghost predicate EscapeUnit(text: string, lo: nat, hi: nat, piece: Bytes, stops: bool)
  {
    lo < |text| &&
    if text[lo] != '\\' || lo + 1 == |text| then
      hi == lo + 1 && piece == Utf8.EncodeChar(text[lo]) && !stops
    else
      var e := text[lo + 1];
      stops == (e == 'c') &&
      if e == 'x' && lo + 2 < |text| && IsHexDigit(text[lo + 2]) then
        // one or two hexadecimal digits
        if lo + 3 < |text| && IsHexDigit(text[lo + 3]) then
          hi == lo + 4 && piece == [(HexValue(text[lo + 2]) * 16 + HexValue(text[lo + 3])) as char]
        else
          hi == lo + 3 && piece == [HexValue(text[lo + 2]) as char]
      else if IsOctalDigit(e) then
        // "\0" takes up to three more digits. Another digit is the first of up to three.
        var start := if e == '0' then lo + 2 else lo + 1;
        start <= hi <= |text| && hi - start <= 3 &&
        (forall i | start <= i < hi :: IsOctalDigit(text[i])) &&
        (hi - start == 3 || hi == |text| || !IsOctalDigit(text[hi])) &&
        piece == [(OctalNumber(text[start..hi]) % 256) as char]
      else
        hi == lo + 2 &&
        piece == if e == 'c' then []
        else if e in NamedEscapes then [NamedEscapes[e]]
        else ['\\'] + Utf8.EncodeChar(e)
  }

  // What the escapes of `text` print. `stopped`: a "\c" in it ends the output there.
  ghost predicate Unescaped(text: string, output: Bytes, stopped: bool)
  {
    exists cuts: seq<nat>, pieces: seq<Bytes> ::
      |cuts| == |pieces| + 1 && cuts[0] == 0 &&
      (forall i | 0 <= i < |pieces| ::
         EscapeUnit(text, cuts[i], cuts[i + 1], pieces[i], stopped && i + 1 == |pieces|)) &&
      (if stopped then pieces != [] else cuts[|pieces|] == |text|) &&
      output == Sequences.Concat(pieces)
  }

  ghost predicate OperandText(operand: string, escapes: bool, output: Bytes, stopped: bool)
  {
    if escapes then Unescaped(operand, output, stopped) else output == Utf8.Encode(operand) && !stopped
  }

  function SpaceSeparated(texts: seq<Bytes>): seq<Bytes>
  {
    seq(|texts|, i requires 0 <= i < |texts| => if i == 0 then texts[i] else " " + texts[i])
  }

  // The operands with a space between them. A "\c" leaves out what follows it.
  ghost predicate OperandsText(operands: seq<string>, escapes: bool, output: Bytes, stopped: bool)
  {
    exists texts: seq<Bytes> ::
      |texts| <= |operands| && (if stopped then texts != [] else |texts| == |operands|) &&
      (forall i | 0 <= i < |texts| ::
         OperandText(operands[i], escapes, texts[i], stopped && i + 1 == |texts|)) &&
      output == Sequences.Concat(SpaceSeparated(texts))
  }

  // The number of leading arguments that are read as options.
  predicate OptionCount(arguments: seq<string>, readsOptions: bool, count: nat)
  {
    if readsOptions then LeadingOptions(arguments, count) else count == 0
  }

  // The report prints the operands, then a newline unless "\c" or "-n" leaves it out.
  ghost predicate OperandsPrinted(operands: seq<string>, escapes: bool, newline: bool, report: Report)
  {
    exists text: Bytes, stopped: bool ::
      OperandsText(operands, escapes, text, stopped) &&
      report == Printed(text + (if stopped || !newline then "" else "\n"), 0)
  }

  // `posixlyCorrect`: the environment has POSIXLY_CORRECT. Then the escapes are always on, and options
  // are read only if the first argument is "-n". --help and --version count only as the whole command line.
  ghost predicate PreparedSpec(raw: EchoCmdRaw, posixlyCorrect: bool, report: Report)
  {
    var arguments := raw.arguments;
    var readsOptions := !posixlyCorrect || (arguments != [] && arguments[0] == "-n");
    if readsOptions && arguments == ["--help"] then report == Printed(HelpText(), 0)
    else if readsOptions && arguments == ["--version"] then report == Printed(VersionText(), 0)
    else
      exists count: nat ::
        OptionCount(arguments, readsOptions, count) &&
        var letters := Letters(arguments[..count]);
        OperandsPrinted(arguments[count..], posixlyCorrect || EscapesOn(letters), 'n' !in letters, report)
  }

  twostate predicate Spec(raw: EchoCmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdoutRegion, io.stderrRegion
  {
    exists report: Report ::
      PreparedSpec(raw, "POSIXLY_CORRECT" in old(io.env()), report) && Emitted(io, report, OnWriteError, exit)
  }
}
