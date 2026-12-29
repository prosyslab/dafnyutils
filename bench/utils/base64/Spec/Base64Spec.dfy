include "Base64Schema.dfy"
include "../../../core/CliText.dfy"
include "../../../core/Emission.dfy"
include "../../../core/InputFiles.dfy"
include "../../../core/Sequences.dfy"
include "../../../core/StringEscaping.dfy"

module Base64Spec {
  import BenchIO
  import C = IOContract
  import CliText
  import Quote = StringEscaping
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened Emission
  import opened InputFiles
  import opened Sequences
  import opened Base64Schema

  function HelpText(): Bytes
  {
    @"Usage: base64 [OPTION]... [FILE]
Base64 encode or decode FILE, or standard input, to standard output.

With no FILE, or when FILE is -, read standard input.

Mandatory arguments to long options are mandatory for short options too.
  -d, --decode
         decode data
  -i, --ignore-garbage
         when decoding, ignore non-alphabet characters
  -w, --wrap=COLS
         wrap encoded lines after COLS character (default 76).
         Use 0 to disable line wrapping
      --help
         display this help and exit
      --version
         output version information and exit

The data are encoded as described for the base64 alphabet in RFC 4648.
When decoding, the input may contain newlines in addition to the bytes of
the formal base64 alphabet.  Use --ignore-garbage to attempt to recover
from any other non-alphabet bytes in the encoded stream.

Report bugs to: bug-coreutils@gnu.org
GNU coreutils home page: <https://www.gnu.org/software/coreutils/>
General help using GNU software: <https://www.gnu.org/gethelp/>
Report any translation bugs to <https://translationproject.org/team/>
Full documentation <https://www.gnu.org/software/coreutils/base64>
or available locally via: info '(coreutils) base64 invocation'
"
  }

  function VersionText(): Bytes
  {
    @"base64 (GNU coreutils) 9.10.13-2cf49
Copyright (C) 2026 Free Software Foundation, Inc.
License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.
This is free software: you are free to change and redistribute it.
There is NO WARRANTY, to the extent permitted by law.

Written by Simon Josefsson.
"
  }

  const OnWriteError := OutputFailure("base64: write error", 1, AtExit)

  // The blanks of C's isspace: space, tab, newline, vertical tab, form feed and carriage return.
  predicate IsSpace(ch: char)
  {
    ch == ' ' || '\t' <= ch <= '\r'
  }

  predicate IsSign(ch: char)
  {
    ch == '+' || ch == '-'
  }

  predicate IsDigit(ch: char)
  {
    '0' <= ch <= '9'
  }

  // A number as strtol reads it with nothing after it: blanks, an optional sign and digits.
  predicate IsNumber(text: string)
  {
    text != "" && IsDigit(text[|text| - 1]) &&
    (forall ch <- text :: IsSpace(ch) || IsSign(ch) || IsDigit(ch)) &&
    (forall i | 0 < i < |text| ::
       (IsSpace(text[i]) ==> IsSpace(text[i - 1])) && (IsDigit(text[i - 1]) ==> IsDigit(text[i]))) &&
    (forall i | 0 <= i < |text| - 1 :: IsSign(text[i]) ==> IsDigit(text[i + 1]))
  }

  // GNU refuses any other -w value, and a number below zero.
  predicate RefusedWrap(text: string)
  {
    !IsNumber(text) || ('-' in text && exists ch <- text :: '1' <= ch <= '9')
  }

  // GNU reads the -w values in order and ends at the first one that it refuses.
  predicate Refuses(wraps: seq<string>)
  {
    exists text <- wraps :: RefusedWrap(text)
  }

  // The number that the digits of `text` spell.
  function Value(text: string): nat
  {
    if text == "" then 0
    else
      var last := text[|text| - 1];
      var rest := Value(text[..|text| - 1]);
      if IsDigit(last) then rest * 10 + (last as int - '0' as int) else rest
  }

  // INTMAX_MAX. GNU takes a larger wrap size as 0, which wraps nothing.
  const MaxColumns: nat := 9223372036854775807

  function Columns(text: string): nat
  {
    if Value(text) > MaxColumns then 0 else Value(text)
  }

  // The last -w counts, and lines have 76 characters without one.
  function Width(wraps: seq<string>): nat
  {
    if wraps == [] then 76 else Columns(wraps[|wraps| - 1])
  }

  function InvalidWrapText(text: string): Bytes
  {
    "base64: invalid wrap size: " + Quote.SpecLocaleQuoteBytes(Utf8.Encode(text)) + "\n"
  }

  function ExtraOperandText(operand: string): Bytes
  {
    "base64: extra operand " + Quote.SpecLocaleQuoteBytes(Utf8.Encode(operand)) + "\n" +
    CliText.TryHelpText("base64")
  }

  const InvalidInputText: Bytes := "base64: invalid input\n"

  // GNU names a file that does not open or close. A failed read of it, and every failure of standard input, is a
  // "read error".
  function InputErrorText(input: Input, error: IOError, reason: string): Bytes
  {
    var named := input.File? &&
                 (!C.IOErrorIsReadFailure(error) || (error.ReadFailure? && error.readStage == CloseFailed));
    "base64: " + (if named then Quote.SpecQuoteFBytes(Utf8.Encode(input.path)) else "read error") + ": " +
    Utf8.Encode(reason) + "\n"
  }

  // The alphabet of RFC 4648.
  function Alphabet(index: nat): RawByte
    requires index < 64
  {
    if index < 26 then ('A' as int + index) as char
    else if index < 52 then ('a' as int + index - 26) as char
    else if index < 62 then ('0' as int + index - 52) as char
    else if index == 62 then '+'
    else '/'
  }

  // The position of a character in the alphabet, -1 if it has none.
  function Sextet(ch: char): int
  {
    if 'A' <= ch <= 'Z' then ch as int - 'A' as int
    else if 'a' <= ch <= 'z' then ch as int - 'a' as int + 26
    else if '0' <= ch <= '9' then ch as int - '0' as int + 52
    else if ch == '+' then 62
    else if ch == '/' then 63
    else -1
  }

  predicate InAlphabet(ch: char)
  {
    Sextet(ch) >= 0
  }

  // The four characters for one to three bytes. "=" stands for a byte that is missing.
  function Quad(group: Bytes): Bytes
    requires 1 <= |group| <= 3
  {
    var first := group[0] as int;
    var second := if |group| > 1 then group[1] as int else 0;
    var third := if |group| > 2 then group[2] as int else 0;
    [Alphabet(first / 4), Alphabet(first % 4 * 16 + second / 16)] +
    (if |group| > 1 then [Alphabet(second % 16 * 4 + third / 64)] else "=") +
    (if |group| > 2 then [Alphabet(third % 64)] else "=")
  }

  // `pieces` have `size` characters each; only the last one may be shorter.
  predicate CutBy(pieces: seq<Bytes>, size: nat)
  {
    forall i | 0 <= i < |pieces| :: 0 < |pieces[i]| <= size && (i + 1 < |pieces| ==> |pieces[i]| == size)
  }

  ghost predicate Encoded(data: Bytes, encoded: Bytes)
  {
    exists groups: seq<Bytes>, quads: seq<Bytes> ::
      data == Concat(groups) && encoded == Concat(quads) && CutBy(groups, 3) && |quads| == |groups| &&
      forall i | 0 <= i < |groups| :: quads[i] == Quad(groups[i])
  }

  // `text` in lines of `width` characters, each with a newline. A width of 0 adds nothing.
  ghost predicate Wrapped(text: Bytes, width: nat, output: Bytes)
  {
    if width == 0 then output == text
    else
      exists lines: seq<Bytes>, ended: seq<Bytes> ::
        text == Concat(lines) && output == Concat(ended) && CutBy(lines, width) && |ended| == |lines| &&
        forall i | 0 <= i < |lines| :: ended[i] == lines[i] + "\n"
  }

  // When decoding, GNU skips newlines, and with -i every byte that is neither of the alphabet nor "=".
  predicate Read(ch: RawByte, ignoreGarbage: bool)
  {
    if ignoreGarbage then InAlphabet(ch) || ch == '=' else ch != '\n'
  }

  function Significant(data: Bytes, ignoreGarbage: bool): Bytes
  {
    if data == [] then []
    else
      var last := data[|data| - 1];
      Significant(data[..|data| - 1], ignoreGarbage) + (if Read(last, ignoreGarbage) then [last] else [])
  }

  // The input buffer of the decoder, BASE64_LENGTH(3 * 1024) bytes.
  const BufferSize: nat := 4096

  // What is decoded of the data that a read delivered. After a failed read GNU has decoded only the input buffers
  // that it filled, and of them only whole quartets.
  function DecoderText(data: Bytes, ignoreGarbage: bool, interrupted: bool): Bytes
  {
    if !interrupted then Significant(data, ignoreGarbage)
    else
      var buffered := if ignoreGarbage then Significant(data, true) else data;
      var text := Significant(buffered[..|buffered| - |buffered| % BufferSize], false);
      text[..|text| - |text| % 4]
  }

  // The bytes that the first characters of `text` give: one for two of the alphabet, two for three, three for four.
  function Given(text: Bytes): Bytes
  {
    if |text| < 2 || !InAlphabet(text[0]) || !InAlphabet(text[1]) then []
    else
      [(Sextet(text[0]) * 4 + Sextet(text[1]) / 16) as char] +
      if |text| < 3 || !InAlphabet(text[2]) then []
      else
        [(Sextet(text[1]) % 16 * 16 + Sextet(text[2]) / 4) as char] +
        if |text| < 4 || !InAlphabet(text[3]) then []
        else [(Sextet(text[2]) % 4 * 64 + Sextet(text[3])) as char]
  }

  // Four characters of the alphabet, or two or three of them before "=" whose unused bits are 0.
  predicate IsQuartet(text: Bytes)
  {
    |text| == 4 && InAlphabet(text[0]) && InAlphabet(text[1]) &&
    ((InAlphabet(text[2]) && InAlphabet(text[3])) ||
     (text[2] == '=' && text[3] == '=' && Sextet(text[1]) % 16 == 0) ||
     (InAlphabet(text[2]) && text[3] == '=' && Sextet(text[2]) % 4 == 0))
  }

  // The end of a text may also be a quartet without its "=", with the unused bits 0.
  predicate EndsWell(rest: Bytes)
  {
    rest == [] ||
    (2 <= |rest| <= 3 && (forall ch <- rest :: InAlphabet(ch)) &&
     Sextet(rest[|rest| - 1]) % (if |rest| == 2 then 16 else 4) == 0)
  }

  // GNU decodes quartet after quartet. At the first characters that are none it writes the bytes that they give
  // and, unless they end the text well, rejects the input.
  ghost predicate Decoded(text: Bytes, output: Bytes, ok: bool)
  {
    exists quartets: seq<Bytes>, bytes: seq<Bytes>, rest: Bytes ::
      text == Concat(quartets) + rest && output == Concat(bytes) + Given(rest) && |bytes| == |quartets| &&
      (forall i | 0 <= i < |quartets| :: IsQuartet(quartets[i]) && bytes[i] == Given(quartets[i])) &&
      (|rest| >= 4 ==> !IsQuartet(rest[..4])) &&
      ok == EndsWell(rest)
  }

  // What is written for the data of the input, and whether GNU accepts it.
  ghost predicate Converted(raw: Base64CmdRaw, data: Bytes, interrupted: bool, output: Bytes, ok: bool)
  {
    if raw.decode then Decoded(DecoderText(data, raw.ignoreGarbage, interrupted), output, ok)
    else ok && exists encoded: Bytes :: Encoded(data, encoded) && Wrapped(encoded, Width(raw.wraps), output)
  }

  // Reading stopped before the end of the input. If only closing the input failed, all of it was read.
  predicate Interrupted(input: Input, result: IOResult<Bytes>)
  {
    result.Err? && (input.Stdin? || (result.e.ReadFailure? && result.e.readStage == ReadFailed))
  }

  // The report after `input` was read with `result`. A rejected input has its own diagnostic instead of the one
  // for a failed read or close.
  ghost predicate InputReport(raw: Base64CmdRaw, input: Input, result: IOResult<Bytes>, report: Report)
  {
    exists output: Bytes, ok: bool ::
      Converted(raw, C.ReadResultData(result), Interrupted(input, result), output, ok) &&
      report == Report(
        [Out(output),
         Diag(if !ok then InvalidInputText
              else if result.Err? then InputErrorText(input, result.e, ErrorReason(result.e))
              else [])],
        if ok && result.Ok? then 0 else 1)
  }

  // A refused -w value decides first, then --help or --version, then a second operand.
  twostate predicate PreparedSpec(raw: Base64CmdRaw, io: BenchIO.IO, report: Report)
    reads io.stdinRegion
  {
    if Refuses(raw.wraps) then
      io.stdin().bytes == old(io.stdin()).bytes &&
      exists i: nat | i < |raw.wraps| ::
        !Refuses(raw.wraps[..i]) && RefusedWrap(raw.wraps[i]) &&
        report == Rejected(InvalidWrapText(raw.wraps[i]), 1)
    else if !raw.mode.ModeRun? || |raw.operands| > 1 then
      io.stdin().bytes == old(io.stdin()).bytes &&
      report == match raw.mode
                case ModeHelp => Printed(HelpText(), 0)
                case ModeVersion => Printed(VersionText(), 0)
                case ModeRun => Rejected(ExtraOperandText(raw.operands[1]), 1)
    else
      var input := InputsOf(raw.operands)[0];
      exists result: IOResult<Bytes>, after: InputState ::
        InputRead(input, old(io.fs()), old(io.trustedStreams()), old(io.stdin()), after, result) &&
        io.stdin().bytes == after.bytes &&
        InputReport(raw, input, result, report)
  }

  twostate predicate Spec(raw: Base64CmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdinRegion, io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  }
}
