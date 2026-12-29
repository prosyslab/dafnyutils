include "TrSchema.dfy"
include "../../../core/CliText.dfy"
include "../../../core/Emission.dfy"
include "../../../core/Sequences.dfy"
include "../../../core/StringEscaping.dfy"

module TrSpec {
  import BenchIO
  import C = IOContract
  import CliText
  import Quote = StringEscaping
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened Emission
  import opened Sequences
  import opened TrSchema

  function HelpText(): Bytes
  {
    "Usage: tr [OPTION]... STRING1 [STRING2]\n"
    + "Translate, squeeze, and/or delete characters from standard input,\n"
    + "writing to standard output.  STRING1 and STRING2 specify arrays of\n"
    + "characters ARRAY1 and ARRAY2 that control the action.\n"
    + "\n"
    + "  -c, -C, --complement\n"
    + "         use the complement of ARRAY1\n"
    + "  -d, --delete\n"
    + "         delete characters in ARRAY1, do not translate\n"
    + "  -s, --squeeze-repeats\n"
    + "         replace each sequence of a repeated character\n"
    + "         that is listed in the last specified ARRAY,\n"
    + "         with a single occurrence of that character\n"
    + "  -t, --truncate-set1\n"
    + "         first truncate ARRAY1 to length of ARRAY2\n"
    + "      --help\n"
    + "         display this help and exit\n"
    + "      --version\n"
    + "         output version information and exit\n"
    + "\n"
    + "ARRAYs are specified as strings of characters.  Most represent themselves.\n"
    + "Interpreted sequences are:\n"
    + "\n"
    + "  \\NNN            character with octal value NNN (1 to 3 octal digits)\n"
    + "  \\\\              backslash\n"
    + "  \\a              audible BEL\n"
    + "  \\b              backspace\n"
    + "  \\f              form feed\n"
    + "  \\n              new line\n"
    + "  \\r              return\n"
    + "  \\t              horizontal tab\n"
    + "  \\v              vertical tab\n"
    + "  CHAR1-CHAR2     all characters from CHAR1 to CHAR2 in ascending order\n"
    + "  [CHAR*]         in ARRAY2, copies of CHAR until length of ARRAY1\n"
    + "  [CHAR*REPEAT]   REPEAT copies of CHAR, REPEAT octal if starting with 0\n"
    + "  [:alnum:]       all letters and digits\n"
    + "  [:alpha:]       all letters\n"
    + "  [:blank:]       all horizontal whitespace\n"
    + "  [:cntrl:]       all control characters\n"
    + "  [:digit:]       all digits\n"
    + "  [:graph:]       all printable characters, not including space\n"
    + "  [:lower:]       all lower case letters\n"
    + "  [:print:]       all printable characters, including space\n"
    + "  [:punct:]       all punctuation characters\n"
    + "  [:space:]       all horizontal or vertical whitespace\n"
    + "  [:upper:]       all upper case letters\n"
    + "  [:xdigit:]      all hexadecimal digits\n"
    + "  [=CHAR=]        all characters which are equivalent to CHAR\n"
    + "\n"
    + "Translation occurs if -d is not given and both STRING1 and STRING2 appear.\n"
    + "-t is only significant when translating.  ARRAY2 is extended to length of\n"
    + "ARRAY1 by repeating its last character as necessary.  Excess characters\n"
    + "of ARRAY2 are ignored.  Character classes expand in unspecified order;\n"
    + "while translating, '[:lower:]' and '[:upper:]' may be used in pairs to\n"
    + "specify case conversion.  Squeezing occurs after translation or deletion.\n"
    + "Arguments like '[...]' should be quoted, to avoid potential shell globbing.\n"
    + "\n"
    + "Report bugs to: bug-coreutils@gnu.org\n"
    + "GNU coreutils home page: <https://www.gnu.org/software/coreutils/>\n"
    + "General help using GNU software: <https://www.gnu.org/gethelp/>\n"
    + "Report any translation bugs to <https://translationproject.org/team/>\n"
    + "Full documentation <https://www.gnu.org/software/coreutils/tr>\n"
    + "or available locally via: info '(coreutils) tr invocation'\n"
  }

  function VersionText(): Bytes
  {
    "tr (GNU coreutils) 9.10.13-2cf49\n"
    + "Copyright (C) 2026 Free Software Foundation, Inc.\n"
    + "License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.\n"
    + "This is free software: you are free to change and redistribute it.\n"
    + "There is NO WARRANTY, to the extent permitted by law.\n"
    + "\n"
    + "Written by Jim Meyering.\n"
  }

  const OnWriteError := OutputFailure("tr: write error", 1, AtExit)

  // The number of operands. -d takes STRING1 alone, -s takes one or two, and otherwise there are two.

  function MinOperands(raw: TrCmdRaw): nat
  {
    if raw.delete == raw.squeeze then 2 else 1
  }

  function MaxOperands(raw: TrCmdRaw): nat
  {
    if raw.delete && !raw.squeeze then 1 else 2
  }

  // An operand as GNU quote() prints it.
  function Quoted(operand: string): Bytes
  {
    Quote.SpecLocaleQuoteBytes(Utf8.Encode(operand))
  }

  function CountError(raw: TrCmdRaw): Bytes
    requires !(MinOperands(raw) <= |raw.operands| <= MaxOperands(raw))
  {
    var operands := raw.operands;
    (if operands == [] then "tr: missing operand\n"
     else if |operands| < MinOperands(raw) then
       "tr: missing operand after " + Quoted(operands[|operands| - 1]) + "\n" +
       (if raw.squeeze then "Two strings must be given when both deleting and squeezing repeats.\n"
        else "Two strings must be given when translating.\n")
     else
       "tr: extra operand " + Quoted(operands[MaxOperands(raw)]) + "\n" +
       (if |operands| == 2 then "Only one string may be given when deleting without squeezing repeats.\n" else "")) +
    CliText.TryHelpText("tr")
  }

  // GNU reads STRING1 and STRING2 in two passes over their bytes: first the escapes, then the constructs.

  // A byte of a set, and whether it was written as an escape.
  datatype Element = Element(byte: RawByte, escaped: bool)

  predicate IsOctal(c: char)
  {
    '0' <= c <= '7'
  }

  // The number of bytes of `text` that give its first element. A third octal digit counts only if the value
  // stays below 256.
  function UnitLength(text: Bytes): (length: nat)
    requires text != []
    ensures 1 <= length <= |text|
  {
    if text[0] != '\\' || |text| == 1 then 1
    else if !IsOctal(text[1]) || |text| == 2 || !IsOctal(text[2]) then 2
    else if |text| == 3 || !IsOctal(text[3]) || text[1] >= '4' then 3
    else 4
  }

  function Digit(c: char): int
  {
    c as int - '0' as int
  }

  function UnitElement(text: Bytes): Element
    requires text != []
  {
    var length := UnitLength(text);
    if text[0] != '\\' then Element(text[0], false)
    else if |text| == 1 then Element('\\', false)
    else if !IsOctal(text[1]) then
      var byte: RawByte := match text[1]
        case 'a' => '\U{07}'
        case 'b' => '\U{08}'
        case 'f' => '\U{0C}'
        case 'n' => '\n'
        case 'r' => '\r'
        case 't' => '\t'
        case 'v' => '\U{0B}'
        case other => text[1];
      Element(byte, true)
    else if length == 2 then Element(Digit(text[1]) as char, true)
    else if length == 3 then Element((8 * Digit(text[1]) + Digit(text[2])) as char, true)
    else Element((64 * Digit(text[1]) + 8 * Digit(text[2]) + Digit(text[3])) as char, true)
  }

  function UnitWarning(text: Bytes): Bytes
    requires text != []
  {
    if text[0] != '\\' then []
    else if |text| == 1 then "tr: warning: an unescaped backslash at end of string is not portable\n"
    else if UnitLength(text) == 3 && |text| > 3 && IsOctal(text[3]) then
      "tr: warning: the ambiguous octal escape \\" + text[1..4] + " is being\n\tinterpreted as the 2-byte sequence \\0" +
      text[1..3] + ", " + [text[3]] + "\n"
    else []
  }

  // The first pass: `elements` and `warnings` of `text`.
  ghost predicate Unquoted(text: Bytes, elements: seq<Element>, warnings: Bytes)
  {
    exists cuts: seq<nat>, notes: seq<Bytes> ::
      |cuts| == |elements| + 1 && |notes| == |elements| && cuts[0] == 0 && cuts[|elements|] == |text| &&
      (forall i | 0 <= i < |elements| ::
         cuts[i] < |text| && cuts[i + 1] == cuts[i] + UnitLength(text[cuts[i]..]) &&
         elements[i] == UnitElement(text[cuts[i]..]) && notes[i] == UnitWarning(text[cuts[i]..])) &&
      warnings == Concat(notes)
  }

  // The second pass. A construct is a byte, a range "a-b" or one of the bracket forms that are left out.

  predicate Bare(elements: seq<Element>, i: int, c: RawByte)
  {
    0 <= i < |elements| && elements[i] == Element(c, false)
  }

  // "[:" or "[=" at i with a later ":]" or "=]".
  predicate Delimited(elements: seq<Element>, i: nat)
  {
    (Bare(elements, i + 1, ':') || Bare(elements, i + 1, '=')) &&
    exists j {:trigger Bare(elements, j, elements[i + 1].byte)} | i + 2 <= j < |elements| ::
      Bare(elements, j, elements[i + 1].byte) && Bare(elements, j + 1, ']')
  }

  // "[c*" at i with a later "]" and no escape between the two.
  predicate Repeated(elements: seq<Element>, i: nat)
  {
    Bare(elements, i + 2, '*') &&
    exists j | i + 3 <= j < |elements| :: elements[j].byte == ']' && forall k | i + 3 <= k <= j :: !elements[k].escaped
  }

  // A character class, an equivalence class or a repeat starts at i, well formed or not.
  predicate LeftOutAt(elements: seq<Element>, i: nat)
  {
    i + 2 < |elements| && Bare(elements, i, '[') && (Delimited(elements, i) || Repeated(elements, i))
  }

  predicate RangeAt(elements: seq<Element>, i: nat)
  {
    i + 2 < |elements| && !LeftOutAt(elements, i) && Bare(elements, i + 1, '-')
  }

  predicate ReversedAt(elements: seq<Element>, i: nat)
  {
    RangeAt(elements, i) && elements[i].byte > elements[i + 2].byte
  }

  function Width(elements: seq<Element>, i: nat): nat
  {
    if RangeAt(elements, i) then 3 else 1
  }

  // All bytes from `low` to `high`.
  function ByteRange(low: RawByte, high: RawByte): Bytes
    requires low <= high
  {
    seq(high as int - low as int + 1, i requires 0 <= i <= high as int - low as int => (low as int + i) as char)
  }

  function ConstructBytes(elements: seq<Element>, i: nat): Bytes
    requires i < |elements|
  {
    if RangeAt(elements, i) && elements[i].byte <= elements[i + 2].byte
    then ByteRange(elements[i].byte, elements[i + 2].byte)
    else [elements[i].byte]
  }

  // `cuts` are the places where the constructs start, up to the first one that ends the reading.
  ghost predicate Cuts(elements: seq<Element>, cuts: seq<nat>)
  {
    |cuts| > 0 && cuts[0] == 0 &&
    forall k | 0 <= k < |cuts| - 1 ::
      cuts[k] < |elements| && !LeftOutAt(elements, cuts[k]) && !ReversedAt(elements, cuts[k]) &&
      cuts[k + 1] == cuts[k] + Width(elements, cuts[k])
  }

  datatype Reading = Expanded(bytes: Bytes) | Reversed(low: RawByte, high: RawByte) | LeftOut

  // The second pass: the bytes of the set, or what ends the reading.
  ghost predicate Constructs(elements: seq<Element>, reading: Reading)
  {
    exists cuts: seq<nat> ::
      Cuts(elements, cuts) &&
      var end := cuts[|cuts| - 1];
      if end == |elements| then
        exists pieces: seq<Bytes> ::
          |pieces| == |cuts| - 1 &&
          (forall k | 0 <= k < |pieces| :: cuts[k] < |elements| && pieces[k] == ConstructBytes(elements, cuts[k])) &&
          reading == Expanded(Concat(pieces))
      else if LeftOutAt(elements, end) then reading == LeftOut
      else ReversedAt(elements, end) && reading == Reversed(elements[end].byte, elements[end + 2].byte)
  }

  ghost predicate SetRead(operand: string, warnings: Bytes, reading: Reading)
  {
    exists elements: seq<Element> ::
      Unquoted(Utf8.Encode(operand), elements, warnings) && Constructs(elements, reading)
  }

  // A byte as GNU prints it in a range: itself, or three octal digits.
  function Printable(byte: RawByte): Bytes
  {
    var code := byte as int;
    if 32 <= code < 127 then [byte]
    else ['\\', ('0' as int + code / 64) as char, ('0' as int + code / 8 % 8) as char, ('0' as int + code % 8) as char]
  }

  function FailureText(operand: string, reading: Reading): Bytes
    requires !reading.Expanded?
  {
    match reading
    case LeftOut => CliText.NotSupportedText("tr", "set " + Quoted(operand))
    case Reversed(low, high) =>
      "tr: range-endpoints of '" + Printable(low) + "-" + Printable(high) +
      "' are in reverse collating sequence order\n"
  }

  datatype Strings = Strings(set1: Bytes, set2: Bytes) | Failed(diagnostic: Bytes)

  // -s with two operands translates too.
  predicate Translating(raw: TrCmdRaw)
  {
    !raw.delete && |raw.operands| == 2
  }

  // GNU reads STRING1 and then STRING2, and ends at the first that fails. Translation needs a STRING2 that is
  // not empty, unless STRING1 is empty. `warnings` are all that are printed.
  ghost predicate OperandsRead(raw: TrCmdRaw, warnings: Bytes, strings: Strings)
    requires 1 <= |raw.operands| <= 2
  {
    var operands := raw.operands;
    exists warned: Bytes, first: Reading ::
      SetRead(operands[0], warned, first) &&
      if !first.Expanded? then warnings == warned && strings == Failed(FailureText(operands[0], first))
      else if |operands| == 1 then warnings == warned && strings == Strings(first.bytes, [])
      else
        exists more: Bytes, second: Reading ::
          SetRead(operands[1], more, second) && warnings == warned + more &&
          if !second.Expanded? then strings == Failed(FailureText(operands[1], second))
          else if Translating(raw) && first.bytes != [] && second.bytes == [] then
            strings == Failed("tr: when not truncating set1, string2 must be non-empty\n")
          else strings == Strings(first.bytes, second.bytes)
  }

  // The byte that `byte` becomes: the last place of `byte` in set1 counts, and set2 repeats its last byte.
  ghost predicate Image(set1: Bytes, set2: Bytes, byte: RawByte, image: RawByte)
  {
    if byte !in set1 then image == byte
    else
      |set2| > 0 &&
      exists i | 0 <= i < |set1| ::
        set1[i] == byte && (forall j | i < j < |set1| :: set1[j] != byte) &&
        image == set2[if i < |set2| then i else |set2| - 1]
  }

  // `output` holds the bytes of `input` at `places`, in order.
  ghost predicate Picked(input: Bytes, places: seq<nat>, output: Bytes)
  {
    |output| == |places| &&
    (forall k | 0 <= k < |places| :: places[k] < |input| && output[k] == input[places[k]]) &&
    forall k, l | 0 <= k < l < |places| :: places[k] < places[l]
  }

  // -d: the bytes that are not in set1.
  ghost predicate Deleted(input: Bytes, set1: Bytes, output: Bytes)
  {
    exists places: seq<nat> ::
      Picked(input, places, output) && forall i: nat :: i in places <==> i < |input| && input[i] !in set1
  }

  // -s: of a run of one byte of `repeated`, only the first.
  ghost predicate Squeezed(input: Bytes, repeated: Bytes, output: Bytes)
  {
    exists places: seq<nat> ::
      Picked(input, places, output) &&
      forall i: nat :: i in places <==> i < |input| && (i == 0 || input[i] != input[i - 1] || input[i] !in repeated)
  }

  // Deletion or translation.
  ghost predicate Changed(raw: TrCmdRaw, set1: Bytes, set2: Bytes, input: Bytes, output: Bytes)
  {
    if raw.delete then Deleted(input, set1, output)
    else if Translating(raw) then
      |output| == |input| && forall k | 0 <= k < |input| :: Image(set1, set2, input[k], output[k])
    else output == input
  }

  // The change, then the squeeze with the set of the last operand.
  ghost predicate Filtered(raw: TrCmdRaw, set1: Bytes, set2: Bytes, input: Bytes, output: Bytes)
  {
    exists changed: Bytes ::
      Changed(raw, set1, set2, input, changed) &&
      if raw.squeeze then Squeezed(changed, if |raw.operands| == 2 then set2 else set1, output)
      else output == changed
  }

  ghost function ReadErrorText(read: IOResult<Bytes>): Bytes
  {
    match read
    case Ok(_) => []
    case Err(error) => "tr: read error: " + Utf8.Encode(ErrorReason(error)) + "\n"
  }

  twostate predicate PreparedSpec(raw: TrCmdRaw, io: BenchIO.IO, report: Report)
    reads io.stdinRegion
  {
    if raw.mode != ModeRun then
      io.stdin().bytes == old(io.stdin()).bytes &&
      report == Printed(if raw.mode == ModeHelp then HelpText() else VersionText(), 0)
    else if !(MinOperands(raw) <= |raw.operands| <= MaxOperands(raw)) then
      io.stdin().bytes == old(io.stdin()).bytes && report == Rejected(CountError(raw), 1)
    else
      exists warnings: Bytes, strings: Strings ::
        OperandsRead(raw, warnings, strings) &&
        match strings
        case Failed(diagnostic) =>
          io.stdin().bytes == old(io.stdin()).bytes && report == Rejected(warnings + diagnostic, 1)
        case Strings(set1, set2) =>
          var read := C.ObservedReadStdinResultFields(old(io.stdin()), old(io.trustedStreams()));
          io.stdin().bytes == C.ObservedReadStdinRemainingFields(old(io.stdin()), old(io.trustedStreams())).bytes &&
          exists output: Bytes ::
            Filtered(raw, set1, set2, C.ReadResultData(read), output) &&
            report == Report([Diag(warnings), Out(output), Diag(ReadErrorText(read))], if read.Ok? then 0 else 1)
  }

  twostate predicate Spec(raw: TrCmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdinRegion, io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  }
}
