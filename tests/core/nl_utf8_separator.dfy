include "../../bench/utils/nl/Spec/NlSpec.dfy"

module NlUtf8SeparatorRegression {
  import S = NlSchema
  import N = NlSpec
  import U = Utf8Semantics
  import W = BenchWorld
  import T = CliTypes

  function Command(separator: string, style: string): S.NlCmdRaw
  {
    S.NlCmdRaw(S.ModeRun, T.Some(style), T.None, T.Some(separator), [], [])
  }

  // The first line of the input gets the number 1.
  lemma FirstNumber(raw: S.NlCmdRaw)
    ensures N.NextNumber(raw, []) == 1
  {
    var none: seq<seq<W.RawByte>> := [];
    assert (set j: nat | j < |none| && N.NumbersLine(raw, none[j])) == {};
  }

  // Every separator is encoded without restricting text to byte characters.
  lemma ArbitrarySeparator(separator: string, earlier: seq<seq<W.RawByte>>)
    ensures N.OutputLine(Command(separator, "a"), earlier, "") ==
            N.NumberText("rn", N.NextNumber(Command(separator, "a"), earlier)) + U.Encode(separator) + "\n"
    ensures N.OutputLine(Command(separator, "n"), earlier, "x") ==
            N.Repeat(' ', 6 + |U.Encode(separator)|) + "x\n"
  {
  }

  // An empty separator leaves exactly the six-column number field.
  lemma {:fuel U.Encode, 6, 7} EmptySeparator()
    ensures N.OutputLine(Command("", "t"), [], "x") == "     1x\n"
    ensures N.OutputLine(Command("", "t"), [], "") == "      \n"
  {
    FirstNumber(Command("", "t"));
    assert N.NumberText("rn", 1) == "     1";
  }

  // An ASCII separator preserves its bytes and counts each byte in blank padding.
  lemma {:fuel U.Encode, 6, 7} AsciiSeparator()
    ensures N.OutputLine(Command(": ", "t"), [], "x") == "     1: x\n"
    ensures N.OutputLine(Command(": ", "t"), [], "") == "        \n"
  {
    FirstNumber(Command(": ", "t"));
    assert N.NumberText("rn", 1) == "     1";
  }

  // A Latin separator expands to two UTF-8 bytes on numbered and blank lines.
  lemma {:fuel U.Encode, 6, 7} LatinSeparator()
    ensures N.OutputLine(Command("é", "t"), [], "x") == "     1" + [(0xc3 as char), (0xa9 as char)] + "x\n"
    ensures N.OutputLine(Command("é", "t"), [], "") == "        \n"
  {
    FirstNumber(Command("é", "t"));
    assert N.NumberText("rn", 1) == "     1";
  }

  // A CJK separator uses three bytes even though it is one character.
  lemma {:fuel U.Encode, 6, 7} CjkSeparator()
    ensures N.OutputLine(Command("한", "t"), [], "x") ==
            "     1" + [(0xed as char), (0x95 as char), (0x9c as char)] + "x\n"
    ensures N.OutputLine(Command("한", "t"), [], "") == "         \n"
  {
    FirstNumber(Command("한", "t"));
    assert N.NumberText("rn", 1) == "     1";
  }

  // A non-BMP separator remains representable as four UTF-8 bytes.
  lemma {:fuel U.Encode, 6, 7} NonBmpSeparator()
    ensures N.OutputLine(Command("😀", "t"), [], "x") ==
            "     1" + [(0xf0 as char), (0x9f as char), (0x98 as char), (0x80 as char)] + "x\n"
    ensures N.OutputLine(Command("😀", "t"), [], "") == "          \n"
  {
    FirstNumber(Command("😀", "t"));
    assert N.NumberText("rn", 1) == "     1";
  }

  // Mixed separator text preserves order and sums encoded widths.
  lemma {:fuel U.Encode, 6, 7} MixedSeparator()
    ensures N.OutputLine(Command(":é한😀", "a"), [], "x") ==
            "     1:" + [(0xc3 as char), (0xa9 as char), (0xed as char), (0x95 as char),
                         (0x9c as char), (0xf0 as char), (0x9f as char), (0x98 as char),
                         (0x80 as char)] + "x\n"
    ensures |N.OutputLine(Command(":é한😀", "n"), [], "")| == 17
  {
    FirstNumber(Command(":é한😀", "a"));
    assert U.Encode(":é한😀") ==
           [':' as char, (0xc3 as char), (0xa9 as char), (0xed as char), (0x95 as char),
            (0x9c as char), (0xf0 as char), (0x9f as char), (0x98 as char), (0x80 as char)];
    assert N.NumberText("rn", 1) == "     1";
  }

  // Left and zero-padded number formats fill the same six columns.
  lemma {:fuel U.Encode, 6, 7} NumberFormats()
    ensures N.NumberText("ln", 1) == "1     "
    ensures N.NumberText("rz", 1) == "000001"
  {
  }
}
