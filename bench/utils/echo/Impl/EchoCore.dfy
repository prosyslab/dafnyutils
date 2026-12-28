include "../Spec/EchoSpec.dfy"
include "../Proof/EchoProof.dfy"

module EchoCore {
  import BenchIO
  import C = IOContract
  import Proof = EchoProof
  import Sequences
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened Emission
  import opened EchoSchema
  import opened EchoSpec

  // The leading option words and all their letters.
  method LeadingLetters(arguments: seq<string>) returns (count: nat, letters: string)
    ensures LeadingOptions(arguments, count) && letters == Letters(arguments[..count])
  {
    count, letters := 0, "";
    while count < |arguments| && OptionWord(arguments[count])
      invariant count <= |arguments|
      invariant forall i | 0 <= i < count :: OptionWord(arguments[i])
      invariant letters == Letters(arguments[..count])
    {
      assert arguments[..count + 1] == arguments[..count] + [arguments[count]];
      Proof.LettersAppend(arguments[..count], arguments[count]);
      letters := letters + arguments[count][1..];
      count := count + 1;
    }
  }

  method LastEscapeLetterIsOn(letters: string) returns (enabled: bool)
    ensures enabled == EscapesOn(letters)
  {
    enabled := false;
    for i := 0 to |letters|
      invariant enabled == EscapesOn(letters[..i])
    {
      assert letters[..i + 1] == letters[..i] + [letters[i]];
      Proof.EscapesOnAppend(letters[..i], letters[i]);
      if letters[i] == 'e' {
        enabled := true;
      } else if letters[i] == 'E' {
        enabled := false;
      }
    }
    assert letters[..|letters|] == letters;
  }

  // The unit that starts at `lo`: where it ends, what it prints and whether it ends the output.
  method ReadUnit(text: string, lo: nat) returns (hi: nat, piece: Bytes, stops: bool)
    requires lo < |text|
    ensures lo < hi <= |text| && EscapeUnit(text, lo, hi, piece, stops)
  {
    if text[lo] != '\\' || lo + 1 == |text| {
      return lo + 1, Utf8.EncodeChar(text[lo]), false;
    }
    var e := text[lo + 1];
    if e == 'c' {
      return lo + 2, [], true;
    }
    if e == 'x' && lo + 2 < |text| && IsHexDigit(text[lo + 2]) {
      if lo + 3 < |text| && IsHexDigit(text[lo + 3]) {
        return lo + 4, [(HexValue(text[lo + 2]) * 16 + HexValue(text[lo + 3])) as char], false;
      }
      return lo + 3, [HexValue(text[lo + 2]) as char], false;
    }
    if IsOctalDigit(e) {
      var start := if e == '0' then lo + 2 else lo + 1;
      var end, value := start, 0;
      while end < |text| && end - start < 3 && IsOctalDigit(text[end])
        invariant start <= end <= |text| && end - start <= 3
        invariant forall i | start <= i < end :: IsOctalDigit(text[i])
        invariant value == OctalNumber(text[start..end])
      {
        assert text[start..end + 1][..end - start] == text[start..end];
        value := value * 8 + CharToDigit(text[end]);
        end := end + 1;
      }
      return end, [(value % 256) as char], false;
    }
    if e in NamedEscapes {
      return lo + 2, [NamedEscapes[e]], false;
    }
    return lo + 2, ['\\'] + Utf8.EncodeChar(e), false;
  }

  method Unescape(text: string) returns (output: Bytes, stopped: bool)
    ensures Unescaped(text, output, stopped)
  {
    var position: nat := 0;
    output, stopped := [], false;
    ghost var cuts: seq<nat> := [0];
    ghost var pieces: seq<Bytes> := [];
    while position < |text| && !stopped
      invariant |cuts| == |pieces| + 1 && cuts[0] == 0 && cuts[|pieces|] == position <= |text|
      invariant forall i | 0 <= i < |pieces| ::
                  EscapeUnit(text, cuts[i], cuts[i + 1], pieces[i], stopped && i + 1 == |pieces|)
      invariant stopped ==> pieces != []
      invariant output == Sequences.Concat(pieces)
      decreases |text| - position
    {
      var next, piece, stops := ReadUnit(text, position);
      assert (pieces + [piece])[..|pieces|] == pieces;
      cuts, pieces := cuts + [next], pieces + [piece];
      output, position, stopped := output + piece, next, stops;
    }
  }

  method RenderOperands(operands: seq<string>, escapes: bool) returns (output: Bytes, stopped: bool)
    ensures OperandsText(operands, escapes, output, stopped)
  {
    var i := 0;
    output, stopped := [], false;
    ghost var texts: seq<Bytes> := [];
    while i < |operands| && !stopped
      invariant i == |texts| <= |operands|
      invariant forall k | 0 <= k < i :: OperandText(operands[k], escapes, texts[k], stopped && k + 1 == i)
      invariant stopped ==> texts != []
      invariant output == Sequences.Concat(SpaceSeparated(texts))
    {
      var text: Bytes, stops := [], false;
      if escapes {
        text, stops := Unescape(operands[i]);
      } else {
        text := Utf8.Encode(operands[i]);
      }
      assert SpaceSeparated(texts + [text])[..i] == SpaceSeparated(texts);
      output := output + (if i == 0 then text else " " + text);
      texts, i, stopped := texts + [text], i + 1, stops;
    }
  }

  method Prepare(raw: EchoCmdRaw, io: BenchIO.IO) returns (report: Report)
    ensures PreparedSpec(raw, "POSIXLY_CORRECT" in io.env(), report)
  {
    var arguments := raw.arguments;
    var setting := io.GetEnv("POSIXLY_CORRECT");
    var posixlyCorrect := setting.Ok?;
    var readsOptions := !posixlyCorrect || (arguments != [] && arguments[0] == "-n");
    if readsOptions && arguments == ["--help"] {
      return Printed(HelpText(), 0);
    }
    if readsOptions && arguments == ["--version"] {
      return Printed(VersionText(), 0);
    }
    var count: nat, letters := 0, "";
    if readsOptions {
      count, letters := LeadingLetters(arguments);
    }
    assert letters == Letters(arguments[..count]);
    var enabled := LastEscapeLetterIsOn(letters);
    var escapes := posixlyCorrect || enabled;
    var text, stopped := RenderOperands(arguments[count..], escapes);
    report := Printed(text + (if stopped || 'n' in letters then "" else "\n"), 0);
    assert OptionCount(arguments, readsOptions, count);
    assert OperandsPrinted(arguments[count..], escapes, 'n' !in letters, report);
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

  method RunCore(raw: EchoCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.stdoutRegion, io.stderrRegion
    ensures PreparedSpec(raw, "POSIXLY_CORRECT" in old(io.env()), report) && Emitted(io, report, OnWriteError, exit)
  {
    var prepared := Prepare(raw, io);
    exit := Print(prepared, io);
    report := prepared;
  }
}
