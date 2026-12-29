include "../Spec/FoldSpec.dfy"
include "../Proof/FoldProof.dfy"

module FoldCore {
  import BenchIO
  import C = IOContract
  import Errnos
  import opened BenchWorld
  import opened Emission
  import opened InputFiles
  import opened Sequences
  import opened FoldProof
  import opened FoldSchema
  import opened FoldSpec

  // The value of a width text, read in one pass over it.
  method ParseWidth(text: string) returns (value: Width)
    ensures value == WidthValue(text)
  {
    var start := 0;
    while start < |text| && (text[start] == ' ' || '\t' <= text[start] <= '\r')
      invariant 0 <= start <= |text| && SkipSpace(text) == SkipSpace(text[start..])
    {
      assert text[start..][1..] == text[start + 1..];
      start := start + 1;
    }
    assert SkipSpace(text[start..]) == text[start..];
    if start < |text| && text[start] == '+' {
      assert text[start..][1..] == text[start + 1..];
      start := start + 1;
    }
    var digits := text[start..];
    assert digits == Digits(text);
    var count: nat, i := 0, 0;
    while i < |digits| && '0' <= digits[i] <= '9'
      invariant 0 <= i <= |digits| && AllDigits(digits[..i]) && count == DigitsValue(digits[..i])
    {
      assert digits[..i + 1][..i] == digits[..i];
      count := count * 10 + (digits[i] as int - '0' as int);
      i := i + 1;
    }
    if digits == "" || i < |digits| {
      value := NotANumber;
    } else {
      assert digits[..i] == digits;
      value := if 1 <= count <= 18446744073709551606 then Columns(count) else OutOfRange;
    }
  }

  // The screen line that starts at `start`: it ends before `end`.
  method NextScreen(layout: Layout, text: Bytes, start: nat, carry: Carry) returns (end: nat, next: Carry)
    requires start < |text|
    ensures start < end <= |text|
    ensures ScreenLine(layout, text[start..], carry, text[start..end], next)
  {
    var j, at := start, Position(0, carry.back);
    var blankEnd, blankBack := start, carry.back;
    var folded := false;
    ghost var lineEnd := start;
    while lineEnd < |text| && text[lineEnd] != '\n'
      invariant start <= lineEnd <= |text| && '\n' !in text[start..lineEnd]
    {
      assert text[start..lineEnd + 1] == text[start..lineEnd] + [text[lineEnd]];
      lineEnd := lineEnd + 1;
    }
    ghost var line := text[start..lineEnd];
    ghost var rest := text[start..];
    assert line <= rest && (line == rest || rest[|line|] == '\n');
    while j < |text| && text[j] != '\n' && !folded
      invariant start <= j <= lineEnd
      invariant at == Measure(layout.bytes, text[start..j], carry)
      invariant Fits(layout, line, carry, j - start)
      invariant start <= blankEnd <= j
      invariant blankEnd == start ==> forall i | start <= i < j :: !IsBlank(text[i])
      invariant blankEnd > start ==>
                  IsBlank(text[blankEnd - 1]) && (forall i | blankEnd <= i < j :: !IsBlank(text[i])) &&
                  blankBack == Measure(layout.bytes, line[..blankEnd - start], carry).back
      invariant folded ==> start < j < lineEnd && !Fits(layout, line, carry, j - start + 1)
      decreases |text| - j, !folded
    {
      var byte := text[j];
      assert text[start..j + 1][..j - start] == text[start..j];
      var after := Step(layout.bytes, at, byte, j - start < carry.again);
      assert after == Measure(layout.bytes, text[start..j + 1], carry);
      assert line[..j - start + 1] == text[start..j + 1];
      if j > start && j - start >= carry.again && after.column > layout.width {
        folded := true;
      } else {
        at := after;
        j := j + 1;
        if IsBlank(byte) {
          blankEnd, blankBack := j, at.back;
        }
      }
    }
    ghost var fit := j - start;
    assert line == [] || 1 <= fit <= |line|;
    assert line[..fit] == text[start..j];
    if folded {
      assert LongestFit(layout, line, carry, fit);
      if layout.spaces && blankEnd > start {
        end, next := blankEnd, Carry(j - blankEnd, blankBack);
        assert IsBlank(line[blankEnd - start - 1]);
      } else {
        end, next := j, Carry(0, at.back);
        assert layout.spaces ==> !exists i | 0 <= i < fit :: IsBlank(line[i]) by {
          forall i | 0 <= i < fit && layout.spaces
            ensures !IsBlank(line[i])
          {
            assert line[i] == text[start + i];
          }
        }
      }
      assert FirstCount(layout, line, carry, end - start, next.again);
      assert text[start..end] == line[..end - start];
    } else {
      assert j == lineEnd;
      end := if j < |text| then j + 1 else j;
      next := Carry(0, at.back);
      assert line != [] ==> LongestFit(layout, line, carry, |line|);
      assert FirstCount(layout, line, carry, |line|, 0);
      assert line[..|line|] == line;
      if j < |text| {
        assert line == text[start..j];
        assert text[start..end] == text[start..j] + [text[j]];
        assert text[start..end] == line + "\n";
      } else {
        assert line == rest;
        assert text[start..end] == line;
      }
    }
  }

  method FoldText(layout: Layout, text: Bytes, back: nat)
    returns (output: Bytes, nextBack: nat, ghost screens: seq<Bytes>)
    ensures ScreenLines(layout, text, back, screens, nextBack) && output == Folded(screens)
  {
    hide *;
    var start := 0;
    var carry := Carry(0, back);
    output, screens := [], [];
    ghost var carries := [carry];
    ghost var closed: Bytes := [];
    reveal Folded, Concat;
    while start < |text|
      invariant 0 <= start <= |text|
      invariant Concat(screens) == text[..start]
      invariant |carries| == |screens| + 1 && carries[0] == Carry(0, back) && carries[|screens|] == carry
      invariant forall i: nat | i < |screens| ::
                  |Concat(screens[..i])| <= start &&
                  ScreenLine(layout, text[|Concat(screens[..i])|..], carries[i], screens[i], carries[i + 1])
      invariant closed == Concat(seq(|screens|, i requires 0 <= i < |screens| => Broken(screens[i])))
      invariant start < |text| ==> output == closed
      invariant start == |text| ==> output == Folded(screens)
    {
      var end, next := NextScreen(layout, text, start, carry);
      var screen := text[start..end];
      FoldedStep(screens, screen);
      output := output + (if end < |text| then Broken(screen) else screen);
      closed := closed + Broken(screen);
      assert (screens + [screen])[..|screens|] == screens;
      assert Concat(screens + [screen]) == text[..end];
      forall i: nat | i < |screens + [screen]|
        ensures |Concat((screens + [screen])[..i])| <= end &&
                ScreenLine(layout, text[|Concat((screens + [screen])[..i])|..],
                           (carries + [next])[i], (screens + [screen])[i], (carries + [next])[i + 1])
      {
        if i < |screens| {
          assert (screens + [screen])[..i] == screens[..i];
        }
      }
      screens, carries := screens + [screen], carries + [next];
      start, carry := end, next;
    }
    assert text[..start] == text;
    nextBack := carry.back;
    reveal ScreenLines;
    forall i: nat | i < |screens|
      ensures ScreenLine(layout, Concat(screens[i..]), carries[i], screens[i], carries[i + 1])
    {
      ConcatSplit(screens, i);
      assert text[|Concat(screens[..i])|..] == Concat(screens[i..]);
    }
  }

  method TextBefore(data: Bytes) returns (text: Bytes)
    ensures TextOf(data, text)
  {
    var end := 0;
    while end < |data| && data[end] != '\U{FF}'
      invariant 0 <= end <= |data| && '\U{FF}' !in data[..end]
    {
      assert data[..end + 1] == data[..end] + [data[end]];
      end := end + 1;
    }
    text := data[..end];
    assert end == |data| ==> data[..end] == data;
  }

  method ReadInputs(inputs: seq<Input>, io: BenchIO.IO) returns (results: seq<IOResult<Bytes>>)
    modifies io.stdinRegion
    ensures InputsRead(inputs, io.fs(), io.trustedStreams(), old(io.stdin()), io.stdin(), results)
  {
    results := [];
    ghost var states := [io.stdin()];
    for i := 0 to |inputs|
      invariant |results| == i && |states| == i + 1
      invariant states[0] == old(io.stdin()) && states[i] == io.stdin()
      invariant forall j: nat | j < i ::
          InputRead(inputs[j], io.fs(), io.trustedStreams(), states[j], states[j + 1], results[j])
    {
      var result;
      match inputs[i] {
        case Stdin => result := io.ReadStdin();
        case File(path) => result := io.ReadFile(path);
      }
      results := results + [result];
      states := states + [io.stdin()];
    }
  }

  method Render(
    layout: Layout, inputs: seq<Input>, results: seq<IOResult<Bytes>>, closing: seq<Part>, io: BenchIO.IO
  ) returns (report: Report)
    requires |results| == |inputs|
    ensures RunReport(layout, inputs, results, closing, report)
  {
    hide *;
    ghost var texts: seq<Bytes> := [];
    ghost var backs: seq<nat> := [0];
    var writes: seq<seq<Part>> := [];
    var back := 0;
    var failed := false;
    for i := 0 to |inputs|
      invariant |texts| == i && |writes| == i && |backs| == i + 1 && backs[0] == 0 && backs[i] == back
      invariant failed <==> exists j: nat | j < i :: results[j].Err?
      invariant forall j: nat | j < i ::
          InputWrite(layout, inputs[j], results[j], backs[j], texts[j], writes[j], backs[j + 1])
    {
      var text := TextBefore(C.ReadResultData(results[i]));
      var output, after, screens := FoldText(layout, text, back);
      var diagnostic: Bytes := [];
      if results[i].Err? {
        failed := true;
        var reason := io.GetCLocaleErrnoText(C.IOErrorErrno(results[i].e));
        diagnostic := ReadErrorText(inputs[i], reason);
      }
      var write := [Out(output), Diag(diagnostic)];
      assert InputWrite(layout, inputs[i], results[i], back, text, write, after) by {
        reveal InputWrite, ErrorReason;
      }
      texts, writes, backs := texts + [text], writes + [write], backs + [after];
      back := after;
    }
    report := Report(Concat(writes) + closing, if closing != [] || failed then 1 else 0);
    assert RunReport(layout, inputs, results, closing, report) by {
      reveal RunReport;
    }
  }

  // Reads the inputs and builds everything that the run prints.
  method Prepare(raw: FoldCmdRaw, io: BenchIO.IO) returns (report: Report)
    modifies io.stdinRegion
    ensures PreparedSpec(raw, io, report)
  {
    hide HelpText, VersionText, RunReport, WidthValue;
    var width := 80;
    for i := 0 to |raw.widths|
      modifies {}
      invariant forall j: nat | j < i :: WidthValue(raw.widths[j]).Columns?
      invariant width == if i == 0 then 80 else WidthValue(raw.widths[i - 1]).count
    {
      var value := ParseWidth(raw.widths[i]);
      if !value.Columns? {
        assert FirstRefused(raw.widths, i);
        return Rejected(BadWidthText(raw.widths[i], value.OutOfRange?), 1);
      }
      width := value.count;
    }
    assert !Refuses(raw.widths);
    match raw.mode {
      case ModeHelp => return Printed(HelpText(), 0);
      case ModeVersion => return Printed(VersionText(), 0);
      case ModeRun =>
    }
    var inputs := InputsOf(raw.operands);
    var stdinFile := io.GetStandardFile(StandardInput);
    var closing: seq<Part> := [];
    if Stdin in inputs && stdinFile.Err? && C.IOErrorErrno(stdinFile.e) == Errnos.EBADF {
      var reason := io.GetCLocaleErrnoText(Errnos.EBADF);
      closing := [Diag(CloseInputText(reason))];
    }
    assert closing == ClosingWrites(inputs, stdinFile);
    var results := ReadInputs(inputs, io);
    report := Render(Layout(raw.bytes, raw.spaces, width), inputs, results, closing, io);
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

  method RunCore(raw: FoldCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.stdinRegion, io.stdoutRegion, io.stderrRegion
    ensures PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  {
    var prepared := Prepare(raw, io);
    exit := Print(prepared, io);
    report := prepared;
  }
}
