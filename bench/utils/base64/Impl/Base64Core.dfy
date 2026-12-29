include "../Spec/Base64Spec.dfy"
include "../Proof/Base64Proof.dfy"

module Base64Core {
  import BenchIO
  import C = IOContract
  import opened BenchWorld
  import opened Emission
  import opened InputFiles
  import opened Sequences
  import opened Base64Proof
  import opened Base64Schema
  import opened Base64Spec

  method ReadNumber(text: string) returns (value: nat)
    ensures value == Value(text)
  {
    value := 0;
    for i := 0 to |text|
      invariant value == Value(text[..i])
    {
      ValueNext(text, i);
      if IsDigit(text[i]) {
        value := value * 10 + (text[i] as int - '0' as int);
      }
    }
    assert text[..|text|] == text;
  }

  // Cuts `text` into pieces of `size` characters, the last one with what is left.
  method Cut(text: Bytes, size: nat) returns (pieces: seq<Bytes>)
    requires size > 0
    ensures text == Concat(pieces) && CutBy(pieces, size)
  {
    pieces := [];
    var at := 0;
    while at < |text|
      invariant 0 <= at <= |text| && text[..at] == Concat(pieces) && CutBy(pieces, size)
      invariant at < |text| ==> forall i | 0 <= i < |pieces| :: |pieces[i]| == size
    {
      var end := if size < |text| - at then at + size else |text|;
      var piece := text[at..end];
      ConcatAdd(pieces, piece);
      assert text[..end] == text[..at] + piece;
      pieces := pieces + [piece];
      at := end;
    }
    assert text[..at] == text;
  }

  method Encode(data: Bytes) returns (encoded: Bytes)
    ensures Encoded(data, encoded)
  {
    var groups := Cut(data, 3);
    encoded := [];
    ghost var quads: seq<Bytes> := [];
    for i := 0 to |groups|
      invariant encoded == Concat(quads) && |quads| == i
      invariant forall k | 0 <= k < i :: quads[k] == Quad(groups[k])
    {
      var quad := Quad(groups[i]);
      ConcatAdd(quads, quad);
      encoded := encoded + quad;
      quads := quads + [quad];
    }
  }

  method Wrap(text: Bytes, width: nat) returns (output: Bytes)
    ensures Wrapped(text, width, output)
  {
    if width == 0 {
      return text;
    }
    var lines := Cut(text, width);
    output := [];
    ghost var ended: seq<Bytes> := [];
    for i := 0 to |lines|
      invariant output == Concat(ended) && |ended| == i
      invariant forall k | 0 <= k < i :: ended[k] == lines[k] + "\n"
    {
      var line := lines[i] + "\n";
      ConcatAdd(ended, line);
      output := output + line;
      ended := ended + [line];
    }
  }

  method Filter(data: Bytes, ignoreGarbage: bool) returns (text: Bytes)
    ensures text == Significant(data, ignoreGarbage)
  {
    text := [];
    for i := 0 to |data|
      invariant text == Significant(data[..i], ignoreGarbage)
    {
      assert data[..i + 1][..i] == data[..i];
      if Read(data[i], ignoreGarbage) {
        text := text + [data[i]];
      }
    }
    assert data[..|data|] == data;
  }

  method TextToDecode(data: Bytes, ignoreGarbage: bool, interrupted: bool) returns (text: Bytes)
    ensures text == DecoderText(data, ignoreGarbage, interrupted)
  {
    if !interrupted {
      text := Filter(data, ignoreGarbage);
      return;
    }
    var buffered := data;
    if ignoreGarbage {
      buffered := Filter(data, true);
    }
    var whole := Filter(buffered[..|buffered| - |buffered| % BufferSize], false);
    text := whole[..|whole| - |whole| % 4];
  }

  method Decode(text: Bytes) returns (output: Bytes, ok: bool)
    ensures Decoded(text, output, ok)
  {
    hide IsQuartet, Given, EndsWell;
    output := [];
    ghost var quartets: seq<Bytes> := [];
    ghost var bytes: seq<Bytes> := [];
    var at := 0;
    while at + 4 <= |text| && IsQuartet(text[at..at + 4])
      invariant 0 <= at <= |text| && text[..at] == Concat(quartets) && output == Concat(bytes)
      invariant |bytes| == |quartets|
      invariant forall i | 0 <= i < |quartets| :: IsQuartet(quartets[i]) && bytes[i] == Given(quartets[i])
    {
      var quartet := text[at..at + 4];
      ConcatAdd(quartets, quartet);
      ConcatAdd(bytes, Given(quartet));
      assert text[..at + 4] == text[..at] + quartet;
      output := output + Given(quartet);
      quartets := quartets + [quartet];
      bytes := bytes + [Given(quartet)];
      at := at + 4;
    }
    var rest := text[at..];
    assert text == text[..at] + rest;
    assert |rest| >= 4 ==> rest[..4] == text[at..at + 4];
    output := output + Given(rest);
    ok := EndsWell(rest);
    reveal Decoded;
  }

  method Convert(raw: Base64CmdRaw, data: Bytes, interrupted: bool) returns (output: Bytes, ok: bool)
    ensures Converted(raw, data, interrupted, output, ok)
  {
    hide Encoded, Wrapped, Decoded, DecoderText, Value;
    if raw.decode {
      var text := TextToDecode(data, raw.ignoreGarbage, interrupted);
      output, ok := Decode(text);
    } else {
      var width := 76;
      if raw.wraps != [] {
        var value := ReadNumber(raw.wraps[|raw.wraps| - 1]);
        width := if value > MaxColumns then 0 else value;
      }
      assert width == Width(raw.wraps);
      var encoded := Encode(data);
      output := Wrap(encoded, width);
      ok := true;
    }
  }

  method Run(raw: Base64CmdRaw, input: Input, io: BenchIO.IO) returns (report: Report, ghost result: IOResult<Bytes>)
    modifies io.stdinRegion
    ensures InputRead(input, old(io.fs()), old(io.trustedStreams()), old(io.stdin()), io.stdin(), result)
    ensures InputReport(raw, input, result, report)
  {
    hide Converted, InputErrorText;
    var read: IOResult<Bytes>;
    match input {
      case Stdin => read := io.ReadStdin();
      case File(path) => read := io.ReadFile(path);
    }
    result := read;
    var output, ok := Convert(raw, C.ReadResultData(read), Interrupted(input, read));
    var diagnostic: Bytes := [];
    if !ok {
      diagnostic := InvalidInputText;
    } else if read.Err? {
      var reason := io.GetCLocaleErrnoText(C.ResultErrno(read));
      diagnostic := InputErrorText(input, read.e, reason);
    }
    report := Report([Out(output), Diag(diagnostic)], if ok && read.Ok? then 0 else 1);
  }

  method Prepare(raw: Base64CmdRaw, io: BenchIO.IO) returns (report: Report)
    modifies io.stdinRegion
    ensures PreparedSpec(raw, io, report)
  {
    hide HelpText, VersionText, InputReport, InputRead, RefusedWrap, InvalidWrapText, ExtraOperandText;
    for i := 0 to |raw.wraps|
      invariant !Refuses(raw.wraps[..i])
    {
      assert raw.wraps[..i + 1] == raw.wraps[..i] + [raw.wraps[i]];
      if RefusedWrap(raw.wraps[i]) {
        return Rejected(InvalidWrapText(raw.wraps[i]), 1);
      }
    }
    assert raw.wraps[..|raw.wraps|] == raw.wraps;
    if raw.mode.ModeHelp? {
      return Printed(HelpText(), 0);
    }
    if raw.mode.ModeVersion? {
      return Printed(VersionText(), 0);
    }
    if |raw.operands| > 1 {
      return Rejected(ExtraOperandText(raw.operands[1]), 1);
    }
    var input := InputsOf(raw.operands)[0];
    ghost var result;
    report, result := Run(raw, input, io);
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

  method RunCore(raw: Base64CmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.stdinRegion, io.stdoutRegion, io.stderrRegion
    ensures PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  {
    var prepared := Prepare(raw, io);
    exit := Print(prepared, io);
    report := prepared;
  }
}
