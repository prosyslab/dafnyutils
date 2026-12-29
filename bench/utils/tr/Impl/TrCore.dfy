include "../Proof/TrProof.dfy"

module TrCore {
  import BenchIO
  import C = IOContract
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened Emission
  import opened Sequences
  import opened TrSchema
  import opened TrSpec
  import opened TrProof

  // The first pass over an operand: the escapes.
  method Unquote(text: Bytes) returns (elements: seq<Element>, warnings: Bytes)
    ensures Unquoted(text, elements, warnings)
  {
    hide *;
    elements, warnings := [], [];
    ghost var cuts: seq<nat> := [0];
    ghost var notes: seq<Bytes> := [];
    var at: nat := 0;
    UnquoteStart(text);
    while at < |text|
      invariant at <= |text| && Unquoting(text, at, cuts, elements, notes, warnings)
      decreases |text| - at
    {
      // A unit has at most four bytes. A slice of the whole rest would be copied for each element.
      var unit := text[at..if |text| - at < 4 then |text| else at + 4];
      UnitPrefix(text[at..], |unit|);
      assert text[at..][..|unit|] == unit;
      var element := UnitElement(unit);
      var note := UnitWarning(unit);
      var next: nat := at + UnitLength(unit);
      UnquoteStep(text, at, cuts, elements, notes, warnings);
      elements, warnings := elements + [element], warnings + note;
      cuts, notes := cuts + [next], notes + [note];
      at := next;
    }
    UnquoteEnd(text, cuts, elements, notes, warnings);
  }

  // The last place where `delimiter` stands before a ']', or -1.
  method LastCloser(elements: seq<Element>, delimiter: RawByte) returns (last: int)
    ensures -1 <= last < |elements|
    ensures last >= 0 ==> Bare(elements, last, delimiter) && Bare(elements, last + 1, ']')
    ensures forall k | last < k < |elements| :: !(Bare(elements, k, delimiter) && Bare(elements, k + 1, ']'))
  {
    last := |elements| - 1;
    while last >= 0 && !(Bare(elements, last, delimiter) && Bare(elements, last + 1, ']'))
      invariant -1 <= last < |elements|
      invariant forall k | last < k < |elements| :: !(Bare(elements, k, delimiter) && Bare(elements, k + 1, ']'))
    {
      last := last - 1;
    }
  }

  // The first place from `from` that ends a repeat, an escape or a ']'. No place before `known` does.
  method NextStop(elements: seq<Element>, from: nat, known: nat) returns (stop: nat)
    requires from <= |elements| && known <= |elements|
    requires forall k | from <= k < known :: !Stops(elements, k)
    ensures from <= stop <= |elements|
    ensures forall k | from <= k < stop :: !Stops(elements, k)
    ensures stop < |elements| ==> Stops(elements, stop)
  {
    stop := if known < from then from else known;
    while stop < |elements| && !elements[stop].escaped && elements[stop].byte != ']'
      invariant from <= stop <= |elements|
      invariant forall k | from <= k < stop :: !Stops(elements, k)
    {
      stop := stop + 1;
    }
  }

  // The second pass over an operand: the constructs.
  method ReadConstructs(elements: seq<Element>) returns (reading: Reading)
    ensures Constructs(elements, reading)
  {
    hide *;
    reveal LeftOutAt, Repeated;
    var bytes: Bytes := [];
    ghost var cuts: seq<nat> := [0];
    ghost var pieces: seq<Bytes> := [];
    var at: nat := 0;
    // The closing pairs are searched once and `stop` only moves forward, so a set is read in linear time.
    var colon := LastCloser(elements, ':');
    var equals := LastCloser(elements, '=');
    var stop: nat := 0;
    ReadingStart(elements);
    while at < |elements|
      invariant at <= |elements| && Expanding(elements, at, cuts, pieces, bytes)
      invariant stop <= |elements| && forall k | at + 3 <= k < stop :: !Stops(elements, k)
      decreases |elements| - at
    {
      var leftOut := false;
      if at + 2 < |elements| && Bare(elements, at, '[') {
        DelimitedByLast(elements, at, colon, equals);
        leftOut := (Bare(elements, at + 1, ':') && at + 2 <= colon) || (Bare(elements, at + 1, '=') && at + 2 <= equals);
        if !leftOut && Bare(elements, at + 2, '*') {
          stop := NextStop(elements, at + 3, stop);
          leftOut := stop < |elements| && !elements[stop].escaped;
          RepeatedAtStop(elements, at, stop);
        }
      }
      assert leftOut == LeftOutAt(elements, at);
      if leftOut {
        ReadingLeftOut(elements, at, cuts, pieces, bytes);
        return LeftOut;
      }
      var range := at + 2 < |elements| && Bare(elements, at + 1, '-');
      if range && elements[at].byte > elements[at + 2].byte {
        ReadingReversed(elements, at, cuts, pieces, bytes);
        return Reversed(elements[at].byte, elements[at + 2].byte);
      }
      var piece := if range then ByteRange(elements[at].byte, elements[at + 2].byte) else [elements[at].byte];
      var next: nat := at + (if range then 3 else 1);
      ReadingStep(elements, at, cuts, pieces, bytes, range, piece);
      bytes := bytes + piece;
      cuts, pieces := cuts + [next], pieces + [piece];
      at := next;
    }
    ReadingEnd(elements, cuts, pieces, bytes);
    return Expanded(bytes);
  }

  method ReadSet(operand: string) returns (warnings: Bytes, reading: Reading)
    ensures SetRead(operand, warnings, reading)
  {
    var elements;
    elements, warnings := Unquote(Utf8.Encode(operand));
    reading := ReadConstructs(elements);
  }

  // Both operands, in the order GNU reads them, and all warnings.
  method ReadOperands(raw: TrCmdRaw) returns (warnings: Bytes, strings: Strings)
    requires 1 <= |raw.operands| <= 2
    ensures OperandsRead(raw, warnings, strings)
  {
    hide *;
    reveal OperandsRead;
    var first;
    warnings, first := ReadSet(raw.operands[0]);
    if !first.Expanded? {
      strings := Failed(FailureText(raw.operands[0], first));
    } else if |raw.operands| == 1 {
      strings := Strings(first.bytes, []);
    } else {
      var more, second := ReadSet(raw.operands[1]);
      warnings := warnings + more;
      if !second.Expanded? {
        strings := Failed(FailureText(raw.operands[1], second));
      } else if Translating(raw) && first.bytes != [] && second.bytes == [] {
        strings := Failed("tr: when not truncating set1, string2 must be non-empty\n");
      } else {
        strings := Strings(first.bytes, second.bytes);
      }
    }
  }

  // For each byte value, whether it is in `bytes`.
  method Members(bytes: Bytes) returns (members: seq<bool>)
    ensures |members| == 256
    ensures forall byte: RawByte :: members[byte as int] <==> byte in bytes
  {
    members := seq(256, code => false);
    for i := 0 to |bytes|
      invariant |members| == 256
      invariant forall byte: RawByte :: members[byte as int] <==> byte in bytes[..i]
    {
      assert bytes[..i + 1] == bytes[..i] + [bytes[i]];
      members := members[bytes[i] as int := true];
    }
    assert bytes[..|bytes|] == bytes;
  }

  // For each byte value, the byte that translation makes of it.
  method Translation(set1: Bytes, set2: Bytes) returns (table: seq<RawByte>)
    requires set1 != [] ==> set2 != []
    ensures |table| == 256
    ensures forall code {:trigger table[code]} | 0 <= code < 256 :: Image(set1, set2, code as char, table[code])
  {
    hide *;
    table := seq(256, code requires 0 <= code < 256 => code as char);
    TranslationStart(set1, set2, table);
    for i := 0 to |set1|
      invariant Tabulated(set1, set2, i, table)
    {
      var image := set2[if i < |set2| then i else |set2| - 1];
      TranslationStep(set1, set2, i, table);
      table := table[set1[i] as int := image];
    }
    TranslationEnd(set1, set2, table);
  }

  method Delete(input: Bytes, set1: Bytes) returns (output: Bytes)
    ensures Deleted(input, set1, output)
  {
    hide *;
    var removed := Members(set1);
    output := [];
    ghost var places: seq<nat> := [];
    PickStart(input);
    for i := 0 to |input|
      invariant Picked(input, places, output) && Below(places, i)
      invariant forall p: nat :: p in places <==> p < i && input[p] !in set1
    {
      if !removed[input[i] as int] {
        PickStep(input, places, output, i);
        output, places := output + [input[i]], places + [i];
      } else {
        BelowNext(places, i);
      }
    }
    DeleteEnd(input, set1, places, output);
  }

  method Squeeze(input: Bytes, repeated: Bytes) returns (output: Bytes)
    ensures Squeezed(input, repeated, output)
  {
    hide *;
    var squeezed := Members(repeated);
    output := [];
    ghost var places: seq<nat> := [];
    PickStart(input);
    for i := 0 to |input|
      invariant Picked(input, places, output) && Below(places, i)
      invariant forall p: nat :: p in places <==> p < i && Survives(input, repeated, p)
    {
      var survives := i == 0 || input[i] != input[i - 1] || !squeezed[input[i] as int];
      assert survives == Survives(input, repeated, i) by { reveal Survives; }
      if survives {
        PickStep(input, places, output, i);
        output, places := output + [input[i]], places + [i];
      } else {
        BelowNext(places, i);
      }
    }
    SqueezeEnd(input, repeated, places, output);
  }

  // The deletion or translation, then the squeeze.
  method Filter(raw: TrCmdRaw, set1: Bytes, set2: Bytes, input: Bytes) returns (output: Bytes)
    requires Translating(raw) && set1 != [] ==> set2 != []
    ensures Filtered(raw, set1, set2, input, output)
  {
    hide *;
    reveal Changed, Filtered;
    var changed := input;
    if raw.delete {
      changed := Delete(input, set1);
    } else if Translating(raw) {
      var table := Translation(set1, set2);
      changed := seq(|input|, k requires 0 <= k < |input| => table[input[k] as int]);
    }
    assert Changed(raw, set1, set2, input, changed);
    output := changed;
    if raw.squeeze {
      output := Squeeze(changed, if |raw.operands| == 2 then set2 else set1);
    }
  }

  method Prepare(raw: TrCmdRaw, io: BenchIO.IO) returns (report: Report)
    modifies io.stdinRegion
    ensures PreparedSpec(raw, io, report)
  {
    hide *;
    reveal PreparedSpec, ReadErrorText, ErrorReason, C.ResultErrno;
    if raw.mode == ModeHelp {
      return Printed(HelpText(), 0);
    }
    if raw.mode == ModeVersion {
      return Printed(VersionText(), 0);
    }
    if !(MinOperands(raw) <= |raw.operands| <= MaxOperands(raw)) {
      return Rejected(CountError(raw), 1);
    }
    assert 1 <= |raw.operands| <= 2 by { reveal MinOperands, MaxOperands; }
    var warnings, strings := ReadOperands(raw);
    if strings.Failed? {
      return Rejected(warnings + strings.diagnostic, 1);
    }
    TranslationHasTarget(raw, warnings, strings);
    var read := io.ReadStdin();
    var output := Filter(raw, strings.set1, strings.set2, C.ReadResultData(read));
    var readError: Bytes := [];
    if read.Err? {
      var reason := io.GetCLocaleErrnoText(C.ResultErrno(read));
      readError := "tr: read error: " + Utf8.Encode(reason) + "\n";
    }
    report := Report([Diag(warnings), Out(output), Diag(readError)], if read.Ok? then 0 else 1);
  }

  // The candidate's writes: standard output, then everything for standard error.
  method Print(report: Report, io: BenchIO.IO) returns (exit: int)
    modifies io.stdoutRegion, io.stderrRegion
    ensures Emitted(io, report, OnWriteError, exit)
  {
    var output := Output(report.parts);
    var committed: nat, outErr, reason := 0, 0, "";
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
    assert StdoutWritten(old(io.stdout()), old(io.trustedStreams()), io.stdout(), output, committed, outErr);
    assert StderrWritten(old(io.stderr()), old(io.trustedStreams()), io.stderr(),
                         ErrorOutput(report.parts, OnWriteError, committed, outErr, C.CLocaleErrnoTextResult(outErr)), errCommitted, errErr);
  }

  method RunCore(raw: TrCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.stdinRegion, io.stdoutRegion, io.stderrRegion
    ensures PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  {
    var prepared := Prepare(raw, io);
    exit := Print(prepared, io);
    report := prepared;
  }
}
