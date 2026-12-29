include "../Spec/CsplitSpec.dfy"
include "../Proof/CsplitProof.dfy"

module CsplitCore {
  import BenchIO
  import C = IOContract
  import CliText
  import Decimal
  import Errnos
  import Result = Results
  import Utf8 = Utf8Semantics
  import Proof = CsplitProof
  import opened BenchWorld
  import opened CsplitSchema
  import opened CsplitSpec
  import opened Emission
  import opened InputFiles
  import opened Sequences

  // Numbers

  // Blanks, an optional sign and digits, and nothing else.
  method ReadNumeral(text: string) returns (ok: bool, sign: string, digits: string, value: nat)
    ensures ok ==> Numeral(text, sign, digits) && value == DigitsValue(digits)
    ensures forall s: string, d: string {:trigger Numeral(text, s, d)} | Numeral(text, s, d) :: ok && s == sign && d == digits
  {
    var start := 0;
    while start < |text| && Blank(text[start])
      invariant 0 <= start <= |text|
      invariant forall k | 0 <= k < start :: Blank(text[k])
    {
      start := start + 1;
    }
    var first := start;
    sign := "";
    if first < |text| && (text[first] == '+' || text[first] == '-') {
      sign := [text[first]];
      first := first + 1;
    }
    digits := text[first..];
    value := 0;
    var end := first;
    while end < |text| && Digit(text[end])
      invariant first <= end <= |text|
      invariant forall c | c in text[first..end] :: Digit(c)
      invariant value == DigitsValue(text[first..end])
    {
      assert text[first..end + 1][..end - first] == text[first..end];
      value := 10 * value + (text[end] as int - '0' as int);
      end := end + 1;
    }
    ok := first < |text| && end == |text|;
    if ok {
      assert digits == text[first..end];
      assert text == text[..start] + sign + digits;
      assert forall c | c in text[..start] :: Blank(c);
    }
    forall s: string, d: string | Numeral(text, s, d)
      ensures ok && s == sign && d == digits
    {
      Proof.NumeralShape(text, s, d, start);
      var rest := s + d;
      assert text[start..] == rest;
      assert Digit(d[0]) by {
        assert d[0] in d;
      }
      if s != "" {
        assert rest[0] == s[0] == text[start];
        assert rest[1..] == d;
        assert text[first..] == d;
      } else {
        assert rest == d;
        assert text[start] == d[0];
        assert first == start;
      }
      assert forall k | first <= k < |text| :: text[k] == d[k - first] && d[k - first] in d;
      assert end == |text|;
    }
  }

  // The first -n that GNU refuses, or the number of them, and whether its text is a number.
  method FirstBadDigits(given: seq<DigitsGiven>) returns (bad: nat, numeral: bool)
    ensures bad <= |given|
    ensures forall j | 0 <= j < bad :: DigitsAccepted(given[j].text)
    ensures bad < |given| ==> !DigitsAccepted(given[bad].text) && (numeral <==> IsNumeral(given[bad].text))
  {
    bad, numeral := 0, false;
    while bad < |given|
      invariant bad <= |given|
      invariant forall j | 0 <= j < bad :: DigitsAccepted(given[j].text)
    {
      var ok, sign, digits, value := ReadNumeral(given[bad].text);
      var accepted := ok && value <= if sign == "-" then 0 else 2147483647;
      assert accepted <==> DigitsAccepted(given[bad].text);
      if !accepted {
        numeral := ok;
        return;
      }
      bad := bad + 1;
    }
  }

  // Patterns

  // Why the PATTERN after the accepted ones is not accepted, or its line number.
  method ReadPattern(patterns: seq<string>, numbers: seq<nat>, io: BenchIO.IO) returns (value: nat, fault: Bytes)
    requires |numbers| < |patterns|
    ensures fault != [] ==> Refused(patterns, numbers, fault)
    ensures fault == [] ==> Accepted(patterns, numbers + [value], |numbers|)
  {
    var k := |numbers|;
    var pattern := patterns[k];
    var quoted := io.QuoteArgument(Utf8.Encode(pattern));
    assert quoted == Quoted(pattern);
    var ok, sign, digits, number := ReadNumeral(pattern);
    value := number;
    if LeftOut(patterns, k) {
      fault := LeftOutText(quoted);
    } else if !(ok && sign != "-" && number <= 9223372036854775807) {
      assert forall n: nat :: !LineNumber(pattern, n);
      fault := InvalidPatternText(quoted);
    } else {
      assert LineNumber(pattern, number);
      if number == 0 {
        fault := ZeroLineText(pattern);
      } else if 0 < k && number < numbers[k - 1] {
        fault := SmallerLineText(quoted, numbers[k - 1]);
      } else {
        fault := [];
        assert (numbers + [value])[k] == value;
        assert 0 < k ==> (numbers + [value])[k - 1] == numbers[k - 1];
      }
    }
  }

  method ReadPatterns(patterns: seq<string>, io: BenchIO.IO)
    returns (numbers: seq<nat>, fault: Bytes, warnings: Bytes)
    ensures PatternsRead(patterns, numbers, fault)
    ensures Warned(patterns, numbers, warnings)
  {
    numbers, fault, warnings := [], [], [];
    ghost var lines: seq<Bytes> := [];
    while |numbers| < |patterns| && fault == []
      invariant Proof.Patterns(patterns, numbers, lines) && warnings == Concat(lines)
      invariant fault != [] ==> |numbers| < |patterns| && Refused(patterns, numbers, fault)
      decreases |patterns| - |numbers|, fault == []
    {
      hide Proof.Patterns, Accepted, Refused, SameLineText, Quoted;
      var value;
      value, fault := ReadPattern(patterns, numbers, io);
      if fault == [] {
        var k := |numbers|;
        var line: Bytes := [];
        if 0 < k && value == numbers[k - 1] {
          var quoted := io.QuoteArgument(Utf8.Encode(patterns[k]));
          assert quoted == Quoted(patterns[k]) by {
            reveal Quoted;
          }
          line := SameLineText(quoted);
        }
        Proof.NextPattern(patterns, numbers, lines, value, line);
        Proof.JoinOneMore(lines, line);
        numbers, lines, warnings := numbers + [value], lines + [line], warnings + line;
      }
    }
    Proof.PatternsGive(patterns, numbers, lines, fault);
  }

  // Lines

  // Where line `target` starts, searched from a line that is not after it.
  method Advance(data: Bytes, target: nat, line0: nat, offset0: nat, previous0: nat)
    returns (line: nat, offset: nat, previous: nat)
    requires Proof.Reached(data, line0, offset0) && line0 <= target
    requires 1 < line0 ==> Proof.Reached(data, line0 - 1, previous0) && previous0 < offset0
    ensures Proof.Reached(data, line, offset) && offset0 <= offset && line <= target
    ensures 1 < line ==> Proof.Reached(data, line - 1, previous) && previous < offset
    ensures line < target ==> '\n' !in data[offset..]
  {
    line, offset, previous := line0, offset0, previous0;
    var exhausted := false;
    while line < target && !exhausted
      invariant Proof.Reached(data, line, offset) && offset0 <= offset && line <= target
      invariant 1 < line ==> Proof.Reached(data, line - 1, previous) && previous < offset
      invariant exhausted ==> '\n' !in data[offset..]
      decreases |data| - offset, !exhausted
    {
      var end := offset;
      while end < |data| && data[end] != '\n'
        invariant offset <= end <= |data|
        invariant '\n' !in data[offset..end]
      {
        end := end + 1;
      }
      if end < |data| {
        Proof.NextLine(data, line, offset, end);
        previous, offset, line := offset, end + 1, line + 1;
      } else {
        assert data[offset..end] == data[offset..];
        exhausted := true;
      }
    }
  }

  // `cuts[k]` is where piece k starts.
  method SplitData(data: Bytes, numbers: seq<nat>)
    returns (pieces: seq<Bytes>, missing: Missing, closedFirst: bool, cuts: seq<nat>)
    requires forall k: nat {:trigger numbers[k]} | k < |numbers| :: 0 < numbers[k] && (k == 0 || numbers[k - 1] <= numbers[k])
    ensures Split(data, numbers, pieces, missing)
    ensures closedFirst == ClosedFirst(data, missing)
    ensures |pieces| <= |cuts|
    ensures forall k: nat {:trigger cuts[k]} | 0 < k < |pieces| ::
              k <= |numbers| && LineOffset(data, numbers[k - 1], cuts[k])
  {
    pieces, missing, closedFirst := [], AllFound, false;
    cuts := [0];
    var line: nat, offset: nat, previous: nat := 1, 0, 0;
    var start: nat := 0;
    while |pieces| < |numbers|
      invariant missing == AllFound && !closedFirst
      invariant Proof.Cut(data, numbers, pieces, cuts) && cuts[|pieces|] == start == offset
      invariant Proof.Reached(data, line, offset)
      invariant 1 < line ==> Proof.Reached(data, line - 1, previous) && previous < offset
      invariant |pieces| == 0 ==> line == 1
      invariant 0 < |pieces| ==> line <= numbers[|pieces| - 1]
    {
      hide LineOffset, ClosedFirst, Proof.Cut, Proof.Reached;
      var target := numbers[|pieces|];
      assert 0 < target && line <= target by {
        reveal Proof.Reached;
      }
      line, offset, previous := Advance(data, target, line, offset, previous);
      if !(line == target && offset < |data|) {
        closedFirst := 1 < target && (line == target || (line == target - 1 && offset < |data|));
        Proof.Exhausted(data, target, line, offset, previous);
        missing := NoLine(target);
        break;
      }
      assert LineOffset(data, target, offset) by {
        Proof.ReachedIsOffset(data, line, offset);
      }
      Proof.NextCut(data, numbers, pieces, cuts, offset);
      pieces := pieces + [data[start..offset]];
      cuts := cuts + [offset];
      start := offset;
    }
    Proof.LastCut(data, numbers, pieces, cuts, missing);
    pieces := pieces + [data[start..]];
  }

  // Buffers of GNU

  // How far GNU has read with its buffer from `start`.
  method ReadBuffer(data: Bytes, start: nat, held: nat) returns (end: nat)
    requires start <= |data|
    ensures BufferRead(data, start, held, end) && start + held <= end
    ensures |data| <= end || '\n' in data[start..end]
  {
    var newline := start;
    while newline < |data| && data[newline] != '\n'
      invariant start <= newline <= |data|
      invariant '\n' !in data[start..newline]
    {
      newline := newline + 1;
    }
    var first := if held <= FirstRead then FirstRead + 1 else held + 1;
    var size := first;
    ghost var growth: nat := 0;
    end := start + size - 1;
    while end < |data| && end <= newline
      invariant size == BufferSize(first, growth) && end == start + size - 1
      invariant growth == 0 ||
                var before := start + BufferSize(first, growth - 1) - 1; before < |data| && '\n' !in data[start..before]
      decreases |data| - end
    {
      assert '\n' !in data[start..end] by {
        assert data[start..end] <= data[start..newline];
      }
      size := size + size / 2;
      growth := growth + 1;
      end := start + size - 1;
    }
    if end < |data| {
      assert data[start..end][newline - start] == '\n';
    }
  }

  // The start of the buffer with which GNU reaches the end of the data.
  method LastBuffer(data: Bytes) returns (start: nat, ghost end: nat)
    ensures Buffer(data, start, end) && |data| <= end
  {
    start := 0;
    var reached := ReadBuffer(data, 0, 0);
    while reached < |data|
      invariant start <= |data| && start <= reached && Buffer(data, start, reached)
      invariant reached < |data| ==> '\n' in data[start..reached]
      decreases |data| - start
    {
      var next := reached;
      while data[next - 1] != '\n'
        invariant start < next <= reached && '\n' in data[start..next]
        invariant '\n' !in data[next..reached]
        decreases next
      {
        assert data[start..next] == data[start..next - 1] + [data[next - 1]];
        assert data[next - 1..reached] == [data[next - 1]] + data[next..reached];
        next := next - 1;
      }
      var further := ReadBuffer(data, next, reached - next);
      assert Buffer(data, next, further);
      start, reached := next, further;
    }
    end := reached;
  }

  // Files

  // The identity of the input file, if the system tells it.
  method InputKey(input: Input, stdinFile: IOResult<StandardFile>, ghost calls: Calls, io: BenchIO.IO)
    returns (known: bool, key: HostInodeKey)
    requires calls == Calls(io.statusObservations(), io.trustedNativeFailures())
    modifies io.statusObservationsRegion
    ensures InputFile(calls, old(io.fs()), stdinFile, input, known, key)
  {
    known, key := false, HostInodeKey(0, 0);
    match input
    case Stdin =>
      if stdinFile.Ok? {
        known, key := true, stdinFile.v.hostKey;
      }
    case File(path) =>
      ghost var ordinal := io.statusCursor();
      var status := io.GetFileStatus(path, true);
      assert C.GetFileStatusSpec(calls.times, calls.failures, ordinal, io.statusCursor(), io.fs(), path, true,
                                 status.Ok?, C.ResultValue(status, DEFAULT_FILE_STATUS), C.ResultErrno(status));
      assert StatusOf(calls, io.fs(), path, status.Ok?, C.ResultValue(status, DEFAULT_FILE_STATUS),
                      C.ResultErrno(status));
      if status.Ok? {
        known, key := true, status.v.hostKey;
      }
  }

  method OutputIsInput(
    name: Path, input: Input, stdinFile: IOResult<StandardFile>, known: bool, key: HostInodeKey, ghost calls: Calls,
    io: BenchIO.IO)
    returns (same: bool)
    requires calls == Calls(io.statusObservations(), io.trustedNativeFailures())
    requires InputFile(calls, io.fs(), stdinFile, input, known, key)
    modifies io.statusObservationsRegion
    ensures IsInput(calls, old(io.fs()), stdinFile, input, name, same)
  {
    hide InputFile;
    ghost var ordinal := io.statusCursor();
    var status := io.GetFileStatus(name, true);
    ghost var value, err := C.ResultValue(status, DEFAULT_FILE_STATUS), C.ResultErrno(status);
    assert C.GetFileStatusSpec(
        calls.times, calls.failures, ordinal, io.statusCursor(), io.fs(), name, true, status.Ok?, value, err);
    assert StatusOf(calls, io.fs(), name, status.Ok?, value, err);
    same := status.Ok? && status.v.kind.RegularKind? && known && status.v.hostKey == key;
  }

  method FindClash(
    input: Input, stdinFile: IOResult<StandardFile>, known: bool, key: HostInodeKey, size: nat, count: nat,
    ghost calls: Calls, io: BenchIO.IO)
    returns (clash: nat)
    requires 1 <= count
    requires calls == Calls(io.statusObservations(), io.trustedNativeFailures())
    requires InputFile(calls, io.fs(), stdinFile, input, known, key)
    modifies io.statusObservationsRegion
    ensures Clash(calls, old(io.fs()), stdinFile, input, size, count, clash) && clash <= count
  {
    hide InputFile, IsInput;
    clash := count;
    if size > FirstRead {
      var j := 1;
      var found := false;
      while j < count && !found
        invariant 1 <= j <= count
        invariant forall i: nat {:trigger OutputName(i)} | 1 <= i < j ::
                    IsInput(calls, io.fs(), stdinFile, input, OutputName(i), false)
        invariant found ==> j < count && IsInput(calls, io.fs(), stdinFile, input, OutputName(j), true)
        decreases count - j, !found
      {
        var same := OutputIsInput(OutputName(j), input, stdinFile, known, key, calls, io);
        if same {
          found := true;
        } else {
          j := j + 1;
        }
      }
      clash := j;
    }
  }

  // Outputs

  method WritePieces(pieces: seq<Bytes>, ghost writer: Writer, io: BenchIO.IO)
    returns (written: nat, errno: int, stage: FileWriteStage, committed: nat, ghost writes: seq<Write>)
    requires pieces != []
    requires writer == Writer(io.umask(), io.now(), io.credentials(), io.trustedFilesystem())
    modifies io.fsRegion
    ensures Written(writer, old(io.fs()), pieces, writes)
    ensures written == |writes| && writes[|writes| - 1] == Write(io.fs(), errno, committed, stage)
  {
    written, errno, stage, committed := 0, 0, WriteSucceeded, 0;
    writes := [];
    while written < |pieces| && errno == 0
      invariant |writes| == written <= |pieces|
      invariant forall i: nat {:trigger writes[i]} | i < |writes| ::
                  WriteMade(writer, if i == 0 then old(io.fs()) else writes[i - 1].after, OutputName(i), pieces[i], writes[i])
      invariant forall i: nat {:trigger writes[i]} | i < |writes| - 1 :: writes[i].err == 0
      invariant written == 0 ==> errno == 0 && io.fs() == old(io.fs())
      invariant 0 < written ==> writes[written - 1] == Write(io.fs(), errno, committed, stage)
      decreases |pieces| - written
    {
      hide C.WriteFileSpec;
      ghost var before := io.fs();
      var name := OutputName(written);
      var result := io.WriteFile(name, pieces[written]);
      errno, stage, committed := C.ResultErrno(result), C.WriteResultStage(result), C.WriteResultCommitted(result);
      ghost var write := Write(io.fs(), errno, committed, stage);
      assert WriteMade(writer, before, name, pieces[written], write) by {
        reveal C.WriteFileSpec;
      }
      writes := writes + [write];
      written := written + 1;
    }
  }

  // Removes the `created` outputs, the newest first.
  method RemoveCreated(created: nat, ghost writer: Writer, ghost calls: Calls, io: BenchIO.IO) returns (notes: seq<Part>)
    requires writer.now == io.now() && calls.failures == io.trustedNativeFailures()
    modifies io.fsRegion
    ensures Removed(writer, calls, created, old(io.fs()), io.fs(), notes)
  {
    notes := [];
    ghost var states := [io.fs()];
    while |notes| < created
      invariant |notes| <= created && |states| == |notes| + 1
      invariant states[0] == old(io.fs()) && states[|notes|] == io.fs()
      invariant forall j: nat {:trigger notes[j]} | j < |notes| ::
                  Removal(writer, calls, states[j], OutputName(created - 1 - j), states[j + 1], notes[j])
      decreases created - |notes|
    {
      hide C.DeletePathSpec;
      ghost var before := io.fs();
      var name := OutputName(created - 1 - |notes|);
      var result := io.DeletePath(name);
      var text: Bytes := [];
      if result.Err? && C.IOErrorErrno(result.e) != Errnos.ENOENT {
        var reason := io.GetCLocaleErrnoText(C.IOErrorErrno(result.e));
        text := RemoveErrorText(name, reason);
      }
      assert Removal(writer, calls, before, name, io.fs(), Diag(text));
      notes := notes + [Diag(text)];
      states := states + [io.fs()];
    }
  }

  method PieceCounts(pieces: seq<Bytes>) returns (counts: seq<Part>)
    ensures Counted(pieces, counts)
  {
    counts := [];
    while |counts| < |pieces|
      invariant |counts| <= |pieces|
      invariant forall i: nat {:trigger counts[i]} | i < |counts| :: counts[i] == Out(CountText(|pieces[i]|))
      decreases |pieces| - |counts|
    {
      counts := counts + [Out(CountText(|pieces[|counts|]|))];
    }
  }

  // Writes the pieces, removes them again if anything failed and tells what to print.
  method Produce(
    pieces: seq<Bytes>, missing: Missing, closedFirst: bool, input: Input, read: IOResult<Bytes>, ghost text: Bytes,
    warnings: Bytes, ghost writer: Writer, ghost calls: Calls, io: BenchIO.IO)
    returns (report: Report)
    requires pieces != [] && closedFirst == ClosedFirst(text, missing)
    requires writer == Writer(io.umask(), io.now(), io.credentials(), io.trustedFilesystem())
    requires calls.failures == io.trustedNativeFailures()
    modifies io.fsRegion
    ensures Produced(writer, calls, old(io.fs()), input, read, text, pieces, missing, warnings, io.fs(), report)
  {
    hide ClosedFirst;
    var broke := Broke(input, read);
    ghost var writes;
    var written, errno, stage, committed;
    written, errno, stage, committed, writes := WritePieces(pieces, writer, io);
    ghost var made := io.fs();
    var closed: nat := if errno == 0 then written else written - 1;
    var counts := PieceCounts(pieces[..closed]);
    var parts := Messages(pieces, missing, closedFirst, input, read, text, written, errno, stage, committed, writes,
                          counts, io);
    var failed := errno != 0 || missing.NoLine? || read.Err?;
    var created: nat := if !failed then 0 else if errno != 0 && stage == WriteOpenFailed then closed else written;
    var notes := RemoveCreated(created, writer, calls, io);
    report := Report([Diag(warnings)] + parts + notes, if failed then 1 else 0);
  }

  // What is printed for the pieces.
  method Messages(
    pieces: seq<Bytes>, missing: Missing, closedFirst: bool, input: Input, read: IOResult<Bytes>, ghost text: Bytes,
    written: nat, errno: int, stage: FileWriteStage, committed: nat, ghost writes: seq<Write>, counts: seq<Part>,
    io: BenchIO.IO)
    returns (parts: seq<Part>)
    requires 0 < written == |writes| <= |pieces| && closedFirst == ClosedFirst(text, missing)
    requires writes[written - 1].err == errno && writes[written - 1].stage == stage
    requires writes[written - 1].committed == committed
    requires |counts| == if errno == 0 then written else written - 1
    requires errno == 0 ==> written == |pieces|
    ensures Printing(input, read, text, pieces, missing, writes, counts, parts)
  {
    hide ClosedFirst, Quoted;
    var broke := Broke(input, read);
    var end: Bytes := [];
    if broke {
      var reason := io.GetCLocaleErrnoText(C.IOErrorErrno(read.e));
      end := ReadErrorText(reason);
    } else if missing.NoLine? {
      var quoted := io.QuoteArgument(Utf8.Encode(Decimal.NatText(missing.line)));
      assert quoted == Quoted(Decimal.NatText(missing.line)) by {
        reveal Quoted;
      }
      end := OutOfRangeText(quoted);
    }
    if errno != 0 {
      var piece := pieces[written - 1];
      var early := stage == WriteFailed && committed + HeldForClose(piece) < |piece|;
      var name := OutputName(written - 1);
      var named := Utf8.Encode(name);
      if early {
        named := io.QuoteafPath(name);
      }
      var reason := io.GetCLocaleErrnoText(errno);
      var reported: seq<Part> :=
        if written == |pieces| && stage != WriteOpenFailed && !early && !closedFirst then [Diag(end)] else [];
      parts := counts + reported + [Diag(PieceErrorText(named, early, reason))];
    } else if broke {
      parts := if closedFirst then counts + [Diag(end)]
      else counts[..|counts| - 1] + [Diag(end), counts[|counts| - 1]];
    } else if missing.NoLine? {
      parts := [Diag(end)] + counts;
    } else {
      parts := counts;
      if read.Err? {
        var reason := io.GetCLocaleErrnoText(C.IOErrorErrno(read.e));
        parts := counts + [Diag(ReadErrorText(reason))];
      }
    }
  }

  // The run

  // With a PATTERN that is not accepted, FILE is still opened first.
  method Decline(input: Input, diagnostics: Bytes, io: BenchIO.IO) returns (report: Report)
    modifies io.stdinRegion
    ensures io.stdin().bytes == old(io.stdin()).bytes
    ensures Declined(old(io.fs()), old(io.trustedStreams()), old(io.stdin()), input, diagnostics, report)
  {
    report := Rejected(diagnostics, 1);
    if input.File? {
      var probed := io.ProbeReadFile(input.path);
      if C.ReadResultStage(probed) == OpenFailed {
        var quoted := io.QuoteafPath(input.path);
        var reason := io.GetCLocaleErrnoText(C.IOErrorErrno(probed.e));
        report := Rejected(OpenErrorText(quoted, reason), 1);
      }
    }
  }

  // The complete lines at the start of `data`.
  method CompleteLines(data: Bytes) returns (text: Bytes)
    ensures |text| <= |data| && text == data[..|text|]
    ensures (text == [] || text[|text| - 1] == '\n') && '\n' !in data[|text|..]
  {
    var end := |data|;
    while end > 0 && data[end - 1] != '\n'
      invariant 0 <= end <= |data|
      invariant '\n' !in data[end..]
    {
      end := end - 1;
    }
    text := data[..end];
  }

  method Run(input: Input, numbers: seq<nat>, warnings: Bytes, io: BenchIO.IO) returns (report: Report)
    requires forall k: nat {:trigger numbers[k]} | k < |numbers| :: 0 < numbers[k] && (k == 0 || numbers[k - 1] <= numbers[k])
    modifies io.fsRegion, io.stdinRegion, io.statusObservationsRegion
    ensures SplitRun(
              Writer(old(io.umask()), old(io.now()), old(io.credentials()), old(io.trustedFilesystem())),
              Calls(io.statusObservations(), old(io.trustedNativeFailures())), old(io.trustedStreams()),
              C.ObservedStandardFileResultFields(
                old(io.stdin()), old(io.stdout()), old(io.stderr()), old(io.trustedStreams()), StandardInput),
              old(io.fs()), old(io.stdin()), input, numbers, warnings, io.stdin(), io.fs(), report)
  {
    hide IsInput, Taken, Usable, Split, Clash, Loses, Produced, SplitRun, ClosedFirst;
    ghost var writer := Writer(io.umask(), io.now(), io.credentials(), io.trustedFilesystem());
    ghost var calls := Calls(io.statusObservations(), io.trustedNativeFailures());
    ghost var fs, before, streams := io.fs(), io.stdin(), io.trustedStreams();
    var stdinFile := io.GetStandardFile(StandardInput);
    var known, key := InputKey(input, stdinFile, calls, io);
    var overwritten := OutputIsInput(OutputName(0), input, stdinFile, known, key, calls, io);
    var read: IOResult<Bytes> := Result.Ok([]);
    var probed: IOResult<Bytes> := Result.Ok([]);
    ghost var taken := before;
    if overwritten {
      if input.File? {
        probed := io.ProbeReadFile(input.path);
      }
    } else {
      match input {
        case Stdin => read := io.ReadStdin();
        case File(path) => read := io.ReadFile(path);
      }
      probed := read;
      taken := io.stdin();
    }
    assert Taken(fs, streams, input, overwritten, before, taken, read) by {
      reveal Taken;
    }
    assert input.File? ==>
        probed == if overwritten then C.ObservedOpenReadFileResultFields(fs, before, streams, input.path) else read;
    if input.File? && C.ReadResultStage(probed) == OpenFailed {
      var quoted := io.QuoteafPath(input.path);
      var reason := io.GetCLocaleErrnoText(C.IOErrorErrno(probed.e));
      report := Rejected(OpenErrorText(quoted, reason), 1);
      Proof.NotOpened(writer, calls, streams, stdinFile, fs, before, input, numbers, warnings, io.stdin(), io.fs(),
                      report, overwritten, read, taken);
      return;
    }
    var data := C.ReadResultData(read);
    var text := data;
    if Broke(input, read) {
      text := CompleteLines(data);
    }
    assert Usable(input, read, text) by {
      reveal Usable;
    }
    var pieces, missing, closedFirst, cuts := SplitData(text, numbers);
    assert 0 < |pieces| by {
      reveal Split;
    }
    var clash := FindClash(input, stdinFile, known, key, |data|, |pieces|, calls, io);
    var lost := false;
    if clash < |pieces| {
      assert 0 < clash by {
        reveal Clash;
      }
      var start, end := LastBuffer(text);
      lost := cuts[clash] < start;
      assert LineOffset(text, numbers[clash - 1], cuts[clash]);
    }
    assert Loses(text, numbers, |pieces|, clash, lost) by {
      reveal Loses;
    }
    if lost {
      var quoted := io.QuoteafPath(OutputName(clash));
      report := Rejected(warnings + ClashText(quoted), 1);
    } else {
      report := Produce(pieces, missing, closedFirst, input, read, text, warnings, writer, calls, io);
    }
    Proof.Opened(writer, calls, streams, stdinFile, fs, before, input, numbers, warnings, io.stdin(), io.fs(), report,
                 overwritten, read, taken, text, pieces, missing, clash, lost);
  }

  method Prepare(raw: CsplitCmdRaw, io: BenchIO.IO) returns (report: Report)
    modifies io.fsRegion, io.stdinRegion, io.statusObservationsRegion
    ensures PreparedSpec(raw, io, report)
  {
    hide HelpText, VersionText, SplitRun, Declined, PatternsRead, Warned;
    var bad, numeral := FirstBadDigits(raw.digits);
    if bad < |raw.digits| {
      var quoted := io.QuoteArgument(Utf8.Encode(raw.digits[bad].text));
      report := Rejected(InvalidDigitsText(quoted, numeral), 1);
      assert raw.digits[bad] in raw.digits;
      assert BadDigits(raw.digits, report);
      return;
    }
    if !raw.mode.ModeRun? {
      return Printed(Utf8.Encode(if raw.mode.ModeHelp? then HelpText else VersionText), 0);
    }
    if raw.digits != [] {
      return Rejected(CliText.UnsupportedOptionText("csplit", raw.digits[0].option), 1);
    }
    if raw.operands == [] {
      return Rejected(MissingInputText(), 1);
    }
    if |raw.operands| == 1 {
      var quoted := io.QuoteArgument(Utf8.Encode(raw.operands[0]));
      return Rejected(MissingPatternText(quoted), 1);
    }
    var input := InputOf(raw.operands[0]);
    var patterns := raw.operands[1..];
    var numbers, fault, warnings := ReadPatterns(patterns, io);
    if fault != [] {
      report := Decline(input, warnings + fault, io);
    } else {
      Proof.NumbersOrdered(patterns, numbers, fault);
      report := Run(input, numbers, warnings, io);
    }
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

  method RunCore(raw: CsplitCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.fsRegion, io.stdinRegion, io.statusObservationsRegion, io.stdoutRegion, io.stderrRegion
    ensures PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  {
    var prepared := Prepare(raw, io);
    exit := Print(prepared, io);
    report := prepared;
  }
}
