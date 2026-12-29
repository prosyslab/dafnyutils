include "../Spec/PrintfSpec.dfy"
include "../Proof/PrintfProof.dfy"

module PrintfCore {
  import BenchIO
  import C = IOContract
  import Sequences
  import Utf8 = Utf8Semantics
  import Proof = PrintfProof
  import opened BenchWorld
  import opened Emission
  import opened PrintfSchema
  import opened PrintfSpec

  // A unit of the format, or what ends the run.
  datatype Step = Ordinary(end: int, piece: Piece) | Halt(line: Bytes, status: int)

  method SkipRun(data: Bytes, from: int, chars: Bytes) returns (to: int)
    requires 0 <= from <= |data|
    ensures from <= to && Run(data, from, to, chars)
  {
    to := from;
    while to < |data| && data[to] in chars
      invariant from <= to <= |data|
      invariant forall i | from <= i < to :: data[i] in chars
      decreases |data| - to
    {
      to := to + 1;
    }
  }

  // Skips at most `limit` bytes of `chars`.
  method SkipDigits(data: Bytes, from: int, chars: Bytes, limit: nat) returns (to: int)
    requires 0 <= from <= |data|
    ensures from <= to <= from + limit && Span(data, from, to, chars)
    ensures to < from + limit ==> Run(data, from, to, chars)
  {
    to := from;
    while to < |data| && to < from + limit && data[to] in chars
      invariant from <= to <= |data| && to <= from + limit
      invariant forall i | from <= i < to :: data[i] in chars
      decreases |data| - to
    {
      to := to + 1;
    }
  }

  method ReadEscape(data: Bytes, lo: int) returns (step: Step)
    requires 0 <= lo < |data| && data[lo] == '\\'
    ensures step.Ordinary? ==> lo < step.end <= |data| && FormatUnit(data, lo, step.end, step.piece)
    ensures step.Halt? ==> Stops(data, lo, step.line, step.status)
  {
    if lo + 1 == |data| {
      return Ordinary(lo + 1, Text("\\"));
    }
    var e := data[lo + 1];
    if e == 'c' {
      return Halt([], 0);
    }
    if e in NamedEscapes {
      return Ordinary(lo + 2, Text([NamedEscapes[e]]));
    }
    if IsOctalDigit(e) {
      var end := SkipDigits(data, lo + 1, "01234567", 3);
      assert data[lo + 1] in "01234567";
      return Ordinary(end, Text([(Number(data[lo + 1..end], 8) % 256) as char]));
    }
    if e == 'x' {
      var end := SkipDigits(data, lo + 2, HexDigits, 2);
      if end == lo + 2 {
        return Halt(MissingHexText(), 1);
      }
      assert data[lo + 2] in HexDigits;
      return Ordinary(end, Text([(Number(data[lo + 2..end], 16) % 256) as char]));
    }
    if e == 'u' || e == 'U' {
      var width := if e == 'u' then 4 else 8;
      var end := SkipDigits(data, lo + 2, HexDigits, width);
      if end != lo + 2 + width {
        assert !Span(data, lo + 2, lo + 2 + width, HexDigits) by {
          if Span(data, lo + 2, lo + 2 + width, HexDigits) {
            assert data[end] in HexDigits;
          }
        }
        return Halt(MissingHexText(), 1);
      }
      var code := Number(data[lo + 2..end], 16);
      if 0xd800 <= code <= 0xdfff {
        return Halt(InvalidUniversalText(e, HexText(code, width, "0123456789abcdef")), 1);
      }
      return Ordinary(end, Text(UniversalBytes(code)));
    }
    return Ordinary(lo + 2, Text(['\\', e]));
  }

  method ReadArgumentNumber(data: Bytes, from: int) returns (to: int)
    requires 0 <= from <= |data|
    ensures from <= to <= |data| && ArgumentNumber(data, from, to)
  {
    var dollar := SkipRun(data, from, Digits);
    if dollar < |data| && data[dollar] == '$' && exists i | from <= i < dollar :: data[i] != '0' {
      assert Numbered(data, from, dollar);
      return dollar + 1;
    }
    forall other: int
      ensures !Numbered(data, from, other)
    {
      if Numbered(data, from, other) {
        Proof.RunEnd(data, from, dollar, other, Digits);
      }
    }
    return from;
  }

  method ReadWidth(data: Bytes, from: int) returns (to: int)
    requires 0 <= from <= |data|
    ensures from <= to <= |data| && Width(data, from, to)
  {
    if from < |data| && data[from] == '*' {
      to := ReadArgumentNumber(data, from + 1);
    } else {
      to := SkipRun(data, from, Digits);
    }
  }

  method ReadPrecision(data: Bytes, from: int) returns (to: int)
    requires 0 <= from <= |data|
    ensures from <= to <= |data| && Precision(data, from, to)
  {
    if from < |data| && data[from] == '.' {
      to := ReadWidth(data, from + 1);
    } else {
      to := from;
    }
  }

  method ReadDirective(data: Bytes, at: int) returns (conversion: int, starred: bool, valid: bool)
    requires 0 <= at < |data| && data[at] == '%'
    ensures at <= conversion <= |data| && Directive(data, at, conversion, starred, valid)
  {
    var flags := ReadArgumentNumber(data, at + 1);
    if flags < |data| && data[flags] in "bq" {
      conversion, starred, valid := flags, false, true;
      assert AfterNumber(data, flags, conversion, starred, valid);
      return;
    }
    var width := SkipRun(data, flags, "I'-+ #0");
    var precision := ReadWidth(data, width);
    var length := ReadPrecision(data, precision);
    conversion := SkipRun(data, length, "lLhjtz");
    starred := exists i | width <= i < length :: data[i] == '*';
    valid := conversion < |data| && Accepts(data[conversion], data[flags..width], precision < length);
    assert AfterNumber(data, flags, conversion, starred, valid);
  }

  method ReadUnit(data: Bytes, lo: int) returns (step: Step)
    requires 0 <= lo < |data|
    ensures step.Ordinary? ==> lo < step.end <= |data| && FormatUnit(data, lo, step.end, step.piece)
    ensures step.Halt? ==> Stops(data, lo, step.line, step.status)
  {
    if data[lo] == '\\' {
      step := ReadEscape(data, lo);
    } else if data[lo] != '%' {
      step := Ordinary(lo + 1, Text([data[lo]]));
    } else if lo + 1 < |data| && data[lo + 1] == '%' {
      step := Ordinary(lo + 2, Text("%"));
    } else if lo + 1 < |data| && data[lo + 1] == 's' {
      step := Ordinary(lo + 2, StringArgument);
    } else {
      var conversion, starred, valid := ReadDirective(data, lo);
      var directive := DirectiveBytes(data, lo, conversion);
      step := Halt(if starred || valid then UnsupportedConversionText(directive)
                   else InvalidConversionText(directive), 1);
    }
  }

  method ReadFormat(data: Bytes) returns (pieces: seq<Piece>, stopped: bool, line: Bytes, status: int)
    ensures FormatParts(data, pieces, stopped, line, status)
  {
    pieces := [];
    ghost var cuts: seq<int> := [0];
    var position := 0;
    while position < |data|
      invariant 0 <= position <= |data|
      invariant |cuts| == |pieces| + 1 && cuts[0] == 0 && cuts[|pieces|] == position
      invariant forall i | 0 <= i < |pieces| :: FormatUnit(data, cuts[i], cuts[i + 1], pieces[i])
      decreases |data| - position
    {
      var step := ReadUnit(data, position);
      match step
      case Halt(diagnostic, code) =>
        assert Stops(data, cuts[|pieces|], diagnostic, code);
        return pieces, true, diagnostic, code;
      case Ordinary(end, piece) =>
        pieces := pieces + [piece];
        cuts := cuts + [end];
        position := end;
    }
    return pieces, false, [], 0;
  }

  method CountArguments(pieces: seq<Piece>) returns (count: nat)
    ensures count == ArgumentCount(pieces)
  {
    count := 0;
    for i := 0 to |pieces|
      invariant count == ArgumentCount(pieces[..i])
    {
      assert pieces[..i + 1][..i] == pieces[..i];
      if pieces[i].StringArgument? {
        count := count + 1;
      }
    }
    assert pieces[..|pieces|] == pieces;
  }

  method RunPass(pieces: seq<Piece>, arguments: seq<string>, first: nat) returns (output: Bytes)
    ensures output == Pass(pieces, arguments, first)
  {
    ghost var parts: seq<Bytes> :=
      seq(|pieces|, i requires 0 <= i < |pieces| =>
        match pieces[i]
        case Text(bytes) => bytes
        case StringArgument => Argument(arguments, first + ArgumentCount(pieces[..i])));
    assert Pass(pieces, arguments, first) == Sequences.Concat(parts);
    output := [];
    var used: nat := 0;
    for i := 0 to |pieces|
      invariant used == ArgumentCount(pieces[..i])
      invariant output == Sequences.Concat(parts[..i])
    {
      assert pieces[..i + 1][..i] == pieces[..i];
      assert parts[..i + 1][..i] == parts[..i];
      match pieces[i]
      case Text(bytes) =>
        output := output + bytes;
      case StringArgument =>
        var argument := Argument(arguments, first + used);
        output := output + argument;
        used := used + 1;
    }
    assert parts[..|pieces|] == parts;
  }

  method RunPasses(pieces: seq<Piece>, arguments: seq<string>, stopped: bool) returns (output: Bytes)
    ensures output == Passes(pieces, arguments, stopped)
  {
    var taken := CountArguments(pieces);
    var count := PassCount(taken, |arguments|, stopped);
    ghost var passes: seq<Bytes> :=
      seq(count, pass requires 0 <= pass => Pass(pieces, arguments, pass * taken));
    assert Passes(pieces, arguments, stopped) == Sequences.Concat(passes);
    output := [];
    for pass := 0 to count
      invariant output == Sequences.Concat(passes[..pass])
    {
      var printed := RunPass(pieces, arguments, pass * taken);
      assert passes[..pass + 1][..pass] == passes[..pass];
      output := output + printed;
    }
    assert passes[..count] == passes;
  }

  method Format(format: string, arguments: seq<string>) returns (report: Report)
    ensures Formatted(format, arguments, report)
  {
    var data := Utf8.Encode(format);
    var pieces, stopped, line, status := ReadFormat(data);
    var output := RunPasses(pieces, arguments, stopped);
    var taken := CountArguments(pieces);
    var warning: Bytes := [];
    if !stopped && taken == 0 && arguments != [] {
      warning := ExcessArgumentsText(arguments[0]);
    }
    report := Report([Out(output), Diag(line + warning)], status);
  }

  method Prepare(raw: PrintfCmdRaw) returns (report: Report)
    ensures PreparedSpec(raw, report)
  {
    var arguments := raw.arguments;
    if arguments == ["--help"] {
      return Printed(HelpText(), 0);
    }
    if arguments == ["--version"] {
      return Printed(VersionText(), 0);
    }
    var operands := if arguments != [] && arguments[0] == "--" then arguments[1..] else arguments;
    if operands == [] {
      return Rejected(MissingOperandText(), 1);
    }
    report := Format(operands[0], operands[1..]);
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

  method RunCore(raw: PrintfCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.stdoutRegion, io.stderrRegion
    ensures PreparedSpec(raw, report) && Emitted(io, report, OnWriteError, exit)
  {
    var prepared := Prepare(raw);
    exit := Print(prepared, io);
    report := prepared;
  }
}
