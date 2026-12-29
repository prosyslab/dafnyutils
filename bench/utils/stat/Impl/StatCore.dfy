include "../Spec/StatSpec.dfy"

module StatCore {
  import BenchIO
  import C = IOContract
  import CliText
  import Quote = StringEscaping
  import Sequences
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened CliTypes
  import opened Emission
  import opened StatSchema
  import opened StatSpec

  // The end of the flags, width and precision that start at `start`.
  method ModifierEnd(format: Bytes, start: nat) returns (end: nat)
    requires start <= |format|
    ensures start <= end <= |format|
    ensures Modifiers(format[start..end])
    ensures end < |format| ==> !Modifiers(format[start..end] + [format[end]])
  {
    end := start;
    var dot, width := false, false;
    while end < |format| &&
      (if dot then Digit(format[end])
      else if width then Digit(format[end]) || format[end] == '.'
      else format[end] in "'-+ #I." || Digit(format[end]))
      invariant start <= end <= |format|
      invariant Modifiers(format[start..end])
      invariant dot <==> exists i | start <= i < end :: format[i] == '.'
      invariant width <==> exists i | start <= i < end :: '1' <= format[i] <= '9'
    {
      assert format[start..end + 1] == format[start..end] + [format[end]];
      dot := dot || format[end] == '.';
      width := width || ('1' <= format[end] <= '9');
      end := end + 1;
    }
    if end < |format| {
      var longer := format[start..end] + [format[end]];
      var last := end - start;
      assert longer[last] == format[end];
      if dot && !Digit(format[end]) {
        var at :| start <= at < end && format[at] == '.';
        assert longer[at - start] == '.';
      } else if width && !Digit(format[end]) && format[end] != '.' {
        var at :| start <= at < end && '1' <= format[at] <= '9';
        assert longer[at - start] == format[at];
      }
    }
  }

  // The piece that starts at `start`.
  method NextPiece(format: Bytes, start: nat) returns (piece: Piece, end: nat)
    requires start < |format|
    ensures start < end <= |format|
    ensures PieceAt(format, piece, start, end)
  {
    if format[start] != '%' {
      piece, end := Piece([], [format[start]]), start + 1;
      return;
    }
    var at := ModifierEnd(format, start + 1);
    var prefix := format[start..at];
    assert prefix[1..] == format[start + 1..at];
    if at == |format| {
      piece, end := Piece(prefix, []), at;
    } else if format[at] in "HL" && at + 1 < |format| && format[at + 1] in "dr" {
      piece, end := Piece(prefix, format[at..at + 2]), at + 2;
    } else {
      piece, end := Piece(prefix, [format[at]]), at + 1;
    }
    assert format[start..end] == prefix + piece.conversion;
  }

  method Cut(format: Bytes) returns (pieces: seq<Piece>, ghost cuts: seq<nat>)
    ensures CutAt(format, pieces, cuts)
  {
    hide PieceAt;
    pieces, cuts := [], [0];
    var at: nat := 0;
    while at < |format|
      invariant at <= |format|
      invariant |cuts| == |pieces| + 1 && cuts[0] == 0 && cuts[|pieces|] == at
      invariant forall i | 0 <= i < |pieces| :: PieceAt(format, pieces[i], cuts[i], cuts[i + 1])
    {
      var piece, end := NextPiece(format, at);
      pieces, cuts := pieces + [piece], cuts + [end];
      at := end;
    }
  }

  method FindStop(pieces: seq<Piece>) returns (stop: nat)
    ensures FirstStop(pieces, stop)
  {
    hide LeftOut, Refused;
    stop := 0;
    while stop < |pieces| && !LeftOut(pieces[stop]) && !Refused(pieces[stop])
      invariant stop <= |pieces|
      invariant forall i | 0 <= i < stop :: !LeftOut(pieces[i]) && !Refused(pieces[i])
    {
      stop := stop + 1;
    }
  }

  method Render(pieces: seq<Piece>, status: FileStatus) returns (text: Bytes)
    ensures text == Sequences.Concat(PieceTexts(pieces, status))
  {
    hide PieceText;
    text := [];
    for i := 0 to |pieces|
      invariant text == Sequences.Concat(PieceTexts(pieces[..i], status))
    {
      var next := PieceText(pieces[i], status);
      assert PieceTexts(pieces[..i + 1], status)[..i] == PieceTexts(pieces[..i], status);
      text := text + next;
    }
    assert pieces[..|pieces|] == pieces;
  }

  // The status of one FILE and what it prints.
  method ListOne(path: Path, pieces: seq<Piece>, stop: nat, follow: bool, io: BenchIO.IO)
    returns (answer: IOResult<FileStatus>, parts: seq<Part>)
    requires stop <= |pieces|
    modifies io.statusObservationsRegion
    ensures StatusOf(io.statusObservations(), io.trustedNativeFailures(), io.fs(), path, follow, answer)
    ensures parts == FileParts(path, pieces, stop, answer)
  {
    hide CannotText, InvalidDirectiveText, PieceTexts, Written;
    label before:
    answer := io.GetFileStatus(path, follow);
    assert StatusOf(io.statusObservations(), io.trustedNativeFailures(), io.fs(), path, follow, answer) by {
      reveal StatusOf();
      assert C.GetFileStatusSpec(
          io.statusObservations(), io.trustedNativeFailures(), old@before(io.statusCursor()), io.statusCursor(),
          io.fs(), path, follow, answer.Ok?, C.ResultValue(answer, DEFAULT_FILE_STATUS), C.ResultErrno(answer));
    }
    if answer.Err? {
      var reason := io.GetCLocaleErrnoText(C.ResultErrno(answer));
      var quoted := io.QuoteafPath(path);
      parts := [Diag(CannotText(quoted, reason))];
    } else {
      var text := Render(pieces[..stop], answer.v);
      if stop == |pieces| {
        parts := [Out(text + "\n")];
      } else {
        parts := [Out(text), Diag(InvalidDirectiveText(Written(pieces[stop])))];
      }
    }
  }

  method ListFiles(files: seq<Path>, pieces: seq<Piece>, stop: nat, follow: bool, io: BenchIO.IO)
    returns (listing: Report)
    requires stop <= |pieces|
    modifies io.statusObservationsRegion
    ensures Listed(files, pieces, stop, follow, io.statusObservations(), io.trustedNativeFailures(), io.fs(), listing)
  {
    hide StatusOf, FileParts;
    var parts: seq<Part> := [];
    var failed, ended := false, false;
    ghost var answers: seq<IOResult<FileStatus>> := [];
    ghost var shown: seq<seq<Part>> := [];
    var i := 0;
    while i < |files| && !ended
      invariant 0 <= i <= |files| && |answers| == i && |shown| == i
      invariant forall k | 0 <= k < i ::
                  StatusOf(io.statusObservations(), io.trustedNativeFailures(), io.fs(), files[k], follow, answers[k])
      invariant forall k | 0 <= k < i :: shown[k] == FileParts(files[k], pieces, stop, answers[k])
      invariant parts == Sequences.Concat(shown)
      invariant failed <==> exists k | 0 <= k < i :: answers[k].Err?
      invariant stop == |pieces| ==> !ended
      invariant stop < |pieces| ==> forall k | 0 <= k < i - 1 :: answers[k].Err?
      invariant stop < |pieces| && !ended ==> forall k | 0 <= k < i :: answers[k].Err?
      invariant ended ==> i > 0 && answers[i - 1].Ok?
      decreases |files| - i
    {
      var answer, added := ListOne(files[i], pieces, stop, follow, io);
      assert (shown + [added])[..i] == shown;
      answers, shown, parts := answers + [answer], shown + [added], parts + added;
      failed := failed || answer.Err?;
      ended := stop < |pieces| && answer.Ok?;
      i := i + 1;
    }
    listing := Report(parts, if stop < |pieces| || failed then 1 else 0);
    assert shown == seq(|answers|, k requires 0 <= k < |answers| => FileParts(files[k], pieces, stop, answers[k]));
  }

  method Warning(format: string, io: BenchIO.IO) returns (parts: seq<Part>)
    ensures parts == QuotingWarning(format, io.env())
  {
    parts := [];
    if HoldsPercentN(format) {
      var setting := io.GetEnv("QUOTING_STYLE");
      if setting.Ok? && !CliText.MatchWord(setting.v, QuotingStyles).WordMatched? {
        parts := [Diag("stat: ignoring invalid value of environment variable QUOTING_STYLE: " +
                       Quote.SpecLocaleQuoteBytes(Utf8.Encode(setting.v)) + "\n")];
      }
    }
  }

  method Prepare(raw: StatCmdRaw, io: BenchIO.IO) returns (report: Report)
    modifies io.statusObservationsRegion
    ensures PreparedSpec(raw, io, report)
  {
    hide HelpText, VersionText, MissingOperandText, CliText.NotSupportedText;
    match raw.mode
    case ModeHelp => return Printed(HelpText(), 0);
    case ModeVersion => return Printed(VersionText(), 0);
    case ModeRun =>
      if raw.operands == [] {
        return Rejected(MissingOperandText(), 1);
      }
      if raw.format.None? {
        return Rejected(CliText.NotSupportedText("stat", "output without '--format'"), 1);
      }
      report := Format(raw.format.value, raw, io);
  }

  method Format(format: string, raw: StatCmdRaw, io: BenchIO.IO) returns (report: Report)
    modifies io.statusObservationsRegion
    ensures Formatted(format, raw, io.env(), io.statusObservations(), io.trustedNativeFailures(), io.fs(), report)
  {
    hide CliText.NotSupportedText, CutAt, FirstStop, Listed, QuotingWarning, LeftOut, Written;
    var bytes := Utf8.Encode(format);
    var pieces, cuts := Cut(bytes);
    var stop := FindStop(pieces);
    if stop < |pieces| && LeftOut(pieces[stop]) {
      return Rejected(CliText.NotSupportedText("stat", "directive '" + Written(pieces[stop]) + "'"), 1);
    }
    if "-" in raw.operands {
      return Rejected(CliText.NotSupportedText("stat", "operand '-'"), 1);
    }
    var warning := Warning(format, io);
    assert stop <= |pieces| by { reveal FirstStop(); }
    var listing := ListFiles(raw.operands, pieces, stop, raw.followSymlink, io);
    report := Report(warning + listing.parts, listing.exit);
  }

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
    assert StdoutWritten(old(io.stdout()), io.trustedStreams(), io.stdout(), output, committed, outErr);
    assert StderrWritten(old(io.stderr()), io.trustedStreams(), io.stderr(),
                         ErrorOutput(report.parts, OnWriteError, committed, outErr,
                                     C.CLocaleErrnoTextResult(outErr)), errCommitted, errErr);
  }

  method RunCore(raw: StatCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.statusObservationsRegion, io.stdoutRegion, io.stderrRegion
    ensures PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  {
    var prepared := Prepare(raw, io);
    exit := Print(prepared, io);
    report := prepared;
  }
}
