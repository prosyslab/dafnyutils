include "../Spec/PathchkSpec.dfy"
include "../Proof/PathchkProof.dfy"

module PathchkCore {
  import BenchIO
  import C = IOContract
  import Errno = Errnos
  import Quote = StringEscaping
  import Utf8 = Utf8Semantics
  import Proof = PathchkProof
  import opened BenchWorld
  import opened Emission
  import opened PathchkSchema
  import opened PathchkSpec

  // The quoting functions below build from the end of the text in loops, so that a name of any length
  // needs no deep recursion.
  method Encode(text: string) returns (encoded: Bytes)
    ensures encoded == Utf8.Encode(text)
  {
    var i := |text|;
    encoded := [];
    while i > 0
      invariant 0 <= i <= |text|
      invariant encoded == Utf8.Encode(text[i..])
      decreases i
    {
      i := i - 1;
      assert text[i..][1..] == text[i + 1..];
      encoded := Utf8.EncodeChar(text[i]) + encoded;
    }
  }

  method CQuoteBody(bytes: Bytes) returns (quoted: Bytes)
    ensures quoted == Quote.SpecCQuoteBytes(bytes)
  {
    var i := |bytes|;
    quoted := [];
    while i > 0
      invariant 0 <= i <= |bytes|
      invariant quoted == Quote.SpecCQuoteBytes(bytes[i..])
      decreases i
    {
      i := i - 1;
      assert bytes[i..][1..] == bytes[i + 1..];
      var escaped := if bytes[i] == 0 as char then Quote.SpecNulEscape(bytes[i + 1..])
      else Quote.SpecCQuoteByte(bytes[i]);
      quoted := escaped + quoted;
    }
  }

  method ShellCompatibleTail(bytes: Bytes) returns (compatible: bool)
    ensures compatible == Quote.SpecShellCompatibleTail(bytes)
  {
    var i := |bytes|;
    compatible := true;
    while i > 0
      invariant 0 <= i <= |bytes|
      invariant compatible == Quote.SpecShellCompatibleTail(bytes[i..])
      decreases i
    {
      i := i - 1;
      assert bytes[i..][1..] == bytes[i + 1..];
      compatible := Quote.SpecShellCompatibleByte(bytes[i], false, false) && compatible;
    }
  }

  method ShellEscapeTail(bytes: Bytes) returns (plain: Bytes)
    ensures plain == Quote.SpecShellEscapeTail(bytes, false)
  {
    var i := |bytes|;
    plain := "'";
    var active: Bytes := "'";
    while i > 0
      invariant 0 <= i <= |bytes|
      invariant plain == Quote.SpecShellEscapeTail(bytes[i..], false)
      invariant active == Quote.SpecShellEscapeTail(bytes[i..], true)
      decreases i
    {
      i := i - 1;
      assert bytes[i..][1..] == bytes[i + 1..];
      var byte := bytes[i];
      if byte == '\'' {
        plain := "'\\''" + plain;
        active := plain;
      } else if Quote.SpecNeedsAnsiEscape(byte) {
        active := Quote.SpecAnsiEscape(byte) + active;
        plain := "'$'" + active;
      } else {
        plain := [byte] + plain;
        active := "''" + plain;
      }
    }
  }

  method QuoteAf(bytes: Bytes) returns (quoted: Bytes)
    ensures quoted == Quote.SpecQuoteAfBytes(bytes)
  {
    var compatible := true;
    if |bytes| > 0 {
      compatible := ShellCompatibleTail(bytes[1..]);
      compatible := Quote.SpecShellCompatibleByte(bytes[0], true, |bytes| == 1) && compatible;
    }
    if Quote.SpecContainsApostrophe(bytes) && compatible {
      var body := CQuoteBody(bytes);
      quoted := "\"" + body + "\"";
    } else {
      var body := ShellEscapeTail(bytes);
      quoted := "'" + body;
    }
  }

  method QuoteTriggerTail(bytes: Bytes) returns (found: bool)
    ensures found == Quote.SpecHasShellQuoteTriggerTail(bytes)
  {
    var i := |bytes|;
    found := false;
    while i > 0
      invariant 0 <= i <= |bytes|
      invariant found == Quote.SpecHasShellQuoteTriggerTail(bytes[i..])
      decreases i
    {
      i := i - 1;
      assert bytes[i..][1..] == bytes[i + 1..];
      found := Quote.SpecShellQuoteTriggerByte(bytes[i], false, false) || found;
    }
  }

  method QuoteF(bytes: Bytes) returns (quoted: Bytes)
    ensures quoted == Quote.SpecQuoteFBytes(bytes)
  {
    var trigger := false;
    if |bytes| > 0 {
      trigger := QuoteTriggerTail(bytes[1..]);
      trigger := Quote.SpecShellQuoteTriggerByte(bytes[0], true, |bytes| == 1) || trigger;
    }
    if |bytes| == 0 || trigger {
      quoted := QuoteAf(bytes);
    } else {
      quoted := bytes;
    }
  }

  method ScanLeadingHyphen(data: Bytes) returns (found: bool)
    ensures found == LeadingHyphen(data)
  {
    var i := 0;
    while i < |data|
      invariant 0 <= i <= |data|
      invariant forall j: nat | j < i :: data[j] != '-' || (j > 0 && data[j - 1] != '/')
      decreases |data| - i
    {
      if data[i] == '-' && (i == 0 || data[i - 1] == '/') {
        return true;
      }
      i := i + 1;
    }
    return false;
  }

  method ScanPortable(data: Bytes) returns (index: nat)
    ensures index <= |data|
    ensures forall j: nat | j < index :: PortableByte(data[j])
    ensures index < |data| ==> !PortableByte(data[index])
  {
    index := 0;
    while index < |data|
      invariant index <= |data|
      invariant forall j: nat | j < index :: PortableByte(data[j])
      decreases |data| - index
    {
      if !PortableByte(data[index]) {
        return;
      }
      index := index + 1;
    }
  }

  // The first component that is longer than NameMinimum, if there is one.
  method FindLongComponent(data: Bytes) returns (found: bool, start: nat, end: nat)
    ensures found == HasLongComponent(data)
    ensures found ==> LongComponent(data, start, end)
    ensures found ==> forall a: int, b: int :: LongComponent(data, a, b) ==> start <= a
  {
    start := 0;
    end := 0;
    while start < |data|
      invariant 0 <= start <= |data|
      invariant start == 0 || start == |data| || data[start] == '/' || data[start - 1] == '/'
      invariant forall a: int, b: int | a < start :: !LongComponent(data, a, b)
      decreases |data| - start
    {
      if data[start] == '/' {
        start := start + 1;
      } else {
        end := start + 1;
        while end < |data| && data[end] != '/'
          invariant start < end <= |data|
          invariant '/' !in data[start..end]
          decreases |data| - end
        {
          end := end + 1;
        }
        assert Component(data, start, end);
        if end - start > NameMinimum {
          assert LongComponent(data, start, end);
          return true, start, end;
        }
        forall a: int, b: int | a < end
          ensures !LongComponent(data, a, b)
        {
          if LongComponent(data, a, b) && a >= start {
            Proof.ComponentUnique(data, start, end, a, b);
          }
        }
        start := end;
      }
    }
    assert !HasLongComponent(data) by {
      forall a: int, b: int
        ensures !LongComponent(data, a, b)
      {
        assert a < start || !Component(data, a, b);
      }
    }
    return false, 0, 0;
  }

  // The checks of -p on a nonempty name.
  method CheckPortable(path: string, data: Bytes) returns (line: Bytes)
    requires data == Utf8.Encode(path)
    ensures PortableLine(path, line)
  {
    var index := ScanPortable(data);
    if index < |data| {
      var quoted := QuoteAf(data);
      return NonPortableText(data[index], quoted);
    }
    if |data| >= PathMinimum {
      var quoted := QuoteAf(data);
      return LengthText(PathMinimum - 1, |data|, PathSubject(quoted));
    }
    var found, start, end := FindLongComponent(data);
    if found {
      return LengthText(NameMinimum, end - start, ComponentSubject(data[start..end]));
    }
    return [];
  }

  // The default check, which lstat decides.
  method CheckHost(path: string, data: Bytes, io: BenchIO.IO) returns (line: Bytes)
    requires data == Utf8.Encode(path)
    modifies io.statusObservationsRegion
    ensures old(io.statusCursor()) < io.statusCursor()
    ensures exists err: int ::
              Lstat(io.fs(), io.statusObservations(), io.trustedNativeFailures(), old(io.statusCursor()),
                    io.statusCursor(), path, err) &&
              HostLine(path, err, line)
  {
    ghost var call := io.statusCursor();
    var status := io.GetFileStatus(path, false);
    var err := C.ResultErrno(status);
    ghost var value := C.ResultValue(status, DEFAULT_FILE_STATUS);
    assert LstatCall(io.fs(), io.statusObservations(), io.trustedNativeFailures(), call, path, value, err);
    if err == 0 {
      line := [];
    } else if err != Errno.ENOENT || data == [] {
      var name := QuoteF(data);
      var reason := io.GetCLocaleErrnoText(err);
      line := FileErrorText(name, reason);
    } else {
      var found, start, end := FindLongComponent(data);
      if |data| >= PathMinimum || found {
        var quoted := QuoteAf(data);
        line := UnsupportedNameText(quoted);
      } else {
        line := [];
      }
    }
    assert HostLine(path, err, line);
  }

  method CheckName(raw: PathchkCmdRaw, path: string, io: BenchIO.IO) returns (line: Bytes)
    modifies io.statusObservationsRegion
    ensures old(io.statusCursor()) <= io.statusCursor()
    ensures NameLine(raw, path, io.fs(), io.statusObservations(), io.trustedNativeFailures(),
                     old(io.statusCursor()), io.statusCursor(), line)
  {
    var data := Encode(path);
    if raw.extra {
      var found := ScanLeadingHyphen(data);
      if found {
        var quoted := QuoteAf(data);
        return LeadingHyphenText(quoted);
      }
    }
    if (raw.basic || raw.extra) && data == [] {
      return EmptyNameText();
    }
    if raw.basic {
      line := CheckPortable(path, data);
    } else {
      line := CheckHost(path, data, io);
    }
  }

  method CheckNames(raw: PathchkCmdRaw, io: BenchIO.IO) returns (report: Report)
    requires raw.mode.ModeRun? && raw.operands != []
    modifies io.statusObservationsRegion
    ensures PreparedSpec(raw, io, report)
  {
    ghost var first := io.statusCursor();
    var parts: seq<Part> := [];
    var failed := false;
    for i := 0 to |raw.operands|
      invariant first <= io.statusCursor()
      invariant |parts| == i
      invariant forall j | 0 <= j < i ::
          parts[j].Diag? &&
          NameLine(raw, raw.operands[j], io.fs(), io.statusObservations(), io.trustedNativeFailures(),
                   first, io.statusCursor(), parts[j].text)
      invariant failed <==> exists j | 0 <= j < i :: DiagnosticsOf(parts[j]) != []
    {
      ghost var before := io.statusCursor();
      var line := CheckName(raw, raw.operands[i], io);
      forall j | 0 <= j < i
        ensures NameLine(raw, raw.operands[j], io.fs(), io.statusObservations(), io.trustedNativeFailures(),
                         first, io.statusCursor(), parts[j].text)
      {
        Proof.NameLineLater(raw, raw.operands[j], io.fs(), io.statusObservations(), io.trustedNativeFailures(),
                            first, before, first, io.statusCursor(), parts[j].text);
      }
      Proof.NameLineLater(raw, raw.operands[i], io.fs(), io.statusObservations(), io.trustedNativeFailures(),
                          before, io.statusCursor(), first, io.statusCursor(), line);
      assert DiagnosticsOf(Diag(line)) == line;
      parts := parts + [Diag(line)];
      failed := failed || line != [];
    }
    report := Report(parts, if failed then 1 else 0);
  }

  method Prepare(raw: PathchkCmdRaw, io: BenchIO.IO) returns (report: Report)
    modifies io.statusObservationsRegion
    ensures PreparedSpec(raw, io, report)
  {
    match raw.mode
    case ModeHelp => return Printed(HelpText(), 0);
    case ModeVersion => return Printed(VersionText(), 0);
    case ModeRun =>
      if raw.operands == [] {
        return Rejected(MissingOperandText(), 1);
      }
      report := CheckNames(raw, io);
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

  method RunCore(raw: PathchkCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.statusObservationsRegion, io.stdoutRegion, io.stderrRegion
    ensures PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  {
    var prepared := Prepare(raw, io);
    exit := Print(prepared, io);
    report := prepared;
  }
}
