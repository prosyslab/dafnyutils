include "../Spec/PrintenvSpec.dfy"

module PrintenvCore {
  import BenchIO
  import C = IOContract
  import CliText
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened Emission
  import opened PrintenvSchema
  import opened PrintenvSpec
  import opened Sequences

  method ListEntries(entries: seq<string>, end: Bytes) returns (output: Bytes)
    ensures output == Listing(entries, end)
  {
    ghost var pieces := seq(|entries|, i requires 0 <= i < |entries| => Utf8.Encode(entries[i]) + end);
    output := [];
    for i := 0 to |entries|
      invariant output == Concat(pieces[..i])
    {
      assert pieces[..i + 1][..i] == pieces[..i];
      output := output + Utf8.Encode(entries[i]) + end;
    }
    assert pieces[..|pieces|] == pieces;
  }

  method SelectValues(entries: seq<string>, name: string, end: Bytes) returns (output: Bytes, found: bool)
    ensures output == Values(entries, name, end)
    ensures found == IsSet(entries, name)
  {
    ghost var pieces := seq(|entries|, i requires 0 <= i < |entries| =>
      if Sets(entries[i], name) then Utf8.Encode(entries[i][|name| + 1..]) + end else []);
    output, found := [], false;
    for i := 0 to |entries|
      invariant output == Concat(pieces[..i])
      invariant found == exists j | 0 <= j < i :: Sets(entries[j], name)
    {
      assert pieces[..i + 1][..i] == pieces[..i];
      if Sets(entries[i], name) {
        output := output + Utf8.Encode(entries[i][|name| + 1..]) + end;
        found := true;
      }
    }
    assert pieces[..|pieces|] == pieces;
  }

  method SelectOperands(entries: seq<string>, names: seq<string>, end: Bytes) returns (output: Bytes, missing: bool)
    ensures output == Selection(entries, names, end)
    ensures missing <==> exists k | 0 <= k < |names| :: !IsSet(entries, names[k])
  {
    ghost var pieces := seq(|names|, k requires 0 <= k < |names| => Values(entries, names[k], end));
    output, missing := [], false;
    for k := 0 to |names|
      invariant output == Concat(pieces[..k])
      invariant missing <==> exists j | 0 <= j < k :: !IsSet(entries, names[j])
    {
      assert pieces[..k + 1][..k] == pieces[..k];
      var values, found := SelectValues(entries, names[k], end);
      output := output + values;
      missing := missing || !found;
    }
    assert pieces[..|pieces|] == pieces;
  }

  method Prepare(raw: PrintenvCmdRaw, io: BenchIO.IO) returns (report: Report)
    ensures PreparedSpec(raw, io, report)
  {
    hide HelpText, VersionText;
    match raw.mode
    case ModeHelp => return Printed(HelpText(), 0);
    case ModeVersion => return Printed(VersionText(), 0);
    case ModeUsage => return Rejected(CliText.TryHelpText("printenv"), FailureExit);
    case ModeRun =>
      var entries := io.GetEnvironment();
      var end := Terminator(raw.nullTerminated);
      if raw.operands == [] {
        var listing := ListEntries(entries, end);
        return Printed(listing, 0);
      }
      var output, missing := SelectOperands(entries, raw.operands, end);
      return Printed(output, if missing then 1 else 0);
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

  method RunCore(raw: PrintenvCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.stdoutRegion, io.stderrRegion
    ensures PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  {
    var prepared := Prepare(raw, io);
    exit := Print(prepared, io);
    report := prepared;
  }
}
