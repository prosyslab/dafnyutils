include "../Spec/DirnameSpec.dfy"

module DirnameCore {
  import BenchIO
  import C = IOContract
  import PathNames
  import Utf8 = Utf8Semantics
  import opened Emission
  import opened DirnameSchema
  import opened DirnameSpec

  method DirectoryName(path: string) returns (dir: string)
    ensures PathNames.DirnameRelation(path, dir)
  {
    if path == "" {
      return ".";
    }
    var end := |path|;
    while end > 0 && path[end - 1] == '/'
      invariant 0 <= end <= |path|
      invariant PathNames.SlashesOnly(path[end..])
    {
      end := end - 1;
    }
    if end == 0 {
      return "/";
    }
    var start := end - 1;
    while start > 0 && path[start - 1] != '/'
      invariant 0 <= start < end
      invariant '/' !in path[start..end]
    {
      start := start - 1;
    }
    assert PathNames.LastComponentSplit(path, path[..start], path[start..end], path[end..]);
    if start == 0 {
      return ".";
    }
    var cut := start;
    while cut > 0 && path[cut - 1] == '/'
      invariant 0 <= cut <= start
      invariant PathNames.SlashesOnly(path[cut..start])
    {
      cut := cut - 1;
    }
    if cut == 0 {
      return "/";
    }
    dir := path[..cut];
    assert path[..start][|dir|..] == path[cut..start];
    assert PathNames.WithoutTrailingSlashes(path[..start], dir);
  }

  method Prepare(raw: DirnameCmdRaw) returns (report: Report)
    ensures PreparedSpec(raw, report)
  {
    if raw.mode.ModeHelp? {
      return Printed(HelpText(), 0);
    }
    if raw.mode.ModeVersion? {
      return Printed(VersionText(), 0);
    }
    var paths := raw.operands;
    if paths == [] {
      return Rejected(MissingOperandText(), 1);
    }
    var terminator := if raw.zeroTerminated then "\0" else "\n";
    var parts: seq<Part> := [];
    for i := 0 to |paths|
      invariant |parts| == i
      invariant forall j | 0 <= j < i :: OperandPart(paths[j], terminator, parts[j])
    {
      var dir := DirectoryName(paths[i]);
      parts := parts + [Out(Utf8.Encode(dir + terminator))];
    }
    report := Report(parts, 0);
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

  method RunCore(raw: DirnameCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.stdoutRegion, io.stderrRegion
    ensures PreparedSpec(raw, report) && Emitted(io, report, OnWriteError, exit)
  {
    var prepared := Prepare(raw);
    exit := Print(prepared, io);
    report := prepared;
  }
}
