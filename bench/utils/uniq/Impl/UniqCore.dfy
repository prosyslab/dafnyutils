include "../Spec/UniqSpec.dfy"
include "../Proof/UniqProof.dfy"

module UniqCore {
  import BenchIO
  import C = IOContract
  import CliText
  import opened BenchWorld
  import opened Emission
  import opened InputFiles
  import opened Sequences
  import opened UniqSchema
  import opened UniqSpec
  import Proof = UniqProof

  method SplitLines(data: Bytes, failed: bool) returns (lines: seq<Bytes>)
    ensures LinesRead(data, failed, lines)
  {
    var ended: seq<Bytes> := [];
    var rest: Bytes := [];
    for i := 0 to |data|
      invariant data[..i] == Terminated(ended) + rest
      invariant '\n' !in rest && forall line <- ended :: '\n' !in line
    {
      assert data[..i + 1] == data[..i] + [data[i]];
      if data[i] == '\n' {
        Proof.TerminatedAppend(ended, rest);
        ended := ended + [rest];
        rest := [];
      } else {
        rest := rest + [data[i]];
      }
    }
    assert data[..|data|] == data;
    lines := ended + if rest == [] || failed then [] else [rest];
  }

  method ComparisonStart(line: Bytes, fields: nat) returns (start: nat)
    ensures ComparisonStartsAt(line, fields, start)
  {
    start := 0;
    var count: nat := 0;
    assert FieldEnds(line, 0) == {};
    while count < fields && start < |line|
      invariant count <= fields && start <= |line|
      invariant |FieldEnds(line, start)| == count
      invariant count == fields && fields > 0 ==> FieldEnd(line, start)
      invariant fields == 0 ==> start == 0
      decreases |line| - start
    {
      var middle := start;
      while middle < |line| && IsBlank(line[middle])
        invariant start <= middle <= |line|
        invariant forall p | start <= p < middle :: IsBlank(line[p])
      {
        middle := middle + 1;
      }
      var end := middle;
      while end < |line| && !IsBlank(line[end])
        invariant middle <= end <= |line|
        invariant forall p | middle <= p < end :: !IsBlank(line[p])
      {
        end := end + 1;
      }
      Proof.OneMoreField(line, start, middle, end);
      if middle < end {
        count := count + 1;
      }
      start := end;
    }
  }

  method Key(raw: UniqCmdRaw, line: Bytes) returns (key: Bytes)
    ensures ComparisonKey(raw, line, key)
  {
    var start := ComparisonStart(line, raw.skipFields);
    var text := line[start..];
    key := if raw.seenIgnoreCase then seq(|text|, i requires 0 <= i < |text| => LowerAscii(text[i])) else text;
  }

  method Heads(keys: seq<Bytes>) returns (heads: seq<nat>)
    ensures GroupHeads(keys, heads)
  {
    heads := [];
    for i := 0 to |keys|
      invariant forall k, l | 0 <= k < l < |heads| :: heads[k] < heads[l]
      invariant forall k | 0 <= k < |heads| :: heads[k] < i
      invariant forall j: nat | j < i :: j in heads <==> j == 0 || keys[j - 1] != keys[j]
    {
      if i == 0 || keys[i - 1] != keys[i] {
        heads := heads + [i];
      }
    }
  }

  method Filter(raw: UniqCmdRaw, data: Bytes, failed: bool) returns (output: Bytes)
    ensures Filtered(raw, data, failed, output)
  {
    var lines := SplitLines(data, failed);
    var keys: seq<Bytes> := [];
    for i := 0 to |lines|
      invariant |keys| == i
      invariant forall j | 0 <= j < i :: ComparisonKey(raw, lines[j], keys[j])
    {
      var key := Key(raw, lines[i]);
      keys := keys + [key];
    }
    var heads := Heads(keys);
    var texts: seq<Bytes> := [];
    for k := 0 to GroupsWritten(raw, failed, |heads|)
      invariant |texts| == k
      invariant forall j | 0 <= j < k :: GroupWritten(raw, lines, heads, j, texts[j])
    {
      var end := if k + 1 < |heads| then heads[k + 1] else |lines|;
      assert heads[k] in heads;
      assert k + 1 < |heads| ==> heads[k + 1] in heads;
      assert heads[k] < end <= |lines|;
      var text := GroupText(raw, lines[heads[k]], end - heads[k]);
      assert GroupWritten(raw, lines, heads, k, text);
      texts := texts + [text];
    }
    output := Concat(texts);
  }

  // Reads `input` and reports its groups.
  method Run(raw: UniqCmdRaw, input: Input, io: BenchIO.IO) returns (report: Report, ghost read: IOResult<Bytes>)
    modifies io.stdinRegion
    ensures InputRead(input, old(io.fs()), old(io.trustedStreams()), old(io.stdin()), io.stdin(), read)
    ensures InputReport(raw, input, read, report)
  {
    hide InputReport, Filtered;
    var result: IOResult<Bytes>;
    match input {
      case Stdin => result := io.ReadStdin();
      case File(path) => result := io.ReadFile(path);
    }
    assert InputRead(input, old(io.fs()), old(io.trustedStreams()), old(io.stdin()), io.stdin(), result);
    var output := Filter(raw, C.ReadResultData(result), StoppedShort(result));
    if result.Err? {
      var reason := io.GetCLocaleErrnoText(C.IOErrorErrno(result.e));
      report := Report([Out(output), Diag(InputErrorText(input, result.e, reason))], 1);
    } else {
      report := Printed(output, 0);
    }
    assert InputReport(raw, input, result, report) by {
      reveal InputReport;
    }
    read := result;
  }

  method Prepare(raw: UniqCmdRaw, io: BenchIO.IO) returns (report: Report)
    modifies io.stdinRegion
    ensures PreparedSpec(raw, io, report)
  {
    hide HelpText, VersionText, InputReport, InputRead, Quoted, Operands;
    var files := Operands(raw.operands, raw.operandsAmongOptions, false);
    var skips := Operands(raw.operands, raw.operandsAmongOptions, true);
    if |files| > 2 {
      return Rejected("uniq: extra operand " + Quoted(files[2]) + "\n" + CliText.TryHelpText("uniq"), 1);
    }
    if raw.mode.ModeHelp? {
      return Printed(HelpText(), 0);
    }
    if raw.mode.ModeVersion? {
      return Printed(VersionText(), 0);
    }
    if skips != [] {
      return Rejected(CliText.NotSupportedText("uniq", "operand " + Quoted(skips[0])), 1);
    }
    if |files| == 2 && files[1] != "-" {
      return Rejected(CliText.NotSupportedText("uniq", "output file " + Quoted(files[1])), 1);
    }
    var input := if files == [] || files[0] == "-" then Stdin else File(files[0]);
    ghost var result;
    report, result := Run(raw, input, io);
    assert InputRead(input, old(io.fs()), old(io.trustedStreams()), old(io.stdin()), io.stdin(), result);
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

  method RunCore(raw: UniqCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.stdinRegion, io.stdoutRegion, io.stderrRegion
    ensures PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  {
    var prepared := Prepare(raw, io);
    exit := Print(prepared, io);
    report := prepared;
  }
}
