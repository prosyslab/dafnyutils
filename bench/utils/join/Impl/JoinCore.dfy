include "JoinArgsCore.dfy"
include "JoinPlanCore.dfy"
include "../Proof/JoinProof.dfy"

module JoinCore {
  import BenchIO
  import C = IOContract
  import CliText
  import Errnos
  import R = Results
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened Emission
  import opened InputFiles
  import opened JoinSchema
  import opened JoinArgsSpec
  import opened JoinDataSpec
  import opened JoinSpec
  import opened Sequences
  import opened JoinArgsCore
  import opened JoinDataCore
  import opened JoinPlanCore
  import opened JoinProof

  // GNU opens a file with a name; standard input is open already.
  method Probe(io: BenchIO.IO, operand: string) returns (result: IOResult<Bytes>)
    modifies io.stdinRegion
    ensures result == Opening(old(io.fs()), old(io.trustedStreams()), old(io.stdin()), operand)
    ensures io.stdin() == AfterOpening(old(io.stdin()), operand)
  {
    if operand == "-" {
      result := R.Ok([]);
    } else {
      result := io.ProbeReadFile(operand);
    }
  }

  method ReadInput(io: BenchIO.IO, input: Input) returns (result: IOResult<Bytes>)
    modifies io.stdinRegion
    ensures InputRead(input, old(io.fs()), old(io.trustedStreams()), old(io.stdin()), io.stdin(), result)
  {
    match input
    case Stdin => result := io.ReadStdin();
    case File(path) => result := io.ReadFile(path);
  }

  method Suppressed(args: seq<Arg>) returns (unpaired1: bool, unpaired2: bool)
    ensures unpaired1 == exists p | 0 <= p < |args| :: args[p].Unpairable? && FileNumber(args[p].text) == 1
    ensures unpaired2 == exists p | 0 <= p < |args| :: args[p].Unpairable? && FileNumber(args[p].text) == 2
  {
    unpaired1, unpaired2 := false, false;
    for i := 0 to |args|
      invariant unpaired1 == exists p | 0 <= p < i :: args[p].Unpairable? && FileNumber(args[p].text) == 1
      invariant unpaired2 == exists p | 0 <= p < i :: args[p].Unpairable? && FileNumber(args[p].text) == 2
    {
      if args[i].Unpairable? {
        var isNumber, outOfRange, value := ParseNumber(args[i].text);
        var file := if isNumber && !outOfRange && (value == 1 || value == 2) then value else 0;
        assert file == FileNumber(args[i].text);
        unpaired1 := unpaired1 || file == 1;
        unpaired2 := unpaired2 || file == 2;
      }
    }
  }

  method ChosenOptions(raw: JoinCmdRaw, s: Scan, late: seq<Setter>) returns (o: Options)
    requires Scanned(raw.args, |raw.args|, s) && late == LateSetters(raw.args)
    ensures o == JoinOptions(raw)
  {
    var args := raw.args;
    var values1 := SideValues(s.setters + late, 1);
    var values2 := SideValues(s.setters + late, 2);
    var unpaired1, unpaired2 := Suppressed(args);
    var fillers := FillerTexts(args);
    var split := SplitAt(args);
    var separator := OutputSeparator(args);
    o := Options(
      if values1 == [] then 0 else values1[0], if values2 == [] then 0 else values2[0], raw.ignoreCase, split,
      separator, if fillers == [] then [] else Utf8.Encode(fillers[0]), if raw.zero then '\0' else '\n',
      unpaired1, unpaired2, !exists p | 0 <= p < |args| :: args[p].Unpairable? && args[p].suppress, raw.header,
      Format("auto") in args, s.columns, raw.order);
  }

  method MissingText(raw: JoinCmdRaw, files: nat) returns (text: Bytes)
    ensures text == MissingOperandText(raw, files)
  {
    var args := raw.args;
    if files == 0 {
      text := "join: missing operand\n" + CliText.TryHelpText("join");
      return;
    }
    var named := raw.last;
    if args != [] && args[|args| - 1].Format? && args[|args| - 1].text != "auto" {
      var pieces := SplitList(raw.last);
      named := pieces[0];
    }
    var quoted := QuoteText(named);
    text := "join: missing operand after " + quoted + "\n" + CliText.TryHelpText("join");
  }

  method RunFiles(raw: JoinCmdRaw, o: Options, files: seq<string>, ranged: bool, io: BenchIO.IO)
    returns (report: Report)
    requires |files| == 2 && ranged == RangeErrorLeft(raw.args)
    modifies io.stdinRegion
    ensures FilesRun(raw, o, files, old(io.fs()), old(io.trustedStreams()), old(io.stdin()), io.stdin(), report)
  {
    var opened1 := Probe(io, files[0]);
    if CannotOpen(opened1) {
      var reason := io.GetCLocaleErrnoText(C.ResultErrno(opened1));
      report := Rejected(FileErrorText(files[0], reason), 1);
      return;
    }
    var opened2 := Probe(io, files[1]);
    if CannotOpen(opened2) {
      var reason := io.GetCLocaleErrnoText(C.ResultErrno(opened2));
      report := Rejected(FileErrorText(files[1], reason), 1);
      return;
    }
    if files[0] == "-" && files[1] == "-" {
      var reason := io.GetCLocaleErrnoText(Errnos.ERANGE);
      report := Rejected(BothStdinText(ranged, reason), 1);
      return;
    }
    ghost var fs, streams, before := old(io.fs()), old(io.trustedStreams()), old(io.stdin());
    ghost var start := io.stdin();
    assert start == AfterOpening(AfterOpening(before, files[0]), files[1]);
    assert io.fs() == fs && io.trustedStreams() == streams;
    ghost var first, middle;
    report, first, middle := ReadFiles(o, files, io);
    OpenedAndRead(raw, o, files, fs, streams, before, start, first, middle, io.stdin(), report);
  }

  method ReadFiles(o: Options, files: seq<string>, io: BenchIO.IO)
    returns (report: Report, ghost first: IOResult<Bytes>, ghost middle: InputState)
    requires |files| == 2
    modifies io.stdinRegion
    ensures ReadRun(o, files, old(io.fs()), old(io.trustedStreams()), old(io.stdin()), first, middle, io.stdin(), report)
  {
    var inputs := InputsOf(files);
    var result1 := ReadInput(io, inputs[0]);
    first, middle := result1, io.stdin();
    if FirstReadFails(o.delimiter, result1) {
      var reason := io.GetCLocaleErrnoText(C.ResultErrno(result1));
      report := Rejected(ReadErrorText(reason), 1);
      return;
    }
    var result2 := ReadInput(io, inputs[1]);
    var left := ReadLines(o, result1);
    var right := ReadLines(o, result2);
    var tiles := MakeTiles(o, left, right);
    var m := Merge(left, right, tiles, ReadingFails(result1), ReadingFails(result2));
    report := MergeFiles(o, m, files, io, result1, result2);
    assert Joined(o, files, result1, result2, report);
  }

  method Prepare(raw: JoinCmdRaw, io: BenchIO.IO) returns (report: Report)
    modifies io.stdinRegion
    ensures PreparedSpec(raw, io, report)
  {
    var args := raw.args;
    var fault, s := ScanArgs(args);
    if fault != [] {
      report := Rejected(fault, 1);
      return;
    }
    if raw.errors != [] {
      var message := CliText.ParseErrorText("join", raw.errors[0]);
      report := Rejected(message, 1);
      return;
    }
    if !raw.mode.ModeRun? {
      var text := if raw.mode.ModeHelp? then HelpText() else VersionText();
      report := Printed(text, 0);
      return;
    }
    var files, left1, left2 := FilePositions(args, s);
    ListedFiles(args, files);
    if |files| < 2 {
      var message := MissingText(raw, |files|);
      report := Rejected(message, 1);
      return;
    }
    var late := (if left1 then Settings(0, 0) else []) + (if left2 then Settings(0, 1) else []);
    LateSettersAre(args, left1, left2);
    var lateFault := SettersFault(s.setters, late);
    ScannedSetters(args, s);
    if lateFault != [] {
      report := Rejected(lateFault, 1);
      return;
    }
    var o := ChosenOptions(raw, s, late);
    var operands := [args[files[0]].text, args[files[1]].text];
    TheFiles(args, files);
    ScannedRange(args, s);
    report := RunFiles(raw, o, operands, s.ranged, io);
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

  method RunCore(raw: JoinCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.stdinRegion, io.stdoutRegion, io.stderrRegion
    ensures PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  {
    var prepared := Prepare(raw, io);
    report := prepared;
    exit := Print(prepared, io);
  }
}
