include "../Impl/JoinArgsCore.dfy"

// Facts about the files and the late join fields, and the step from the report to the specification.
module JoinProof {
  import BenchIO
  import opened BenchWorld
  import opened Emission
  import opened JoinSchema
  import opened JoinArgsSpec
  import opened JoinDataSpec
  import opened JoinSpec
  import opened JoinArgsCore
  import opened JoinArgsProof

  // `files` lists the file operands in their order.
  lemma ListedFiles(args: seq<Arg>, files: seq<nat>)
    requires forall i | 0 <= i < |files| :: IsFile(args, files[i])
    requires forall i, j | 0 <= i < j < |files| :: files[i] < files[j]
    requires forall p: nat | IsFile(args, p) :: p in files
    ensures |FileSet(args)| == |files|
  {
    Listed(files);
    assert FileSet(args) == set p | p in files;
  }

  lemma Listed(files: seq<nat>)
    requires forall i, j | 0 <= i < j < |files| :: files[i] < files[j]
    ensures |set p | p in files| == |files|
  {
    if files != [] {
      var earlier := files[..|files| - 1];
      var last := files[|files| - 1];
      Listed(earlier);
      assert files == earlier + [last];
      assert (set p | p in files) == (set p | p in earlier) + {last};
      assert last !in (set p | p in earlier);
    }
  }

  lemma TheFiles(args: seq<Arg>, files: seq<nat>)
    requires |files| == 2 && files[0] < files[1]
    requires forall i | 0 <= i < |files| :: IsFile(args, files[i])
    requires forall p: nat | IsFile(args, p) :: p in files
    ensures FileOperands(args, files[0], files[1])
  {
    assert FileSet(args) == {files[0], files[1]};
  }

  lemma LateSettersAre(args: seq<Arg>, left1: bool, left2: bool)
    requires left1 == ShortJoinLeft(args, 1) && left2 == ShortJoinLeft(args, 2)
    ensures LateSetters(args) == (if left1 then Settings(0, 0) else []) + (if left2 then Settings(0, 1) else [])
  {
  }

  lemma ScannedSetters(args: seq<Arg>, s: Scan)
    requires Scanned(args, |args|, s)
    ensures LateFault(args) == SettersFault(s.setters, LateSetters(args))
  {
  }

  lemma ScannedRange(args: seq<Arg>, s: Scan)
    requires Scanned(args, |args|, s)
    ensures s.ranged == RangeErrorLeft(args)
  {
  }

  lemma OpenedAndRead(
    raw: JoinCmdRaw, o: Options, files: seq<string>, fs: FileSystem,
    streams: TrustedStreamRequest -> TrustedStreamResult, before: InputState, start: InputState,
    first: IOResult<Bytes>, middle: InputState, after: InputState, report: Report
  )
    requires |files| == 2 && !(files[0] == "-" && files[1] == "-")
    requires !CannotOpen(Opening(fs, streams, before, files[0]))
    requires !CannotOpen(Opening(fs, streams, AfterOpening(before, files[0]), files[1]))
    requires start == AfterOpening(AfterOpening(before, files[0]), files[1])
    requires ReadRun(o, files, fs, streams, start, first, middle, after, report)
    ensures FilesRun(raw, o, files, fs, streams, before, after, report)
  {
  }

  twostate lemma ReportImpliesSpec(raw: JoinCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
    ensures Spec(raw, io, exit)
  {
  }
}
