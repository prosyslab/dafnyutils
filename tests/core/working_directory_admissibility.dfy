include "../../bench/core/IO.dfy"

// Positive admissibility: relative operands and the working directory. Each
// statement here holds for a real run, so the contracts must keep proving it.
module WorkingDirectoryAdmissibility {
  import opened BenchWorld
  import BenchIO
  import C = IOContract

  // An operand and its absolute spelling name the same object.
  lemma RelativeOperandIsAbsoluteOperand(fs: FileSystem, path: Path)
    requires fs.cwd != "" && path != ""
    ensures FsContainsPath(fs, path) == FsContainsPath(fs, FsAbsolutePath(fs, path))
    ensures FsContainsPath(fs, path) ==> FsIdAt(fs, path) == FsIdAt(fs, FsAbsolutePath(fs, path))
  {
    hide *;
    reveal ValidInodeFileSystemData(), WorkingDirectoryValid();
    reveal FsAbsolutePath(), FsSegments(), IsAbsolutePath(), AppendPath();
    reveal FsContainsPath(), InodeFsContainsPath(), InodeFsLookupId(), FsIdAt();
  }

  lemma PlainNameSegments(name: string)
    requires name == "x"
    ensures C.RawPathSegmentsFields(name) == [name]
    ensures BuildPath(false, [name]) == name
    ensures !IsAbsolutePath(name) && !C.HasTrailingSlash(name) && !C.HasRawTerminalSpecialFields(name)
  {
    assert name[0..1] == name; assert SplitSegments(name, 1, 0) == [name];
    assert SplitSegments(name, 0, 0) == [name];
  }

  lemma PlainNameCreation(fs: FileSystem, name: string)
    requires name == "x"
    ensures C.ResolveDirectoryCreationPathFields(fs, name) ==
            if fs.cwd == "" then C.Result.Err(NoSuchFile) else C.Result.Ok(AppendPath(fs.cwd, name))
  {
    PlainNameSegments(name);
    assert [name][..0] == [];
    hide ValidInodeFileSystemData, C.ResolveRawSymlinkSegmentsFields;
  }

  // Creating "x" makes <cwd>/x exist, under both spellings.
  method CreateThenAbsolute(io: BenchIO.IO) returns (made: IOResult<Unit>)
    modifies io.fsRegion
    ensures made.Ok? ==>
              old(io.fs()).cwd != "" && io.fs().cwd == old(io.fs()).cwd &&
              !FsContainsPath(old(io.fs()), AppendPath(io.fs().cwd, "x")) &&
              FsContainsPath(io.fs(), AppendPath(io.fs().cwd, "x")) &&
              FsContainsPath(io.fs(), "x") && FsNodeAt(io.fs(), "x").Directory?
  {
    ghost var before := io.fs();
    PlainNameCreation(before, "x");
    hide *;
    made := io.CreateDirectory("x", 493);
    if made.Ok? {
      reveal C.CreateDirectorySpec(), C.DirectoryCreationEffectFields(), C.EntryCreationEffectFields();
      RelativeOperandIsAbsoluteOperand(io.fs(), "x");
      reveal FsAbsolutePath(), IsAbsolutePath(), FsNodeAt(), InodeFsNodeAt(), InodeFsLookupNode(), InodeFsLookupId(), FsIdAt(),
             FsContainsPath(), InodeFsContainsPath(), FsSegments();
    }
  }

  // Path-based and position-based calls agree while the directory has a name.
  lemma CwdCallAgreesWithPathCall(fs: FileSystem, context: CwdContext, path: Path, follow: bool)
    requires C.CwdContextFields(fs, context) && fs.cwd != "" && path != "" && (0 as char) !in path
    ensures C.ResolvePathAtCwdForMetadataFields(fs, context, path, follow) ==
            C.CwdNamedResultFields(fs, context, C.ResolvePathForMetadataFields(fs, path, follow))
  {
    hide *;
    reveal C.ResolvePathAtCwdForMetadataFields();
  }

  // Removing the working directory leaves it without a name.
  lemma RemovedDirectoryHasNoName(fs: FileSystem, path: Path)
    requires fs.cwd != "" && FsSegments(fs, path) == PathSegments(fs.cwd)
    requires IsAbsolutePath(FsAbsolutePath(fs, path))
    requires InodeTreeCanRemove(fs.inodes, fs.namespace, FsSegments(fs, path))
    ensures InodeFsRemovePath(fs, path).cwd == ""
  {
  }

  lemma UnnamedDirectoryHasNoRelativeNames(fs: FileSystem, path: Path)
    requires fs.cwd == "" && !IsAbsolutePath(path)
    ensures !FsContainsPath(fs, path)
  {
  }

  method GetCwdNamesTheBase(io: BenchIO.IO) returns (r: IOResult<Path>)
    modifies io.directoryStateRegion
    ensures r.Ok? ==> r.v == io.fs().cwd && r.v == io.cwd() && r.v != ""
  {
    r := io.GetCwd();
  }

  method ChdirParentMovesOnlyTheBase(io: BenchIO.IO)
    modifies io.directoryStateRegion, io.fsRegion
  {
    ghost var before := io.fs();
    var moved := io.ChdirParent();
    assert io.fs() == before.(cwd := io.fs().cwd, removedChain := io.fs().removedChain);
    assert io.directoryTopology() == old(io.directoryTopology());
    assert !moved.Ok? ==> io.fs() == before;
  }

  lemma ParentAndName()
    ensures C.RawPathSegmentsFields("../v") == ["..", "v"]
    ensures BuildPath(false, ["..", "v"]) == "../v" && !IsAbsolutePath("../v")
    ensures !C.HasTrailingSlash("../v") && !C.HasRawTerminalSpecialFields("../v")
  {
    var s := "../v";
    assert s[0..2] == ".." && s[3..4] == "v";
    assert SplitSegments(s, 4, 3) == ["v"];
    assert SplitSegments(s, 3, 3) == ["v"];
    assert SplitSegments(s, 2, 0) == [".."] + ["v"];
    assert SplitSegments(s, 1, 0) == ["..", "v"];
    assert SplitSegments(s, 0, 0) == ["..", "v"];
    assert ["..", "v"][1..] == ["v"];
    assert JoinSegments(["v"]) == "v";
    assert JoinSegments(["..", "v"]) == "../v";
  }

  // In a removed directory ".." climbs to the directory that survives, a plain
  // name is missing and "." has no path of its own.
  lemma ParentStepLeavesTheRemovedDirectory(fs: FileSystem)
    requires fs.cwd == "" && fs.removedChain == RemovedDirectoryChain("/tmp", 1)
    ensures C.ResolveDirectoryCreationPathFields(fs, "../v") == C.Result.Ok("/tmp/v")
    ensures C.ResolveDirectoryCreationPathFields(fs, "x") == C.Result.Err(NoSuchFile)
    ensures C.WalkSegmentsFields(fs, ".", ["."]) == C.Result.Err(NoSuchFile)
  {
    ParentAndName();
    PlainNameSegments("x");
    assert ["..", "v"][..1] == [".."];
    assert [".."][1..] == [];
    assert AppendPath("/tmp", "v") == "/tmp/v";
    assert ["."][1..] == [];
    assert ["x"][..0] == [];
    hide ValidInodeFileSystemData, C.ResolveRawSymlinkSegmentsFields;
  }

  // Removing the working directory records the directory above it.
  lemma RemovalStartsTheChain(cwd: Path, chain: RemovedDirectoryChain)
    requires cwd != ""
    ensures RemainingRemovedChain(cwd, chain, PathSegments(cwd)) == RemovedDirectoryChain(ParentPath(cwd), 1)
  {}

  // Removing the survivor moves the survivor one level up.
  lemma RemovingTheSurvivorClimbs(chain: RemovedDirectoryChain)
    requires chain.levels == 1
    ensures RemainingRemovedChain("", chain, PathSegments(chain.survivor)) ==
            RemovedDirectoryChain(ParentPath(chain.survivor), 2)
  {}

  // Two parent steps leave two removed directories.
  lemma TwoParentStepsLeaveTwoRemovedDirectories()
    ensures C.SegmentsAboveRemovedFields(["..", "..", "v"], 2) == C.Result.Ok(["v"])
    ensures C.SegmentsAboveRemovedFields(["..", "v"], 2) == C.Result.Err(NoSuchFile)
    ensures C.SegmentsAboveRemovedFields(["v", ".."], 1) == C.Result.Err(NoSuchFile)
  {
    assert ["..", "..", "v"][1..] == ["..", "v"] && ["..", "v"][1..] == ["v"];
  }
}
