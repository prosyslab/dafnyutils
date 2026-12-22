include "../../../core/IOContract.dfy"
include "../Spec/MvPathSpec.dfy"

// A file system holds finitely many names, so the search for an unused
// numbered backup ends.
module MvBackupProof {
  import opened BenchWorld
  import C = IOContract
  import Paths = MvPathSpec

  ghost function TreeNames(tree: InodeTree): set<string>
    decreases tree
  {
    tree.children.Keys +
    set name: string, inner: string |
      name in tree.children && inner in TreeNames(tree.children[name]) ::
      inner
  }

  ghost function Stem(target: string): string
  {
    if target == "" || target[|target| - 1] == '/' then ""
    else Stem(target[..|target| - 1]) + [target[|target| - 1]]
  }

  ghost function BackupLeaf(target: string, index: nat): string
  {
    Stem(target) + ".~" + Paths.DecimalNatSpec(index) + "~"
  }

  ghost function TriedNames(target: string, index: nat): set<string>
  {
    set tried: nat | 1 <= tried < index :: BackupLeaf(target, tried)
  }

  ghost function UntriedNames(fs: FileSystem, target: string, index: nat): set<string>
  {
    TreeNames(fs.namespace) - TriedNames(target, index)
  }

  lemma ExistingBackupShrinksSearch(fs: FileSystem, target: string, index: nat)
    requires index >= 1
    requires C.ResolvePathForMetadataFields(fs, Paths.NumberedBackupPathSpec(target, index), false).Ok?
    ensures UntriedNames(fs, target, index + 1) < UntriedNames(fs, target, index)
  {
    var leaf := BackupLeaf(target, index);
    var path := Paths.NumberedBackupPathSpec(target, index);
    StemSplits(target);
    var dir := target[..|target| - |Stem(target)|];
    assert path == dir + leaf;
    BackupLeafIsName(target, index);
    SegmentsEndInLeaf(dir, leaf);
    assert path[|path| - 1] == '~';
    ResolvedPathUsesLeaf(fs, C.RawPathSegmentsFields(path), 0,
                         if IsAbsolutePath(path) then "/" else "", {}, SYMLINK_MAX_DEPTH);
    assert leaf in TreeNames(fs.namespace);
    assert leaf !in TriedNames(target, index) by {
      forall tried: nat | 1 <= tried < index
        ensures BackupLeaf(target, tried) != leaf
      {
        BackupLeafInjective(target, tried, index);
      }
    }
    assert leaf in TriedNames(target, index + 1);
    assert TriedNames(target, index) <= TriedNames(target, index + 1);
  }

  lemma StemSplits(target: string)
    ensures |Stem(target)| <= |target|
    ensures '/' !in Stem(target)
    ensures target == target[..|target| - |Stem(target)|] + Stem(target)
    ensures var cut := |target| - |Stem(target)|; cut == 0 || target[cut - 1] == '/'
  {
    if target != "" && target[|target| - 1] != '/' {
      var shorter := target[..|target| - 1];
      StemSplits(shorter);
      assert target == shorter + [target[|target| - 1]];
    }
  }

  ghost function DecimalValue(digits: string): int
  {
    if digits == "" then 0
    else 10 * DecimalValue(digits[..|digits| - 1]) + (digits[|digits| - 1] as int - '0' as int)
  }

  lemma DecimalRoundTrip(n: nat)
    ensures DecimalValue(Paths.DecimalNatSpec(n)) == n
    ensures '/' !in Paths.DecimalNatSpec(n)
    decreases n
  {
    var digits := Paths.DecimalNatSpec(n);
    if n < 10 {
      assert digits[..|digits| - 1] == "";
    } else {
      DecimalRoundTrip(n / 10);
      assert digits[..|digits| - 1] == Paths.DecimalNatSpec(n / 10);
    }
  }

  lemma BackupLeafIsName(target: string, index: nat)
    ensures InodeChildNameValid(BackupLeaf(target, index))
  {
    StemSplits(target);
    DecimalRoundTrip(index);
    var leaf := BackupLeaf(target, index);
    assert leaf[|leaf| - 1] == '~';
  }

  lemma BackupLeafInjective(target: string, first: nat, second: nat)
    ensures BackupLeaf(target, first) == BackupLeaf(target, second) ==> first == second
  {
    var leaf := BackupLeaf(target, first);
    var begin := |Stem(target)| + 2;
    DecimalRoundTrip(first);
    DecimalRoundTrip(second);
    assert leaf[begin..|leaf| - 1] == Paths.DecimalNatSpec(first);
    if leaf == BackupLeaf(target, second) {
      assert leaf[begin..|leaf| - 1] == Paths.DecimalNatSpec(second);
    }
  }

  lemma SplitKeepsLeaf(path: string, i: nat, start: nat, cut: nat)
    requires start <= i <= |path|
    requires cut < |path| && '/' !in path[cut..]
    requires cut == 0 || path[cut - 1] == '/'
    requires i >= cut ==> start == cut
    ensures var segments := SplitSegments(path, i, start);
            |segments| > 0 && segments[|segments| - 1] == path[cut..]
    decreases |path| - i
  {
    if i < |path| {
      if i >= cut { assert path[i] == path[cut..][i - cut]; }
      if path[i] == '/' {
        SplitKeepsLeaf(path, i + 1, i + 1, cut);
      } else {
        SplitKeepsLeaf(path, i + 1, start, cut);
      }
    }
  }

  lemma NormalizeKeepsLeaf(segments: seq<string>, i: nat, kept: seq<string>)
    requires i < |segments| && InodeChildNameValid(segments[|segments| - 1])
    ensures var result := NormalizeSegments(segments, i, kept);
            |result| > 0 && result[|result| - 1] == segments[|segments| - 1]
    decreases |segments| - i
  {
    if i + 1 < |segments| {
      if segments[i] == "" || segments[i] == "." {
        NormalizeKeepsLeaf(segments, i + 1, kept);
      } else if segments[i] == ".." {
        NormalizeKeepsLeaf(segments, i + 1, if |kept| == 0 then kept else kept[..|kept| - 1]);
      } else {
        NormalizeKeepsLeaf(segments, i + 1, kept + [segments[i]]);
      }
    }
  }

  lemma SegmentsEndInLeaf(dir: string, leaf: string)
    requires InodeChildNameValid(leaf)
    requires dir == "" || dir[|dir| - 1] == '/'
    ensures var raw := C.RawPathSegmentsFields(dir + leaf);
            |raw| > 0 && raw[|raw| - 1] == leaf
    ensures var segments := PathSegments(dir + leaf);
            |segments| > 0 && segments[|segments| - 1] == leaf
  {
    var path := dir + leaf;
    var stripped := StripLeadingSlash(path);
    var cut := if IsAbsolutePath(path) then |dir| - 1 else |dir|;
    if dir == "" { assert path == leaf && path[0] == leaf[0]; }
    assert stripped[cut..] == leaf;
    SplitKeepsLeaf(stripped, 0, 0, cut);
    NormalizeKeepsLeaf(SplitSegments(stripped, 0, 0), 0, []);
  }

  lemma LookupUsesName(inodes: map<InodeId, InodeRecord>, tree: InodeTree, segments: seq<string>)
    requires |segments| > 0
    requires InodeFsLookupTreeSegments(inodes, tree, segments).Ok?
    ensures segments[|segments| - 1] in TreeNames(tree)
    decreases |segments|
  {
    if |segments| > 1 {
      LookupUsesName(inodes, tree.children[segments[0]], segments[1..]);
    }
  }

  // The last segment is never followed, so a resolved path names it in the tree.
  lemma {:isolate_assertions} ResolvedPathUsesLeaf(fs: FileSystem, segments: seq<string>, i: nat, current: Path,
                                                   seen: set<Path>, fuel: nat)
    requires i < |segments| && InodeChildNameValid(segments[|segments| - 1])
    requires C.ResolveRawSymlinkSegmentsFields(fs, segments, i, current, seen, fuel, false, false, false).Ok?
    ensures segments[|segments| - 1] in TreeNames(fs.namespace)
    decreases fuel, |segments| - i
  {
    var leaf := segments[|segments| - 1];
    if segments[i] == "." || segments[i] == ".." {
      match FsNodeAt(fs, current)
      case Directory(_, _, _) =>
        ResolvedPathUsesLeaf(fs, segments, i + 1,
                             if segments[i] == ".." then ParentPath(current) else current, seen, fuel);
      case Symlink(target, _, _, _) =>
        var expanded := C.RawPathSegmentsFields(target) + segments[i..];
        assert expanded[|expanded| - 1] == leaf;
        ResolvedPathUsesLeaf(fs, expanded, 0,
                             if IsAbsolutePath(target) then "/" else ParentPath(current),
                             seen + {current}, fuel - 1);
    } else {
      var next := AppendPath(current, segments[i]);
      if i + 1 == |segments| {
        var dir := if current == "" then "" else if current == "/" then "/" else current + "/";
        assert next == dir + leaf;
        SegmentsEndInLeaf(dir, leaf);
        LookupUsesName(fs.inodes, fs.namespace, PathSegments(next));
      } else {
        match FsNodeAt(fs, next)
        case Directory(_, _, _) =>
          ResolvedPathUsesLeaf(fs, segments, i + 1, next, seen, fuel);
        case Symlink(target, _, _, _) =>
          var remaining := segments[i + 1..];
          var expanded := C.RawPathSegmentsFields(target) + remaining;
          var start := if IsAbsolutePath(target) then "/" else ParentPath(next);
          var visited := seen + {next};
          assert |remaining| > 0 && expanded[|expanded| - 1] == leaf;
          assert fuel > 0;
          assert C.ResolveRawSymlinkSegmentsFields(fs, expanded, 0, start, visited, fuel - 1,
                                                   false, false, false).Ok? by {
            hide AppendPath(), ParentPath(), C.RawPathSegmentsFields();
          }
          {
            hide *;
            ResolvedPathUsesLeaf(fs, expanded, 0, start, visited, fuel - 1);
          }
      }
    }
  }
}
