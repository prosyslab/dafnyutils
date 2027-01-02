include "../../bench/core/IOContract.dfy"

// Lookup in the directory tree after an entry is removed, attached or moved. The
// validity proofs of this directory use these lemmas. IOContract keeps its own
// InodeTreeWellFormedAfterNodeUpdate and InodeLookupAcrossRecords private.
module NamespaceLookup {
  import Result = Results
  import opened BenchWorld

  lemma InodeLookupTreePathWitness(
    inodes: map<InodeId, InodeRecord>,
    tree: InodeTree,
    segs: seq<string>,
    found: InodeTree
  )
    requires InodeFsLookupTreeSegments(inodes, tree, segs) == Result.Ok(found)
    ensures segs in InodeNamespaceIdPaths(tree, found.id)
    decreases |segs|
  {
    if |segs| > 0 {
      InodeLookupTreePathWitness(
        inodes, tree.children[segs[0]], segs[1..], found
      );
      assert [segs[0]] + segs[1..] == segs;
      assert segs in InodeNamespaceIdPaths(tree, found.id);
    }
  }

  lemma {:isolate_assertions} InodePrefixPathsCardinality(
    prefix: seq<string>,
    paths: set<seq<string>>
  )
    ensures |InodePrefixPaths(prefix, paths)| == |paths|
    decreases |paths|
  {
    if paths != {} {
      var path :| path in paths;
      InodePrefixPathsCardinality(prefix, paths - {path});
      assert InodePrefixPaths(prefix, paths) ==
             InodePrefixPaths(prefix, paths - {path}) + {prefix + path};
      if prefix + path in InodePrefixPaths(prefix, paths - {path}) {
        var other :| other in paths - {path} &&
                     prefix + other == prefix + path;
        assert (prefix + other)[|prefix|..] == other;
        assert (prefix + path)[|prefix|..] == path;
        assert false;
      }
    }
  }

  lemma InodePrefixPathsCompose(
    first: seq<string>,
    second: seq<string>,
    paths: set<seq<string>>
  )
    ensures InodePrefixPaths(first + second, paths) ==
            InodePrefixPaths(first, InodePrefixPaths(second, paths))
  {
    forall path | path in InodePrefixPaths(first + second, paths)
      ensures path in InodePrefixPaths(
                        first, InodePrefixPaths(second, paths)
                      )
    {
      var suffix :| suffix in paths &&
                    path == (first + second) + suffix;
      assert second + suffix in InodePrefixPaths(second, paths);
      assert path == first + (second + suffix);
    }
    forall path | path in InodePrefixPaths(
                            first, InodePrefixPaths(second, paths)
                          )
      ensures path in InodePrefixPaths(first + second, paths)
    {
      var middle :|
        middle in InodePrefixPaths(second, paths) &&
        path == first + middle;
      var suffix :| suffix in paths &&
                    middle == second + suffix;
      assert path == (first + second) + suffix;
    }
  }

  lemma InodeNamespaceIdPathHasId(
    tree: InodeTree,
    id: InodeId,
    path: seq<string>
  )
    requires path in InodeNamespaceIdPaths(tree, id)
    ensures id in InodeNamespaceIds(tree)
    decreases tree
  {
    if tree.id != id {
      var name, suffix :|
        name in tree.children &&
        suffix in InodeNamespaceIdPaths(tree.children[name], id) &&
        path == [name] + suffix;
      InodeNamespaceIdPathHasId(tree.children[name], id, suffix);
    }
  }

  lemma InodeNamespaceIdHasPath(tree: InodeTree, id: InodeId)
    requires id in InodeNamespaceIds(tree)
    ensures exists path :: path in InodeNamespaceIdPaths(tree, id)
    decreases tree
  {
    if tree.id == id {
      assert [] in InodeNamespaceIdPaths(tree, id);
    } else {
      var name :| name in tree.children &&
                  id in InodeNamespaceIds(tree.children[name]);
      InodeNamespaceIdHasPath(tree.children[name], id);
      var suffix :|
        suffix in InodeNamespaceIdPaths(tree.children[name], id);
      assert [name] + suffix in InodeNamespaceIdPaths(tree, id);
    }
  }

  lemma FiniteSetSingleton<T>(values: set<T>, value: T)
    requires value in values
    requires |values| == 1
    ensures values == {value}
  {
    assert values == {value} + (values - {value});
    assert |values| == |{value}| + |values - {value}|;
    assert |values - {value}| == 0;
    assert values - {value} == {};
  }

  lemma {:isolate_assertions} InodeLookupPrefixPathsSubset(
    inodes: map<InodeId, InodeRecord>,
    tree: InodeTree,
    segs: seq<string>,
    subtree: InodeTree,
    id: InodeId
  )
    requires InodeFsLookupTreeSegments(inodes, tree, segs) ==
             Result.Ok(subtree)
    ensures InodePrefixPaths(
              segs, InodeNamespaceIdPaths(subtree, id)
            ) <= InodeNamespaceIdPaths(tree, id)
    decreases |segs|
  {
    if |segs| == 0 {
      assert tree.id in inodes;
      assert InodeFsLookupTreeSegments(inodes, tree, []) ==
             Result.Ok(tree);
      assert tree == subtree;
      assert InodeNamespaceIdPaths(tree, id) ==
             InodeNamespaceIdPaths(subtree, id);
      forall path | path in InodePrefixPaths(
                              [], InodeNamespaceIdPaths(subtree, id)
                            )
        ensures path in InodeNamespaceIdPaths(tree, id)
      {
        var suffix :|
          suffix in InodeNamespaceIdPaths(subtree, id) &&
          path == [] + suffix;
        assert path == suffix;
        assert suffix in InodeNamespaceIdPaths(tree, id);
        assert path in InodeNamespaceIdPaths(tree, id);
      }
      forall path | path in InodeNamespaceIdPaths(tree, id)
        ensures path in InodePrefixPaths(
                          [], InodeNamespaceIdPaths(subtree, id)
                        )
      {
        assert path == [] + path;
      }
    } else {
      InodeLookupPrefixPathsSubset(
        inodes,
        tree.children[segs[0]],
        segs[1..],
        subtree,
        id
      );
      InodePrefixPathsCompose(
        [segs[0]],
        segs[1..],
        InodeNamespaceIdPaths(subtree, id)
      );
      forall path | path in InodePrefixPaths(
                              segs, InodeNamespaceIdPaths(subtree, id)
                            )
        ensures path in InodeNamespaceIdPaths(tree, id)
      {
        var suffix :|
          suffix in InodeNamespaceIdPaths(subtree, id) &&
          path == segs + suffix;
        assert segs[1..] + suffix in InodePrefixPaths(
                                       segs[1..], InodeNamespaceIdPaths(subtree, id)
                                     );
        assert segs[1..] + suffix in InodeNamespaceIdPaths(
                                       tree.children[segs[0]], id
                                     );
        assert path == [segs[0]] + (segs[1..] + suffix);
      }
    }
  }

  lemma {:isolate_assertions} InodeInsertPrefixPathsDisjoint(
    inodes: map<InodeId, InodeRecord>,
    tree: InodeTree,
    segs: seq<string>,
    paths: set<seq<string>>,
    id: InodeId
  )
    requires InodeTreeCanInsert(inodes, tree, segs)
    ensures InodeNamespaceIdPaths(tree, id) *
            InodePrefixPaths(segs, paths) == {}
    decreases |segs|
  {
    if |segs| == 1 {
      assert segs[0] !in tree.children;
      if InodeNamespaceIdPaths(tree, id) *
        InodePrefixPaths(segs, paths) != {}
      {
        var path :| path in InodeNamespaceIdPaths(tree, id) *
                            InodePrefixPaths(segs, paths);
        assert path != [];
        var name, suffix :|
          name in tree.children &&
          suffix in InodeNamespaceIdPaths(tree.children[name], id) &&
          path == [name] + suffix;
        var insertedSuffix :| insertedSuffix in paths &&
                              path == segs + insertedSuffix;
        assert path[0] == name;
        assert path[0] == segs[0];
        assert false;
      }
    } else {
      InodeInsertPrefixPathsDisjoint(
        inodes,
        tree.children[segs[0]],
        segs[1..],
        paths,
        id
      );
      InodePrefixPathsCompose([segs[0]], segs[1..], paths);
      if InodeNamespaceIdPaths(tree, id) *
        InodePrefixPaths(segs, paths) != {}
      {
        var path :| path in InodeNamespaceIdPaths(tree, id) *
                            InodePrefixPaths(segs, paths);
        assert path != [];
        var name, suffix :|
          name in tree.children &&
          suffix in InodeNamespaceIdPaths(tree.children[name], id) &&
          path == [name] + suffix;
        var insertedSuffix :| insertedSuffix in paths &&
                              path == segs + insertedSuffix;
        assert path[0] == name;
        assert path[0] == segs[0];
        assert name == segs[0];
        assert path[1..] == suffix;
        assert (segs + insertedSuffix)[1..] ==
               segs[1..] + insertedSuffix;
        assert suffix in InodePrefixPaths(segs[1..], paths);
        assert false;
      }
    }
  }

  lemma InodeDisjointPrefixPaths(
    left: seq<string>,
    right: seq<string>,
    leftPaths: set<seq<string>>,
    rightPaths: set<seq<string>>
  )
    requires InodeSegmentsDisjoint(left, right)
    ensures InodePrefixPaths(left, leftPaths) *
            InodePrefixPaths(right, rightPaths) == {}
  {
    if InodePrefixPaths(left, leftPaths) *
      InodePrefixPaths(right, rightPaths) != {}
    {
      var path :| path in InodePrefixPaths(left, leftPaths) *
                          InodePrefixPaths(right, rightPaths);
      var leftSuffix :| leftSuffix in leftPaths &&
                        path == left + leftSuffix;
      var rightSuffix :| rightSuffix in rightPaths &&
                         path == right + rightSuffix;
      if |left| <= |right| {
        assert path[..|left|] == left;
        assert path[..|left|] == right[..|left|];
      } else {
        assert path[..|right|] == right;
        assert path[..|right|] == left[..|right|];
      }
      assert false;
    }
  }

  lemma InodeNamespaceIdRefCount(
    tree: InodeTree,
    id: InodeId
  )
    ensures (id in InodeNamespaceIds(tree)) ==
            (InodeNamespaceRefCount(tree, id) > 0)
  {
    if id in InodeNamespaceIds(tree) {
      InodeNamespaceIdHasPath(tree, id);
      var path :| path in InodeNamespaceIdPaths(tree, id);
      assert InodeNamespaceRefCount(tree, id) > 0;
    } else if InodeNamespaceRefCount(tree, id) > 0 {
      assert InodeNamespaceIdPaths(tree, id) != {};
      var path :| path in InodeNamespaceIdPaths(tree, id);
      InodeNamespaceIdPathHasId(tree, id, path);
    }
  }

  lemma InodeTreeWellFormedAfterNodeUpdate(
    tree: InodeTree,
    inodes: map<InodeId, InodeRecord>,
    id: InodeId,
    record: InodeRecord
  )
    requires InodeTreeWellFormed(tree, inodes)
    requires id in inodes
    requires InodeSameNodeKind(inodes[id].node, record.node)
    ensures InodeTreeWellFormed(tree, inodes[id := record])
    decreases tree
  {
    assert FsNodeCanHaveChildren(inodes[id].node) ==
           FsNodeCanHaveChildren(record.node);
    forall name | name in tree.children
      ensures InodeTreeWellFormed(
                tree.children[name], inodes[id := record]
              )
    {
      InodeTreeWellFormedAfterNodeUpdate(
        tree.children[name], inodes, id, record
      );
    }
  }

  lemma InodeLookupSplit(
    inodes: map<InodeId, InodeRecord>, tree: InodeTree,
    prefix: seq<string>, rest: seq<string>
  )
    ensures InodeFsLookupTreeSegments(inodes, tree, prefix + rest) ==
            match InodeFsLookupTreeSegments(inodes, tree, prefix)
            case Ok(middle) => InodeFsLookupTreeSegments(inodes, middle, rest)
            case Err(error) => Result.Err(error)
    decreases |prefix|
  {
    if |prefix| == 0 {
      assert prefix + rest == rest;
    } else {
      assert (prefix + rest)[1..] == prefix[1..] + rest;
      if tree.id in inodes && prefix[0] in tree.children {
        InodeLookupSplit(inodes, tree.children[prefix[0]], prefix[1..], rest);
      }
    }
  }

  // Removing another entry does not change the object that a path names.
  lemma InodeLookupAfterRemove(
    inodes: map<InodeId, InodeRecord>, tree: InodeTree,
    removed: seq<string>, path: seq<string>
  )
    requires InodeFsLookupTreeSegments(inodes, tree, path).Ok?
    requires |removed| > 0 && !(removed <= path)
    ensures var after := InodeFsLookupTreeSegments(
                           inodes, InodeTreeRemoveSegments(tree, removed), path);
            after.Ok? && after.v.id == InodeFsLookupTreeSegments(inodes, tree, path).v.id
    decreases |path|
  {
    if |path| > 0 && path[0] == removed[0] && |removed| > 1 {
      assert !(removed[1..] <= path[1..]) by {
        if removed[1..] <= path[1..] {
          assert removed == [removed[0]] + removed[1..];
          assert path == [path[0]] + path[1..];
        }
      }
      InodeLookupAfterRemove(inodes, tree.children[path[0]], removed[1..], path[1..]);
    }
  }

  // Attaching a subtree elsewhere does not change the object that a path names.
  lemma InodeLookupAfterAttach(
    inodes: map<InodeId, InodeRecord>, tree: InodeTree,
    target: seq<string>, subtree: InodeTree, path: seq<string>
  )
    requires InodeFsLookupTreeSegments(inodes, tree, path).Ok?
    requires !(target <= path)
    ensures var after := InodeFsLookupTreeSegments(
                           inodes, InodeTreeSetSubtreeSegments(tree, target, subtree), path);
            after.Ok? && after.v.id == InodeFsLookupTreeSegments(inodes, tree, path).v.id
    decreases |path|
  {
    if |path| > 0 && path[0] == target[0] {
      assert !(target[1..] <= path[1..]) by {
        if target[1..] <= path[1..] {
          assert target == [target[0]] + target[1..];
          assert path == [path[0]] + path[1..];
        }
      }
      InodeLookupAfterAttach(inodes, tree.children[path[0]], target[1..], subtree, path[1..]);
    }
  }

  lemma InodeLookupAttached(
    inodes: map<InodeId, InodeRecord>, tree: InodeTree,
    target: seq<string>, subtree: InodeTree
  )
    requires InodeTreeCanInsert(inodes, tree, target)
    requires subtree.id in inodes
    ensures InodeFsLookupTreeSegments(inodes, tree, target).Err?
    ensures InodeFsLookupTreeSegments(
              inodes, InodeTreeSetSubtreeSegments(tree, target, subtree), target
            ) == Result.Ok(subtree)
    decreases |target|
  {
    if |target| == 1 {
      assert target[1..] == [];
    } else {
      InodeLookupAttached(inodes, tree.children[target[0]], target[1..], subtree);
    }
  }

  // A path that still names an object keeps the same kind after record updates.
  lemma InodeLookupAcrossRecords(
    before: map<InodeId, InodeRecord>, after: map<InodeId, InodeRecord>,
    tree: InodeTree, path: seq<string>
  )
    requires InodeTreeWellFormed(tree, after)
    requires forall id | id in after ::
               id in before && InodeSameNodeKind(before[id].node, after[id].node)
    ensures InodeFsLookupTreeSegments(after, tree, path) ==
            InodeFsLookupTreeSegments(before, tree, path)
    decreases |path|
  {
    if |path| > 0 && path[0] in tree.children {
      InodeLookupAcrossRecords(before, after, tree.children[path[0]], path[1..]);
    }
  }
}
