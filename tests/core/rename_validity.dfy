include "removal_validity.dfy"

// A rename in a valid file system gives a valid one. So the fallback of RenameFs,
// which keeps the old file system, is never taken: RenameFs is InodeFsRename, and
// it changes nothing for two names of one object. Result: RenameFsIsInodeFsRename.
module RenameValidity {
  import Result = Results
  import opened BenchWorld
  import opened C = IOContract
  import Lookup = NamespaceLookup
  import Remove = RemovalValidity

  lemma {:isolate_assertions} InodeTreeDetachSubtreeProperties(
    tree: InodeTree,
    inodes: map<InodeId, InodeRecord>,
    segs: seq<string>,
    subtree: InodeTree
  )
    requires InodeTreeWellFormed(tree, inodes)
    requires |segs| > 0
    requires InodeFsLookupTreeSegments(inodes, tree, segs) ==
             Result.Ok(subtree)
    ensures InodeTreeWellFormed(
              InodeTreeRemoveSegments(tree, segs), inodes
            )
    ensures InodeFsLookupTreeSegments(
              inodes, InodeTreeRemoveSegments(tree, segs), segs
            ) == Result.Err(NoSuchFile)
    ensures forall id ::
              InodeNamespaceIdPaths(
                InodeTreeRemoveSegments(tree, segs), id
              ) == InodeNamespaceIdPaths(tree, id) -
              InodePrefixPaths(
                segs, InodeNamespaceIdPaths(subtree, id)
              )
    decreases |segs|
  {
    if |segs| == 1 {
      assert segs == [segs[0]];
      assert tree.children[segs[0]] == subtree;
      assert InodeTreeChildren(
          InodeTreeRemoveSegments(tree, segs)
        ) == tree.children - {segs[0]};
      forall id
        ensures InodeNamespaceIdPaths(
                  InodeTreeRemoveSegments(tree, segs), id
                ) == InodeNamespaceIdPaths(tree, id) -
                     InodePrefixPaths(
                       segs, InodeNamespaceIdPaths(subtree, id)
                     )
      {
        forall path |
          path in InodeNamespaceIdPaths(
                    InodeTreeRemoveSegments(tree, segs), id
                  )
          ensures path in InodeNamespaceIdPaths(tree, id) &&
                  path !in InodePrefixPaths(
                    segs, InodeNamespaceIdPaths(subtree, id)
                  )
        {
          if path != [] {
            var name, suffix :|
              name in InodeTreeChildren(
                        InodeTreeRemoveSegments(tree, segs)
                      ) &&
              suffix in InodeNamespaceIdPaths(
                          InodeTreeChildren(
                            InodeTreeRemoveSegments(tree, segs)
                          )[name],
                          id
                        ) &&
              path == [name] + suffix;
            assert name != segs[0];
            if path in InodePrefixPaths(
                         segs, InodeNamespaceIdPaths(subtree, id)
                       ) {
              var removedSuffix :|
                removedSuffix in InodeNamespaceIdPaths(subtree, id) &&
                path == segs + removedSuffix;
              assert path[0] == name;
              assert path[0] == segs[0];
              assert name == segs[0];
            }
          }
        }
        forall path |
          path in InodeNamespaceIdPaths(tree, id) &&
          path !in InodePrefixPaths(
            segs, InodeNamespaceIdPaths(subtree, id)
          )
          ensures path in InodeNamespaceIdPaths(
                            InodeTreeRemoveSegments(tree, segs), id
                          )
        {
          if path != [] {
            var name, suffix :|
              name in tree.children &&
              suffix in InodeNamespaceIdPaths(
                          tree.children[name], id
                        ) &&
              path == [name] + suffix;
            if name == segs[0] {
              assert suffix in InodeNamespaceIdPaths(subtree, id);
              assert path in InodePrefixPaths(
                               segs, InodeNamespaceIdPaths(subtree, id)
                             );
            }
          }
        }
      }
    } else {
      InodeTreeDetachSubtreeProperties(
        tree.children[segs[0]],
        inodes,
        segs[1..],
        subtree
      );
      assert [segs[0]] + segs[1..] == segs;
      assert InodeTreeChildren(
          InodeTreeRemoveSegments(tree, segs)
        )[segs[0]] ==
             InodeTreeRemoveSegments(
               tree.children[segs[0]], segs[1..]
             );
      forall id
        ensures InodeNamespaceIdPaths(
                  InodeTreeRemoveSegments(tree, segs), id
                ) == InodeNamespaceIdPaths(tree, id) -
                     InodePrefixPaths(
                       segs, InodeNamespaceIdPaths(subtree, id)
                     )
      {
        Lookup.InodePrefixPathsCompose(
          [segs[0]],
          segs[1..],
          InodeNamespaceIdPaths(subtree, id)
        );
        assert InodeNamespaceIdPaths(
            InodeTreeRemoveSegments(
              tree.children[segs[0]], segs[1..]
            ),
            id
          ) == InodeNamespaceIdPaths(
                      tree.children[segs[0]], id
                    ) - InodePrefixPaths(
                      segs[1..], InodeNamespaceIdPaths(subtree, id)
                    );
        forall path |
          path in InodeNamespaceIdPaths(
                    InodeTreeRemoveSegments(tree, segs), id
                  )
          ensures path in InodeNamespaceIdPaths(tree, id) &&
                  path !in InodePrefixPaths(
                    segs, InodeNamespaceIdPaths(subtree, id)
                  )
        {
          if path != [] {
            var name, suffix :|
              name in InodeTreeChildren(
                        InodeTreeRemoveSegments(tree, segs)
                      ) &&
              suffix in InodeNamespaceIdPaths(
                          InodeTreeChildren(
                            InodeTreeRemoveSegments(tree, segs)
                          )[name],
                          id
                        ) &&
              path == [name] + suffix;
            if name == segs[0] {
              assert suffix in InodeNamespaceIdPaths(
                                 tree.children[name], id
                               );
              assert suffix !in InodePrefixPaths(
                  segs[1..],
                  InodeNamespaceIdPaths(subtree, id)
                );
              if path in InodePrefixPaths(
                           segs, InodeNamespaceIdPaths(subtree, id)
                         ) {
                var removedSuffix :|
                  removedSuffix in InodeNamespaceIdPaths(subtree, id) &&
                  path == segs + removedSuffix;
                assert path[1..] == suffix;
                assert (segs + removedSuffix)[1..] ==
                       segs[1..] + removedSuffix;
                assert suffix == segs[1..] + removedSuffix;
                assert suffix in InodePrefixPaths(
                                   segs[1..],
                                   InodeNamespaceIdPaths(subtree, id)
                                 );
              }
            } else if path in InodePrefixPaths(
                                segs, InodeNamespaceIdPaths(subtree, id)
                              ) {
              var removedSuffix :|
                removedSuffix in InodeNamespaceIdPaths(subtree, id) &&
                path == segs + removedSuffix;
              assert path[0] == name;
              assert path[0] == segs[0];
            }
          }
        }
        forall path |
          path in InodeNamespaceIdPaths(tree, id) &&
          path !in InodePrefixPaths(
            segs, InodeNamespaceIdPaths(subtree, id)
          )
          ensures path in InodeNamespaceIdPaths(
                            InodeTreeRemoveSegments(tree, segs), id
                          )
        {
          if path != [] {
            var name, suffix :|
              name in tree.children &&
              suffix in InodeNamespaceIdPaths(
                          tree.children[name], id
                        ) &&
              path == [name] + suffix;
            if name == segs[0] {
              if suffix in InodePrefixPaths(
                             segs[1..],
                             InodeNamespaceIdPaths(subtree, id)
                           ) {
                var removedSuffix :|
                  removedSuffix in InodeNamespaceIdPaths(subtree, id) &&
                  suffix == segs[1..] + removedSuffix;
                assert path == segs + removedSuffix;
                assert path in InodePrefixPaths(
                                 segs, InodeNamespaceIdPaths(subtree, id)
                               );
              }
              assert suffix !in InodePrefixPaths(
                  segs[1..],
                  InodeNamespaceIdPaths(subtree, id)
                );
            }
          }
        }
      }
    }
  }

  lemma {:isolate_assertions} InodeTreeAttachSubtreeProperties(
    tree: InodeTree,
    inodes: map<InodeId, InodeRecord>,
    segs: seq<string>,
    subtree: InodeTree
  )
    requires InodeTreeWellFormed(tree, inodes)
    requires InodeTreeWellFormed(subtree, inodes)
    requires InodeTreeCanInsert(inodes, tree, segs)
    ensures InodeTreeWellFormed(
              InodeTreeSetSubtreeSegments(tree, segs, subtree), inodes
            )
    ensures InodeFsLookupTreeSegments(
              inodes,
              InodeTreeSetSubtreeSegments(tree, segs, subtree),
              segs
            ) == Result.Ok(subtree)
    ensures forall id ::
              InodeNamespaceIdPaths(
                InodeTreeSetSubtreeSegments(tree, segs, subtree), id
              ) == InodeNamespaceIdPaths(tree, id) +
              InodePrefixPaths(
                segs, InodeNamespaceIdPaths(subtree, id)
              )
    decreases |segs|
  {
    if |segs| == 1 {
      assert segs == [segs[0]];
    } else {
      InodeTreeAttachSubtreeProperties(
        tree.children[segs[0]],
        inodes,
        segs[1..],
        subtree
      );
      assert [segs[0]] + segs[1..] == segs;
      forall id
        ensures InodeNamespaceIdPaths(
                  InodeTreeSetSubtreeSegments(tree, segs, subtree), id
                ) == InodeNamespaceIdPaths(tree, id) +
                     InodePrefixPaths(
                       segs, InodeNamespaceIdPaths(subtree, id)
                     )
      {
        hide InodeTreeWellFormed;
        Lookup.InodePrefixPathsCompose(
          [segs[0]],
          segs[1..],
          InodeNamespaceIdPaths(subtree, id)
        );
        assert InodeNamespaceIdPaths(
            InodeTreeSetSubtreeSegments(tree.children[segs[0]], segs[1..], subtree), id
          ) == InodeNamespaceIdPaths(tree.children[segs[0]], id) +
                    InodePrefixPaths(segs[1..], InodeNamespaceIdPaths(subtree, id));
      }
    }
  }

  lemma {:isolate_assertions} InodeTreeRelocateSubtreeProperties(
    tree: InodeTree,
    inodes: map<InodeId, InodeRecord>,
    source: seq<string>,
    target: seq<string>,
    subtree: InodeTree
  )
    requires InodeTreeWellFormed(tree, inodes)
    requires InodeFsLookupTreeSegments(inodes, tree, source) ==
             Result.Ok(subtree)
    requires InodeTreeCanInsert(inodes, tree, target)
    requires InodeSegmentsDisjoint(source, target)
    requires InodeFsLookupTreeSegments(
               inodes,
               InodeTreeSetSubtreeSegments(tree, target, subtree),
               source
             ) == Result.Ok(subtree)
    ensures InodeTreeWellFormed(
              InodeTreeRemoveSegments(
                InodeTreeSetSubtreeSegments(tree, target, subtree),
                source
              ),
              inodes
            )
    ensures forall id ::
              InodeNamespaceRefCount(
                InodeTreeRemoveSegments(
                  InodeTreeSetSubtreeSegments(tree, target, subtree),
                  source
                ),
                id
              ) == InodeNamespaceRefCount(tree, id)
    ensures InodeNamespaceIds(
              InodeTreeRemoveSegments(
                InodeTreeSetSubtreeSegments(tree, target, subtree),
                source
              )
            ) == InodeNamespaceIds(tree)
  {
    C.KernelLookupTreeWellFormed(inodes, tree, source, subtree);
    InodeTreeAttachSubtreeProperties(
      tree, inodes, target, subtree
    );
    var attached :=
      InodeTreeSetSubtreeSegments(tree, target, subtree);
    InodeTreeDetachSubtreeProperties(
      attached, inodes, source, subtree
    );
    var result := InodeTreeRemoveSegments(attached, source);
    forall id
      ensures InodeNamespaceRefCount(result, id) ==
              InodeNamespaceRefCount(tree, id)
    {
      var before := InodeNamespaceIdPaths(tree, id);
      var subtreePaths := InodeNamespaceIdPaths(subtree, id);
      var sourcePaths := InodePrefixPaths(source, subtreePaths);
      var targetPaths := InodePrefixPaths(target, subtreePaths);
      var attachedPaths := InodeNamespaceIdPaths(attached, id);
      var resultPaths := InodeNamespaceIdPaths(result, id);

      Lookup.InodeLookupPrefixPathsSubset(
        inodes, tree, source, subtree, id
      );
      Lookup.InodeInsertPrefixPathsDisjoint(
        inodes, tree, target, subtreePaths, id
      );
      Lookup.InodeDisjointPrefixPaths(
        source, target, subtreePaths, subtreePaths
      );
      Lookup.InodePrefixPathsCardinality(source, subtreePaths);
      Lookup.InodePrefixPathsCardinality(target, subtreePaths);

      assert sourcePaths <= before;
      assert before * targetPaths == {};
      assert sourcePaths * targetPaths == {};
      assert attachedPaths == before + targetPaths;
      assert resultPaths == attachedPaths - sourcePaths;
      assert sourcePaths <= attachedPaths;
      assert |attachedPaths| == |before| + |targetPaths|;
      assert |resultPaths| == |attachedPaths| - |sourcePaths|;
      assert |sourcePaths| == |targetPaths|;
      assert |resultPaths| == |before|;
    }
    assert forall id ::
        id in InodeNamespaceIds(result) <==>
              id in InodeNamespaceIds(tree) by {
      forall id
        ensures id in InodeNamespaceIds(result) <==>
                id in InodeNamespaceIds(tree)
      {
        Lookup.InodeNamespaceIdRefCount(result, id);
        Lookup.InodeNamespaceIdRefCount(tree, id);
      }
    }
  }

  // The working directory of a renamed tree is a directory in that tree.
  ghost predicate RenamedWorkingDirectoryFields(data: InodeFileSystemData)
  {
    data.cwd == "" ||
    exists segments ::
      data.cwd == BuildPath(true, segments) &&
      var found := InodeFsLookupTreeSegments(data.inodes, data.namespace, segments);
      found.Ok? && data.inodes[found.v.id].node.Directory?
  }

  lemma UnnamedWorkingDirectoryValid(data: InodeFileSystemData)
    requires data.namespace.id in data.inodes && data.inodes[data.namespace.id].node.Directory?
    requires InodeNamespaceWellFormed(data)
    requires InodeUniqueHostKeys(data)
    requires forall id | id in data.inodes ::
               InodeStorageConsistent(data.inodes[id]) && InodeKindConsistent(data.inodes[id])
    requires InodeValidLinkObservations(data)
    ensures ValidInodeFileSystemData(data.(cwd := ""))
  {
    hide *;
    reveal ValidInodeFileSystemData(), WorkingDirectoryValid();
    reveal InodeNamespaceWellFormed(), InodeUniqueHostKeys(), InodeValidLinkObservations();
  }

  lemma CanonicalWorkingDirectory(fs: InodeFileSystem)
    ensures RenamedWorkingDirectoryFields(fs)
  {
    reveal WorkingDirectoryValid();
    if fs.cwd != "" {
      assert fs.cwd == BuildPath(true, PathSegments(fs.cwd));
    }
  }

  lemma WorkingDirectoryAfterRename(
    fs: InodeFileSystem, source: seq<string>, target: seq<string>,
    subtree: InodeTree, result: InodeFileSystemData
  )
    requires InodeSegmentsDisjoint(source, target)
    requires InodeTreeCanInsert(fs.inodes, fs.namespace, target)
    requires InodeFsLookupTreeSegments(fs.inodes, fs.namespace, source) == Result.Ok(subtree)
    requires result.namespace == InodeTreeRemoveSegments(
                                   InodeTreeSetSubtreeSegments(fs.namespace, target, subtree), source)
    requires result.inodes == fs.inodes
    requires result.cwd == RenamedWorkingDirectory(fs.cwd, source, target)
    ensures RenamedWorkingDirectoryFields(result)
  {
    reveal WorkingDirectoryValid();
    if fs.cwd == "" { return; }
    var cwd := PathSegments(fs.cwd);
    var attached := InodeTreeSetSubtreeSegments(fs.namespace, target, subtree);
    Lookup.InodeLookupAttached(fs.inodes, fs.namespace, target, subtree);
    if source <= cwd {
      var rest := cwd[|source|..];
      assert cwd == source + rest;
      Lookup.InodeLookupSplit(fs.inodes, fs.namespace, source, rest);
      Lookup.InodeLookupSplit(fs.inodes, attached, target, rest);
      assert !(source <= target + rest);
      Lookup.InodeLookupAfterRemove(fs.inodes, attached, source, target + rest);
      assert result.cwd == BuildPath(true, target + rest);
    } else {
      if target <= cwd {
        Lookup.InodeLookupSplit(fs.inodes, fs.namespace, target, cwd[|target|..]);
        assert cwd == target + cwd[|target|..];
        assert false;
      }
      Lookup.InodeLookupAfterAttach(fs.inodes, fs.namespace, target, subtree, cwd);
      Lookup.InodeLookupAfterRemove(fs.inodes, attached, source, cwd);
      assert result.cwd == BuildPath(true, cwd);
    }
  }

  lemma {:isolate_assertions} InodeFsRenameValid(
    fs: InodeFileSystem,
    source: Path,
    target: Path
  )
    ensures ValidInodeFileSystemData(
              InodeFsRename(fs, source, target).(cwd := "")
            )
    ensures RenamedWorkingDirectoryFields(InodeFsRename(fs, source, target))
  {
    hide RenamedWorkingDirectory(), RenamedWorkingDirectoryFields();
    hide FsSegments(), FsAbsolutePath(), PathSegments();
    var result := InodeFsRename(fs, source, target);
    if result == fs {
      CanonicalWorkingDirectory(fs);
      UnnamedWorkingDirectoryValid(fs);
    }
    if result != fs {
      var sourceSegs := FsSegments(fs, source);
      var targetSegs := FsSegments(fs, target);
      assert |sourceSegs| > 0 && |targetSegs| > 0;
      assert InodeFsContainsPath(fs, source);
      var sourceTree := InodeFsLookupTreeSegments(
        fs.inodes, fs.namespace, sourceSegs
      ).v;
      var withoutTarget :=
        if InodeFsContainsPath(fs, target) then
          InodeFsRemovePath(fs, target)
        else
          fs;
      if InodeFsContainsPath(fs, target) {
        Remove.InodeFsRemovePathValid(fs, target);
      }
      assert ValidInodeFileSystemData(withoutTarget);
      var safeWithoutTarget: InodeFileSystem := withoutTarget;
      assert InodeTreeCanInsert(
          withoutTarget.inodes,
          withoutTarget.namespace,
          targetSegs
        );
      assert InodeFsLookupTreeSegments(
          withoutTarget.inodes,
          withoutTarget.namespace,
          sourceSegs
        ) == Result.Ok(sourceTree);
      var attached := InodeTreeSetSubtreeSegments(
        withoutTarget.namespace, targetSegs, sourceTree
      );
      assert InodeFsLookupTreeSegments(
          withoutTarget.inodes, attached, sourceSegs
        ) == Result.Ok(sourceTree);
      if sourceSegs == targetSegs {
        assert InodeFsContainsPath(fs, target);
        assert InodeFsLookupId(fs, source) ==
               InodeFsLookupId(fs, target);
        assert InodeSameObject(fs, source, target);
      }
      assert sourceSegs != targetSegs;
      if |sourceSegs| <= |targetSegs| {
        if |sourceSegs| == |targetSegs| {
          assert targetSegs[..|sourceSegs|] == targetSegs;
        }
        assert targetSegs[..|sourceSegs|] != sourceSegs;
      } else {
        if |targetSegs| == |sourceSegs| {
          assert sourceSegs[..|targetSegs|] == sourceSegs;
        }
        assert sourceSegs[..|targetSegs|] != targetSegs;
      }
      assert InodeSegmentsDisjoint(sourceSegs, targetSegs);

      InodeTreeRelocateSubtreeProperties(
        withoutTarget.namespace,
        withoutTarget.inodes,
        sourceSegs,
        targetSegs,
        sourceTree
      );
      assert result.namespace ==
             InodeTreeRemoveSegments(attached, sourceSegs);
      assert result.inodes == withoutTarget.inodes;
      assert InodeTreeWellFormed(result.namespace, result.inodes);
      assert InodeNamespaceIds(result.namespace) ==
             InodeNamespaceIds(withoutTarget.namespace);
      assert result.inodes.Keys ==
             InodeNamespaceIds(result.namespace);
      assert forall id :: (InodeNamespaceRefCount(
                             result.namespace, id
                           ) == InodeNamespaceRefCount(
                                  withoutTarget.namespace, id
                                ));
      assert forall liveId :: (
                                liveId in result.inodes &&
                                FsNodeCanHaveChildren(result.inodes[liveId].node)) ==>
                                InodeNamespaceRefCount(result.namespace, liveId) == 1 by {
        forall liveId | liveId in result.inodes &&
                        FsNodeCanHaveChildren(result.inodes[liveId].node)
          ensures InodeNamespaceRefCount(
                    result.namespace, liveId
                  ) == 1
        {
          assert InodeNamespaceRefCount(
              result.namespace, liveId
            ) == InodeNamespaceRefCount(
                        withoutTarget.namespace, liveId
                      );
        }
      }
      assert InodeNamespaceWellFormed(result);
      assert InodeUniqueHostKeys(result);
      assert forall liveId :: liveId in result.inodes ==>
                                InodeStorageConsistent(result.inodes[liveId]) &&
                                InodeKindConsistent(result.inodes[liveId]) by {
        forall liveId | liveId in result.inodes
          ensures InodeStorageConsistent(result.inodes[liveId]) &&
                  InodeKindConsistent(result.inodes[liveId])
        {
          assert result.inodes[liveId] ==
                 withoutTarget.inodes[liveId];
        }
      }
      assert InodeValidLinkObservations(withoutTarget);
      assert InodeValidLinkObservations(result) by {
        forall liveId | liveId in result.inodes
          ensures result.inodes[liveId].links.LinkCountKnown? &&
                  (result.inodes[liveId].node.Directory? ==>
                     0 < result.inodes[liveId].links.count &&
                     InodeNamespaceRefCount(result.namespace, liveId) <=
                     result.inodes[liveId].links.count)
        {
          assert result.inodes[liveId] == withoutTarget.inodes[liveId];
          assert InodeNamespaceRefCount(result.namespace, liveId) ==
                 InodeNamespaceRefCount(withoutTarget.namespace, liveId);
          assert withoutTarget.inodes[liveId].links.LinkCountKnown?;
          hide *;
        }
      }
      assert result.namespace.id == withoutTarget.namespace.id;
      assert result.namespace.id in result.inodes;
      assert result.inodes[result.namespace.id].node.Directory?;
      WorkingDirectoryAfterRename(
        safeWithoutTarget, sourceSegs, targetSegs, sourceTree, result
      );
      UnnamedWorkingDirectoryValid(result);
    }
    hide *;
  }

  lemma InodeRenameSameObjectNoop(
    fs: InodeFileSystem,
    source: Path,
    target: Path
  )
    requires InodeSameObject(fs, source, target)
    ensures InodeFsRename(fs, source, target) == fs
  {
    assert InodeFsRename(fs, source, target) == fs;
  }

  // A working directory spelled from looked-up components is a canonical path.
  lemma RenamedWorkingDirectoryValid(data: InodeFileSystemData)
    requires InodeTreeWellFormed(data.namespace, data.inodes)
    requires RenamedWorkingDirectoryFields(data)
    ensures WorkingDirectoryValid(data)
  {
    hide *;
    reveal RenamedWorkingDirectoryFields(), WorkingDirectoryValid();
    if data.cwd != "" {
      var segments :| data.cwd == BuildPath(true, segments) &&
                      var found := InodeFsLookupTreeSegments(
                                     data.inodes, data.namespace, segments);
                      found.Ok? && data.inodes[found.v.id].node.Directory?;
      var tree := InodeFsLookupTreeSegments(data.inodes, data.namespace, segments).v;
      LookupSegmentsSimple(data.inodes, data.namespace, segments, tree);
      BuiltSegmentsFields(segments);
    }
  }

  lemma InodeFsRenameResultValid(fs: FileSystem, source: Path, target: Path)
    requires FsContainsPath(fs, source)
    ensures ValidInodeFileSystemData(InodeFsRename(fs, source, target))
  {
    hide *;
    reveal FsContainsPath();
    InodeFsRenameValid(fs, source, target);
    var candidate := InodeFsRename(fs, source, target);
    assert InodeTreeWellFormed(candidate.namespace, candidate.inodes) by {
      reveal ValidInodeFileSystemData(), InodeNamespaceWellFormed();
    }
    RenamedWorkingDirectoryValid(candidate);
    reveal ValidInodeFileSystemData(), InodeNamespaceWellFormed(), InodeUniqueHostKeys(), InodeValidLinkObservations();
  }

  lemma RenameFsIsInodeFsRename(
    fs: FileSystem,
    source: Path,
    target: Path
  )
    requires FsContainsPath(fs, source)
    ensures RenameFs(fs, source, target) ==
            InodeFsRename(fs, source, target)
    ensures InodeSameObject(fs, source, target) ==>
              RenameFs(fs, source, target) == fs
  {
    hide *;
    reveal RenameFs(), FsContainsPath();
    InodeFsRenameResultValid(fs, source, target);
    if InodeSameObject(fs, source, target) {
      InodeRenameSameObjectNoop(fs, source, target);
    }
  }
}
