include "../Spec/RmSpec.dfy"

module RmProof {
  import BenchIO
  import C = IOContract
  import Sequences
  import opened BenchWorld
  import opened Emission
  import opened RmSchema
  import opened RmSpec

  // The identities of the files in `fs`. Removals add none, so the recursion through directories ends.
  ghost function HostKeys(fs: FileSystem): set<HostInodeKey>
  {
    set id: InodeId | id in fs.inodes :: fs.inodes[id].hostKey
  }

  lemma StatusKey(context: Context, fs: FileSystem, path: Path, status: IOResult<FileTimeStatus>)
    requires Looked(context, fs, path, status) && status.Ok?
    ensures HostInodeKey(status.v.device, status.v.inode) in HostKeys(fs)
  {
  }

  lemma RemovalKeys(before: FileSystem, after: FileSystem, path: Path, directory: bool,
                    now: int, trusted: TrustedFilesystemRequest -> TrustedFilesystemResult, ok: bool, err: int)
    requires if directory then C.RemoveDirectorySpec(before, now, trusted, after, path, ok, err)
             else C.UnlinkPathSpec(before, now, trusted, after, path, ok, err)
    ensures HostKeys(after) <= HostKeys(before)
  {
    assert (if ok then C.EntryRemovalEffectFields(before, path, directory, after)
            else C.FailedFilesystemEffectFields(before, after)) by {
      hide *;
      reveal C.RemoveDirectorySpec;
      reveal C.UnlinkPathSpec;
      reveal C.TrustedFilesystemEffectContractFields;
      reveal C.ValidFilesystemObservation;
    }
    hide *;
    reveal C.EntryRemovalEffectFields;
    reveal C.FailedFilesystemEffectFields;
    reveal C.TraversalRecordEffectFields;
    reveal C.ParentDirectoryEffectFields;
    reveal HostKeys;
    assert after.inodes.Keys <= before.inodes.Keys;
    forall id | id in after.inodes
      ensures after.inodes[id].hostKey == before.inodes[id].hostKey
    {
    }
    forall key | key in HostKeys(after)
      ensures key in HostKeys(before)
    {
      var id :| id in after.inodes && after.inodes[id].hostKey == key;
    }
  }

  // One more removal at the end of a sequence of them.
  lemma Extend(before: FileSystem, after: FileSystem, removals: seq<Removal>, next: Removal)
    requires Linked(before, after, removals) && next.before == after
    ensures Linked(before, next.after, removals + [next])
    ensures Printouts(removals + [next]) == Printouts(removals) + next.parts
    ensures AnyFailed(removals + [next]) == (AnyFailed(removals) || next.failed)
    ensures AnyBlocks(removals + [next]) == (AnyBlocks(removals) || next.blocks)
  {
    var extended := removals + [next];
    var pieces := seq(|extended|, i requires 0 <= i < |extended| => extended[i].parts);
    var earlier := seq(|removals|, i requires 0 <= i < |removals| => removals[i].parts);
    assert pieces[..|pieces| - 1] == earlier;
    assert extended[|removals|] == next;
    assert forall i | 0 <= i < |removals| :: extended[i] == removals[i];
  }

  twostate lemma ReportImpliesSpec(raw: RmCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
    ensures Spec(raw, io, exit)
  {
  }
}
