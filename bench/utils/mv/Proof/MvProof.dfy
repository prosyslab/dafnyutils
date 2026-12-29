include "../Spec/MvSpec.dfy"

module MvProof {
  import BenchIO
  import C = IOContract
  import Errno = Errnos
  import Decimal
  import PathNames
  import opened BenchWorld
  import opened Emission
  import opened MvSchema
  import opened MvSpec

  // ----- decimal numbers -----

  function DigitsValue(digits: string): nat
    requires forall i | 0 <= i < |digits| :: '0' <= digits[i] <= '9'
  {
    if digits == [] then 0
    else DigitsValue(digits[..|digits| - 1]) * 10 + (digits[|digits| - 1] as int - '0' as int)
  }

  // The digits of a positive number: at least one, and the first one is not 0.
  predicate Canonical(digits: string)
  {
    |digits| > 0 && digits[0] != '0' && forall i | 0 <= i < |digits| :: '0' <= digits[i] <= '9'
  }

  lemma DigitText(digit: nat)
    requires digit < 10
    ensures '0' <= "0123456789"[digit] <= '9'
    ensures "0123456789"[digit] as int - '0' as int == digit
    ensures "0123456789"[digit] == '0' <==> digit == 0
  {
    assert "0123456789" == ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9'];
  }

  lemma NatTextValue(value: nat)
    ensures forall i | 0 <= i < |Decimal.NatText(value)| :: '0' <= Decimal.NatText(value)[i] <= '9'
    ensures value > 0 ==> Canonical(Decimal.NatText(value))
    ensures DigitsValue(Decimal.NatText(value)) == value
  {
    var text := Decimal.NatText(value);
    if value < 10 {
      DigitText(value);
      assert text == ["0123456789"[value]];
      assert text[..0] == [];
    } else {
      NatTextValue(value / 10);
      DigitText(value % 10);
      var head := Decimal.NatText(value / 10);
      assert text == head + ["0123456789"[value % 10]];
      assert text[..|text| - 1] == head;
    }
  }

  lemma CanonicalPositive(digits: string)
    requires Canonical(digits)
    ensures DigitsValue(digits) > 0
    decreases |digits|
  {
    if |digits| > 1 {
      var head := digits[..|digits| - 1];
      assert head[0] == digits[0];
      CanonicalPositive(head);
    }
  }

  lemma ValueText(digits: string)
    requires Canonical(digits)
    ensures Decimal.NatText(DigitsValue(digits)) == digits
    decreases |digits|
  {
    var last := digits[|digits| - 1] as int - '0' as int;
    DigitText(last);
    assert "0123456789"[last] == digits[|digits| - 1] by {
      assert "0123456789" == ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9'];
    }
    if |digits| == 1 {
      assert digits[..0] == [];
      assert digits == [digits[0]];
    } else {
      var head := digits[..|digits| - 1];
      assert head[0] == digits[0];
      CanonicalPositive(head);
      ValueText(head);
      var value := DigitsValue(digits);
      assert value == DigitsValue(head) * 10 + last;
      assert value / 10 == DigitsValue(head) && value % 10 == last;
      assert digits == head + [digits[|digits| - 1]];
    }
  }

  // `name` is base.~N~ exactly if what stands between is a canonical number.
  lemma BackupName(name: string, base: string)
    ensures var start := |base| + 2;
            var numbered := |name| > start + 1 && name[..start] == base + ".~" && name[|name| - 1] == '~' &&
                            Canonical(name[start..|name| - 1]);
            (numbered ==>
               DigitsValue(name[start..|name| - 1]) >= 1 &&
               name == PathNames.NumberedBackupPath(base, DigitsValue(name[start..|name| - 1]))) &&
            (!numbered ==> forall n: nat | n >= 1 :: name != PathNames.NumberedBackupPath(base, n))
  {
    var start := |base| + 2;
    if |name| > start + 1 && name[..start] == base + ".~" && name[|name| - 1] == '~' &&
       Canonical(name[start..|name| - 1])
    {
      var digits := name[start..|name| - 1];
      CanonicalPositive(digits);
      ValueText(digits);
      assert name == name[..start] + digits + [name[|name| - 1]];
    } else {
      forall n: nat | n >= 1
        ensures name != PathNames.NumberedBackupPath(base, n)
      {
        var text := PathNames.NumberedBackupPath(base, n);
        NatTextValue(n);
        assert text == base + ".~" + Decimal.NatText(n) + "~";
        assert text[..start] == base + ".~";
        assert text[start..|text| - 1] == Decimal.NatText(n);
      }
    }
  }

  lemma SameNumber(base: string, n: nat, m: nat)
    requires PathNames.NumberedBackupPath(base, n) == PathNames.NumberedBackupPath(base, m)
    ensures n == m
  {
    var start := |base| + 2;
    var one, two := PathNames.NumberedBackupPath(base, n), PathNames.NumberedBackupPath(base, m);
    assert one[start..|one| - 1] == Decimal.NatText(n);
    assert two[start..|two| - 1] == Decimal.NatText(m);
    NatTextValue(n);
    NatTextValue(m);
  }

  // ----- paths -----

  lemma PlainName(given: string, end: nat)
    requires end <= |given| && PathNames.SlashesOnly(given[end..])
    requires end == 0 || given[end - 1] != '/'
    ensures (exists name: string, trailing: string :: PathNames.LastComponentSplit(given, "", name, trailing))
       <==> end > 0 && '/' !in given[..end]
  {
    if end > 0 && '/' !in given[..end] {
      assert given == "" + given[..end] + given[end..];
      assert PathNames.LastComponentSplit(given, "", given[..end], given[end..]);
    }
    if exists name: string, trailing: string :: PathNames.LastComponentSplit(given, "", name, trailing) {
      var name, trailing :| PathNames.LastComponentSplit(given, "", name, trailing);
      assert given == name + trailing;
      assert name[|name| - 1] != '/' by {
        assert name[|name| - 1] in name;
      }
      assert given[|name| - 1] == name[|name| - 1];
      if |name| < end {
        assert given[end - 1] == trailing[end - 1 - |name|];
        assert false;
      }
      if end < |name| {
        assert given[|name| - 1] == given[end..][|name| - 1 - end];
        assert false;
      }
      assert given[..end] == name;
    }
  }

  // A path that ends in "/." names no entry that a rename could create or replace.
  lemma DotEntry(directory: string)
    ensures !C.IsNonRootRawEntryPathFields(directory + "/.")
  {
    var path := directory + "/.";
    assert path[|path| - 1] == '.' && path[|path| - 2] == '/';
    assert C.HasRawTerminalSpecialFields(path);
  }

  // A path has one last component.
  lemma OneBase(path: string, base: string)
    requires BaseName(path, base)
    ensures BaseName(path, ".") <==> base == "."
    ensures BaseName(path, "..") <==> base == ".."
  {
    var before :| SplitName(path, before, base);
    forall other: string | BaseName(path, other)
      ensures other == base
    {
      var head :| SplitName(path, head, other);
      if !PathNames.SlashesOnly(path) {
        var rest :| PathNames.LastComponentSplit(path, before, base, rest);
        var tail :| PathNames.LastComponentSplit(path, head, other, tail);
        OneSplit(path, before, base, rest, head, other, tail);
      }
    }
  }

  lemma OneSplit(
    path: string, before: string, name: string, rest: string, head: string, other: string, tail: string)
    requires PathNames.LastComponentSplit(path, before, name, rest)
    requires PathNames.LastComponentSplit(path, head, other, tail)
    ensures name == other
  {
    var end := |before| + |name|;
    var stop := |head| + |other|;
    assert path[end - 1] == name[|name| - 1];
    assert name[|name| - 1] in name;
    assert path[stop - 1] == other[|other| - 1];
    assert other[|other| - 1] in other;
    if end < stop {
      assert path[stop - 1] == rest[stop - 1 - end];
      assert false;
    }
    if stop < end {
      assert path[end - 1] == tail[end - 1 - stop];
      assert false;
    }
    if |before| < |head| {
      assert path[|head| - 1] == '/';
      assert path[|head| - 1] == name[|head| - 1 - |before|];
      assert name[|head| - 1 - |before|] in name;
      assert false;
    }
    if |head| < |before| {
      assert path[|before| - 1] == '/';
      assert path[|before| - 1] == other[|before| - 1 - |head|];
      assert other[|before| - 1 - |head|] in other;
      assert false;
    }
    assert name == path[|before|..end];
    assert other == path[|head|..stop];
  }

  // The refusal and the configuration depend only on these two variables.
  lemma SameEnvironment(part: map<string, string>, env: map<string, string>, raw: MvCmdRaw)
    requires forall key | key in {"VERSION_CONTROL", "SIMPLE_BACKUP_SUFFIX"} ::
               (key in part <==> key in env) && (key in part ==> part[key] == env[key])
    ensures BackupRefusal(part, raw) == BackupRefusal(env, raw)
    ensures forall settings :: Configured(part, raw, settings) ==> Configured(env, raw, settings)
  {
    assert "VERSION_CONTROL" in {"VERSION_CONTROL", "SIMPLE_BACKUP_SUFFIX"};
    assert "SIMPLE_BACKUP_SUFFIX" in {"VERSION_CONTROL", "SIMPLE_BACKUP_SUFFIX"};
    assert ControlText(part, raw) == ControlText(env, raw);
    assert Control(part, raw) == Control(env, raw);
  }

  // ----- temporary names -----

  // `path` is a temporary name in `parent` with a number below `k`.
  ghost predicate TemporaryBelow(parent: string, k: nat, path: string)
  {
    exists j: nat | j < k :: path == parent + "CuTmp" + Decimal.NatText(j)
  }

  lemma TemporaryBeside(destination: string, parent: string, name: string, k: nat)
    requires SplitName(destination, parent, name)
    ensures Beside(destination, parent + "CuTmp" + Decimal.NatText(k))
  {
    var leaf := "CuTmp" + Decimal.NatText(k);
    NatTextValue(k);
    assert '/' !in leaf;
    assert parent + "CuTmp" + Decimal.NatText(k) == parent + leaf;
  }

  // The next temporary name is not among the earlier ones.
  lemma TemporaryNew(parent: string, k: nat, taken: set<string>)
    requires forall path | path in taken :: TemporaryBelow(parent, k, path)
    ensures parent + "CuTmp" + Decimal.NatText(k) !in taken
    ensures forall path | path in taken + {parent + "CuTmp" + Decimal.NatText(k)} ::
              TemporaryBelow(parent, k + 1, path)
  {
    var next := parent + "CuTmp" + Decimal.NatText(k);
    forall j: nat | j < k
      ensures next != parent + "CuTmp" + Decimal.NatText(j)
    {
      var start := |parent + "CuTmp"|;
      assert next[start..] == Decimal.NatText(k);
      assert (parent + "CuTmp" + Decimal.NatText(j))[start..] == Decimal.NatText(j);
      NatTextValue(j);
      NatTextValue(k);
    }
    forall path | path in taken + {next}
      ensures TemporaryBelow(parent, k + 1, path)
    {
      if path != next {
        var j: nat :| j < k && path == parent + "CuTmp" + Decimal.NatText(j);
        assert j < k + 1;
      }
    }
  }

  // ----- calls that failed -----

  lemma UnchangedSame(fs: FileSystem)
    ensures C.FailedFilesystemEffectFields(fs, fs)
  {
    forall id | id in fs.inodes && fs.inodes[id].node.Symlink?
      ensures fs.inodes[id] == fs.inodes[id].(
                               node := WithNodeTimes(fs.inodes[id].node, NodeTimes(fs.inodes[id].node)))
    {
    }
  }

  lemma UnchangedTwice(a: FileSystem, b: FileSystem, c: FileSystem)
    requires C.FailedFilesystemEffectFields(a, b) && C.FailedFilesystemEffectFields(b, c)
    ensures C.FailedFilesystemEffectFields(a, c)
  {
  }

  lemma FailedLink(
    context: Context, before: FileSystem, earlier: string, path: string, after: FileSystem, err: int)
    requires LinkedTo(context, before, earlier, path, after, err) && err == Errno.EEXIST
    ensures C.FailedFilesystemEffectFields(before, after)
  {
    var ok :| C.CreateHardLinkSpec(before, context.now, context.trusted, after, earlier, path, ok, err);
    var request := FilesystemCreateHardLink(before, earlier, path, context.now, false);
    C.FilesystemObservationStatus(request, context.trusted(request));
  }

  lemma TakenName(
    context: Context, direct: FileSystem, start: FileSystem, earlier: string, path: string, after: FileSystem)
    requires C.FailedFilesystemEffectFields(direct, start)
    requires LinkedTo(context, start, earlier, path, after, Errno.EEXIST)
    ensures Taken(context, direct, earlier, path)
  {
  }

  // ----- the run -----

  lemma Appended(outcomes: seq<Outcome>, outcome: Outcome)
    ensures Printouts(outcomes + [outcome]) == Printouts(outcomes) + outcome.parts
    ensures AnyFailed(outcomes + [outcome]) == (AnyFailed(outcomes) || outcome.failed)
  {
    var all := outcomes + [outcome];
    assert all[..|all| - 1] == outcomes;
    assert all[|all| - 1] == outcome;
    if AnyFailed(outcomes) {
      var k :| 0 <= k < |outcomes| && outcomes[k].failed;
      assert all[k].failed;
    }
    if AnyFailed(all) && !outcome.failed {
      var k :| 0 <= k < |all| && all[k].failed;
      assert outcomes[k].failed;
    }
  }

  lemma NoOutcomes()
    ensures Printouts([]) == [] && !AnyFailed([])
  {
  }

  lemma Extended(outcomes: seq<Outcome>, outcome: Outcome)
    ensures forall k | 0 <= k <= |outcomes| :: (outcomes + [outcome])[..k] == outcomes[..k]
  {
  }

  twostate lemma ReportImpliesSpec(raw: MvCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
    ensures Spec(raw, io, exit)
  {
  }
}
