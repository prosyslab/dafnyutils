include "../Spec/LsSpec.dfy"

module LsProof {
  import BenchIO
  import C = IOContract
  import Sequences
  import opened BenchWorld
  import opened Emission
  import opened LsSchema
  import opened LsTime
  import opened LsSpec

  // ---- SIZE has one reading

  function Saturated(value: nat): nat
  {
    if value < Limit then value else Limit
  }

  lemma SaturatedStep(value: nat, base: nat, digit: nat)
    requires 0 < base
    ensures Saturated(Saturated(value) * base + digit) == Saturated(value * base + digit)
  {
    if value >= Limit {
      assert Limit * base >= Limit;
      assert value * base >= value;
    }
  }

  lemma ValueOfNext(text: string, start: nat, end: nat, base: nat)
    requires start <= end < |text|
    ensures ValueOf(text[start..end + 1], base) == ValueOf(text[start..end], base) * base + DigitValue(text[end])
  {
    assert text[start..end + 1][..end - start] == text[start..end];
  }

  lemma PowPositive(base: nat, exponent: nat)
    requires 0 < base
    ensures 0 < Pow(base, exponent)
  {
  }

  // The verdict does not depend on how large a number that is too large is.
  lemma VerdictSaturates(value: nat, rest: string, unit: string)
    ensures Verdict(Saturated(value), rest, unit) == Verdict(value, rest, unit)
  {
    if value >= Limit && rest != "" && Power(rest[0]) != 0 {
      var base: nat := if SuffixLength(rest) == 2 then 1000 else 1024;
      var scale := Pow(base, Power(rest[0]));
      PowPositive(base, Power(rest[0]));
      assert value * scale >= value;
      assert Limit * scale >= Limit;
    }
  }

  lemma RunUnique(text: string, from: nat, first: nat, second: nat, digits: string)
    requires MaximalRun(text, from, first, digits) && MaximalRun(text, from, second, digits)
    ensures first == second
  {
    if first < second {
      assert text[first] in digits;
    } else if second < first {
      assert text[second] in digits;
    }
  }

  lemma LeadingNumberUnique(text: string, first: Lead, second: Lead)
    requires LeadingNumber(text, first) && LeadingNumber(text, second)
    ensures first == second
  {
    var blank1: nat :| MaximalRun(text, 0, blank1, Blanks) &&
                       var at := if blank1 < |text| && text[blank1] == '+' then blank1 + 1 else blank1;
                       if at < |text| && text[at] in "0123456789" then NumberAt(text, at, first)
                       else if text != "" && text[0] in SuffixLetters then first == Number(1, text)
                       else first == NoNumber;
    var blank2: nat :| MaximalRun(text, 0, blank2, Blanks) &&
                       var at := if blank2 < |text| && text[blank2] == '+' then blank2 + 1 else blank2;
                       if at < |text| && text[at] in "0123456789" then NumberAt(text, at, second)
                       else if text != "" && text[0] in SuffixLetters then second == Number(1, text)
                       else second == NoNumber;
    RunUnique(text, 0, blank1, blank2, Blanks);
    var at := if blank1 < |text| && text[blank1] == '+' then blank1 + 1 else blank1;
    if at < |text| && text[at] in "0123456789" {
      var radix := RadixAt(text, at);
      var end1: nat :| MaximalRun(text, radix.start, end1, radix.digits) &&
                       first == Number(ValueOf(text[radix.start..end1], radix.base), text[end1..]);
      var end2: nat :| MaximalRun(text, radix.start, end2, radix.digits) &&
                       second == Number(ValueOf(text[radix.start..end2], radix.base), text[end2..]);
      RunUnique(text, radix.start, end1, end2, radix.digits);
    }
  }

  lemma SizeUnique(text: string, first: SizeReading, second: SizeReading)
    requires SizeOf(text, first) && SizeOf(text, second)
    ensures first == second
  {
    var size := if text != "" && text[0] == '\'' then text[1..] else text;
    if !(size != "" && (size <= "human-readable" || size <= "si")) {
      var lead1: Lead :|
        LeadingNumber(size, lead1) &&
        first ==
        match lead1 case NoNumber => Unusable(NotASize, 0) case Number(value, rest) => Verdict(value, rest, UnitText(size));
      var lead2: Lead :|
        LeadingNumber(size, lead2) &&
        second ==
        match lead2 case NoNumber => Unusable(NotASize, 0) case Number(value, rest) => Verdict(value, rest, UnitText(size));
      LeadingNumberUnique(size, lead1, lead2);
    }
  }

  // ---- Accepted and refused values

  lemma RefusedSize(size: string, reading: SizeReading)
    requires SizeOf(size, reading) && reading.Unusable?
    ensures Refused(SizeGiven(size))
    ensures Refusal(SizeGiven(size), Rejected(SizeErrorText(reading.fault, size), 2))
  {
  }

  lemma AcceptedSize(size: string, reading: SizeReading)
    requires SizeOf(size, reading) && !reading.Unusable?
    ensures !Refused(SizeGiven(size))
  {
    forall other | SizeOf(size, other)
      ensures !other.Unusable?
    {
      SizeUnique(size, reading, other);
    }
  }

  lemma UsableSize(size: string, reading: SizeReading)
    requires SizeOf(size, reading) && !Refused(SizeGiven(size))
    ensures !reading.Unusable?
  {
  }

  // ---- The order of names

  lemma NameIrreflexive(a: string)
    ensures !NameLess(a, a)
  {
  }

  lemma NameTransitive(a: string, b: string, c: string)
    requires NameLess(a, b) && NameLess(b, c)
    ensures NameLess(a, c)
  {
    var k :| 0 <= k <= |a| && k < |b| && a[..k] == b[..k] && (k < |a| ==> a[k] < b[k]);
    var m :| 0 <= m <= |b| && m < |c| && b[..m] == c[..m] && (m < |b| ==> b[m] < c[m]);
    if k <= m {
      assert b[..m][..k] == b[..k] && c[..m][..k] == c[..k];
      assert a[..k] == c[..k];
      if k < m {
        assert b[..m][k] == b[k] && c[..m][k] == c[k];
      }
      assert k < |c|;
    } else {
      assert a[..k][..m] == a[..m] && b[..k][..m] == b[..m];
      assert a[..m] == c[..m];
      assert a[..k][m] == a[m] && b[..k][m] == b[m];
    }
  }

  lemma NameTotal(a: string, b: string)
    ensures a == b || NameLess(a, b) || NameLess(b, a)
  {
    var k := 0;
    while k < |a| && k < |b| && a[k] == b[k]
      invariant 0 <= k <= |a| && k <= |b|
      invariant a[..k] == b[..k]
    {
      assert a[..k + 1] == a[..k] + [a[k]] && b[..k + 1] == b[..k] + [b[k]];
      k := k + 1;
    }
    if k == |a| && k == |b| {
      assert a[..k] == a && b[..k] == b;
    } else if k == |a| {
      assert NameLess(a, b) by { assert a[..k] == b[..k]; }
    } else if k == |b| {
      assert NameLess(b, a) by { assert b[..k] == a[..k]; }
    } else if a[k] < b[k] {
      assert NameLess(a, b) by { assert a[..k] == b[..k]; }
    } else {
      assert NameLess(b, a) by { assert b[..k] == a[..k]; }
    }
  }

  // ---- The order of a listing

  ghost predicate Ordered(settings: Settings, entries: seq<Entry>)
  {
    forall i, j | 0 <= i < j < |entries| :: !Precedes(settings, entries[j], entries[i])
  }

  lemma EarlierIrreflexive(settings: Settings, a: Entry)
    ensures !Earlier(settings, a, a)
  {
    NameIrreflexive(a.name);
  }

  lemma EarlierAsymmetric(settings: Settings, a: Entry, b: Entry)
    requires Earlier(settings, a, b)
    ensures !Earlier(settings, b, a)
  {
    if Earlier(settings, b, a) && Weight(settings, a) == Weight(settings, b) {
      NameTransitive(a.name, b.name, a.name);
      NameIrreflexive(a.name);
    }
  }

  // Not coming after is transitive.
  lemma EarlierComplement(settings: Settings, a: Entry, b: Entry, c: Entry)
    requires !Earlier(settings, b, a) && !Earlier(settings, c, b)
    ensures !Earlier(settings, c, a)
  {
    if Earlier(settings, c, a) {
      var x, y, z := Weight(settings, a), Weight(settings, b), Weight(settings, c);
      if x == y && y == z {
        NameTotal(a.name, b.name);
        NameTotal(b.name, c.name);
        if a.name != b.name && b.name != c.name {
          NameTransitive(a.name, b.name, c.name);
          NameTransitive(c.name, a.name, c.name);
          NameIrreflexive(c.name);
        }
      }
    }
  }

  lemma PrecedesAsymmetric(settings: Settings, a: Entry, b: Entry)
    requires Precedes(settings, a, b)
    ensures !Precedes(settings, b, a)
  {
    if settings.reverse {
      EarlierAsymmetric(settings, b, a);
    } else {
      EarlierAsymmetric(settings, a, b);
    }
  }

  lemma PrecedesComplement(settings: Settings, a: Entry, b: Entry, c: Entry)
    requires !Precedes(settings, b, a) && !Precedes(settings, c, b)
    ensures !Precedes(settings, c, a)
  {
    if settings.reverse {
      EarlierComplement(settings, c, b, a);
    } else {
      EarlierComplement(settings, a, b, c);
    }
  }

  lemma PrecedesIrreflexive(settings: Settings, a: Entry)
    ensures !Precedes(settings, a, a)
  {
    EarlierIrreflexive(settings, a);
  }

  // ---- The calls on the live directories

  // ls holds one directory open, `handle`, and nothing has changed its entries since the open.
  ghost predicate Held(context: Context, state: CwdContext, handle: int)
  {
    handle !in context.start.capabilities && handle in state.capabilities &&
    C.Extends(context.start.topology, state.topology) &&
    state ==
    context.start.(topology := state.topology, ordinal := state.ordinal,
    capabilities := context.start.capabilities[handle := state.capabilities[handle]]) &&
    state.capabilities[handle].openedVersion == |state.namespaceHistory| &&
    C.DirectoryCapabilityReadCurrentFields(state.topology, state.capabilities[handle])
  }

  lemma OpenStep(
    context: Context, state: CwdContext, path: Path, dots: bool, held: CwdContext, ok: bool, handle: int, err: int)
    requires During(context, state)
    requires C.OpenDirAtCwdSpec(context.fs, state, context.failures, held, path, dots, ok, handle, err)
    ensures ok ==> Held(context, held, handle)
    ensures !ok ==> During(context, held)
  {
    hide *;
    reveal C.OpenDirAtCwdSpec, C.OpenDirFromCwdTargetContractFields, C.CwdContextReadStepFields, During, Held,
           C.Extends, C.DirectoryCapabilityReadCurrentFields, C.DirectoryCapabilityAnchorCurrentFields;
  }

  lemma ReadStep(
    context: Context, before: CwdContext, handle: int, response: DirectoryResponse, after: CwdContext)
    requires C.CwdContextFields(context.fs, before)
    requires Held(context, before, handle)
    requires Step(context, DirectoryReadNext, handle, before, response, after)
    ensures Held(context, after, handle)
    ensures response.err == 0 && response.read.DirectoryItem? ==>
              |after.capabilities[handle].remaining| < |before.capabilities[handle].remaining|
  {
    var cursor: nat :| C.ContextOperationSpec(
        context.fs, before, context.directories, DirectoryReadNext, handle, 0, "", cursor, cursor, response, after);
    ReadCall(context, before, handle, response, after, cursor);
  }

  lemma {:isolate_assertions} ReadCall(
    context: Context, before: CwdContext, handle: int, response: DirectoryResponse, after: CwdContext, cursor: nat)
    requires C.CwdContextFields(context.fs, before)
    requires Held(context, before, handle)
    requires C.ContextOperationSpec(
               context.fs, before, context.directories, DirectoryReadNext, handle, 0, "", cursor, cursor, response, after)
    ensures Held(context, after, handle)
    ensures response.err == 0 && response.read.DirectoryItem? ==>
              |after.capabilities[handle].remaining| < |before.capabilities[handle].remaining|
  {
    hide *;
    reveal C.ContextOperationSpec, C.DirectoryRequestForContextFields, C.DirectoryOperationSpec,
           C.DirectoryNextCapabilitiesFields, C.DirectoryNextPositionFields, C.DirectoryResponseFields,
           C.CwdContextFields, C.LiveDirectoryTopologyFields, C.DirectoryCapabilityReadCurrentFields,
           C.DirectoryCapabilityAnchorCurrentFields, C.DirectoryReadNextFields, Held;
  }

  lemma CloseStep(
    context: Context, before: CwdContext, handle: int, response: DirectoryResponse, after: CwdContext)
    requires Held(context, before, handle)
    requires Step(context, DirectoryClose, handle, before, response, after)
    ensures During(context, after)
  {
    var cursor: nat :| C.ContextOperationSpec(
        context.fs, before, context.directories, DirectoryClose, handle, 0, "", cursor, cursor, response, after);
    CloseCall(context, before, handle, response, after, cursor);
  }

  lemma CloseCall(
    context: Context, before: CwdContext, handle: int, response: DirectoryResponse, after: CwdContext, cursor: nat)
    requires Held(context, before, handle)
    requires C.ContextOperationSpec(
               context.fs, before, context.directories, DirectoryClose, handle, 0, "", cursor, cursor, response, after)
    ensures During(context, after)
  {
    hide *;
    reveal C.ContextOperationSpec, C.DirectoryRequestForContextFields, C.DirectoryOperationSpec,
           C.DirectoryNextCapabilitiesFields, C.DirectoryNextPositionFields, Held, During;
    assert after.capabilities == context.start.capabilities;
  }

  // The identity of an open directory is one of those known at the start, among them every directory above
  // it, so -R ends.
  lemma HandleKey(context: Context, held: CwdContext, handle: int, answer: IOResult<FileStatus>)
    requires C.Extends(context.start.topology, held.topology)
    requires HandleStatus(context, held, handle, answer) && answer.Ok?
    ensures answer.v.hostKey in context.start.topology.objects.Keys
  {
    var ordinal: nat, next: nat :|
      C.GetOpenDirectoryCapabilityStatusSpec(
        context.statuses, context.failures, ordinal, next, context.fs, held, handle, answer.Ok?,
        C.ResultValue(answer, DEFAULT_FILE_STATUS), C.ResultErrno(answer));
    StatusCall(context, held, handle, answer.v, C.ResultErrno(answer), ordinal, next);
  }

  lemma {:isolate_assertions} StatusCall(
    context: Context, held: CwdContext, handle: int, status: FileStatus, err: int, ordinal: nat, next: nat)
    requires C.Extends(context.start.topology, held.topology)
    requires C.GetOpenDirectoryCapabilityStatusSpec(
               context.statuses, context.failures, ordinal, next, context.fs, held, handle, true, status, err)
    ensures status.hostKey in context.start.topology.objects.Keys
  {
    hide *;
    reveal C.GetOpenDirectoryCapabilityStatusSpec, C.ObservedOpenDirectoryCapabilityResultFields,
           C.GetOpenDirectoryCapabilityResultFields, C.CwdContextFields, C.LiveDirectoryTopologyFields,
           C.LiveObjectRecordsFields, C.LiveRecordStatusFields, C.DirectoryCapabilityAnchorCurrentFields,
           C.SampledStatusFields, C.Extends, FileStatusForRecord;
  }

  // ---- The sequences that the listing builds

  lemma BlocksSnoc(trees: seq<Tree>, tree: Tree)
    ensures AllBlocks(trees + [tree]) == AllBlocks(trees) + tree.blocks
    ensures AllWorst(trees + [tree]) == Larger(AllWorst(trees), tree.worst)
  {
    assert (trees + [tree])[..|trees|] == trees;
  }

  // ---- The relations of a listing from their witnesses

  lemma EnteredFrom(
    context: Context, settings: Settings, path: Path, operand: bool, ancestors: set<HostInodeKey>, handle: int,
    held: CwdContext, tree: Tree, items: seq<Item>, readError: int, closeError: int,
    entries: seq<Entry>, diags: seq<seq<Part>>, shown: seq<Entry>, lines: seq<Part>, below: seq<Entry>)
    requires Reading(context, handle, held, items, readError, closeError)
    requires |entries| == |Kept(settings.hidden, items)| && |diags| == |entries|
    requires forall i | 0 <= i < |entries| ::
               Member(context, settings, path, Kept(settings.hidden, items)[i], entries[i], diags[i])
    requires Arranged(settings, entries, shown)
    requires Lines(settings, WidthsOf(settings, Statuses(entries)), path, shown, lines)
    requires below == if settings.recursive then Subdirectories(shown) else []
    requires |tree.children| == |below|
    requires forall k | 0 <= k < |below| :: Child(context, settings, path, below[k].name, ancestors, tree.children[k])
    requires tree.blocks ==
             [Block(if settings.headers then CliTypes.Some(path) else CliTypes.None,
                    Sequences.Concat(diags) + Trouble(path, readError, closeError) +
                    TotalLine(settings, Statuses(entries)) + lines)] + AllBlocks(tree.children)
    requires tree.worst ==
             Larger(
               Larger(if AnyDiagnostic(Sequences.Concat(diags)) then 1 else 0, if AnyDiagnostic(lines) then 2 else 0),
               Larger(if readError == 0 && closeError == 0 then 0 else if operand then 2 else 1,
                      AllWorst(tree.children)))
    ensures Entered(context, settings, path, operand, ancestors, handle, held, tree)
  {
    hide Reading, Kept, Member, Arranged, Lines, Child, Subdirectories, Statuses, WidthsOf, Trouble, TotalLine,
      AllBlocks, AllWorst, AnyDiagnostic, Sequences.Concat;
  }

  lemma ListingFrom(
    context: Context, settings: Settings, directories: bool, operands: seq<string>, count: nat, report: Report,
    seen: seq<Entry>, diags: seq<seq<Part>>, shown: seq<Entry>, files: seq<Entry>, folders: seq<Entry>,
    below: Settings, lines: seq<Part>, trees: seq<Tree>)
    requires |seen| == |operands| && |diags| == |operands|
    requires forall i | 0 <= i < |operands| :: OperandTaken(context, settings, operands[i], seen[i], diags[i])
    requires Arranged(settings, Found(seen), shown)
    requires files == if directories then shown else Others(shown)
    requires folders == if directories then [] else Directories(shown)
    requires below == settings.(headers := settings.recursive || !(files == [] && count <= 1 && |folders| == 1))
    requires Lines(settings, WidthsOf(settings, Statuses(seen)), ".", files, lines)
    requires |trees| == |folders|
    requires forall k | 0 <= k < |folders| :: Listed(context, below, folders[k].name, true, {}, trees[k])
    requires report ==
             Report(Sequences.Concat(diags) + lines +
                    (if files != [] && folders != [] then [Out("\n")] else []) + Flatten(AllBlocks(trees)),
                    Larger(if AnyDiagnostic(Sequences.Concat(diags)) then 2 else 0,
                           Larger(if AnyDiagnostic(lines) then 2 else 0, AllWorst(trees))))
    ensures Listing(context, settings, directories, operands, count, report)
  {
    hide OperandTaken, Arranged, Found, Others, Directories, Lines, Statuses, WidthsOf, Listed, AllBlocks, AllWorst,
      Flatten, AnyDiagnostic, Sequences.Concat;
    assert LookedAt(context, settings, operands, seen, diags);
    assert Grouped(context, settings, directories, count, seen, diags, shown, report) by {
      assert Lines(settings, WidthsOf(settings, Statuses(seen)), ".", files, lines);
    }
  }

  twostate lemma ReportImpliesSpec(raw: LsCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
    ensures Spec(raw, io, exit)
  {
  }
}
