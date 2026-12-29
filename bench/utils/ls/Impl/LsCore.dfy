include "../../../core/Emission.dfy"
include "../../../core/CliText.dfy"
include "../Spec/LsSpec.dfy"
include "../Proof/LsProof.dfy"
include "../Proof/LsCalendar.dfy"

module LsCore {
  import BenchIO
  import C = IOContract
  import Errno = Errnos
  import CliText
  import CliTypes
  import Decimal
  import Sequences
  import Utf8 = Utf8Semantics
  import Quote = StringEscaping
  import Calendar = LsCalendar
  import opened BenchWorld
  import opened Emission
  import opened LsSchema
  import opened LsTime
  import opened LsSpec
  import opened LsProof

  // ---- SIZE

  method RunEnd(text: string, from: nat, digits: string) returns (to: nat)
    requires from <= |text|
    ensures MaximalRun(text, from, to, digits)
  {
    to := from;
    while to < |text| && text[to] in digits
      invariant from <= to <= |text|
      invariant forall i | from <= i < to :: text[i] in digits
    {
      to := to + 1;
    }
  }

  // The number at the start of `text`. The value stops at the limit, which does not change the verdict.
  method ReadLead(text: string) returns (lead: Lead, ghost exact: Lead)
    ensures LeadingNumber(text, exact)
    ensures exact.NoNumber? ==> lead == NoNumber
    ensures exact.Number? ==> lead == Number(Saturated(exact.value), exact.rest)
  {
    var blank := RunEnd(text, 0, Blanks);
    var at := if blank < |text| && text[blank] == '+' then blank + 1 else blank;
    if at < |text| && text[at] in "0123456789" {
      var radix := RadixAt(text, at);
      var value: nat, end: nat := 0, radix.start;
      while end < |text| && text[end] in radix.digits
        invariant radix.start <= end <= |text|
        invariant forall i | radix.start <= i < end :: text[i] in radix.digits
        invariant value == Saturated(ValueOf(text[radix.start..end], radix.base))
      {
        ValueOfNext(text, radix.start, end, radix.base);
        SaturatedStep(ValueOf(text[radix.start..end], radix.base), radix.base, DigitValue(text[end]));
        value := Saturated(value * radix.base + DigitValue(text[end]));
        end := end + 1;
      }
      assert MaximalRun(text, radix.start, end, radix.digits);
      exact := Number(ValueOf(text[radix.start..end], radix.base), text[end..]);
      lead := Number(value, text[end..]);
      assert NumberAt(text, at, exact);
    } else if text != "" && text[0] in SuffixLetters {
      exact := Number(1, text);
      lead := Number(1, text);
    } else {
      exact := NoNumber;
      lead := NoNumber;
    }
  }

  method ReadSize(text: string) returns (reading: SizeReading)
    ensures SizeOf(text, reading)
    ensures reading.Scale? ==> 0 < reading.block
  {
    var size := if text != "" && text[0] == '\'' then text[1..] else text;
    if size != "" && (size <= "human-readable" || size <= "si") {
      return HumanReadable;
    }
    var lead;
    ghost var exact;
    lead, exact := ReadLead(size);
    match lead {
      case NoNumber => reading := Unusable(NotASize, 0);
      case Number(value, rest) =>
        VerdictSaturates(exact.value, rest, UnitText(size));
        reading := Verdict(value, rest, UnitText(size));
    }
  }

  // ---- The options

  // The first refused value, or |given| if GNU accepts every one, with its report.
  method ReadGiven(given: seq<Given>) returns (stop: nat, report: Report)
    ensures stop <= |given|
    ensures forall j | 0 <= j < stop :: !Refused(given[j])
    ensures stop < |given| ==> Refused(given[stop]) && Refusal(given[stop], report)
  {
    hide Refused, Refusal, SizeOf, CliText.MatchWord, CliText.InvalidWordText;
    report := Report([], 0);
    stop := 0;
    while stop < |given|
      invariant stop <= |given|
      invariant forall j | 0 <= j < stop :: !Refused(given[j])
    {
      match given[stop] {
        case SizeGiven(size) =>
          var reading := ReadSize(size);
          if reading.Unusable? {
            RefusedSize(size, reading);
            report := Rejected(SizeErrorText(reading.fault, size), 2);
            return;
          }
          AcceptedSize(size, reading);
        case WordGiven(word) =>
          if !CliText.MatchWord(word, TimeWords).WordMatched? {
            report := Rejected(CliText.InvalidWordText("ls", "--time", word, TimeWords), 1);
            assert Refused(given[stop]) && Refusal(given[stop], report) by {
              reveal Refused(), Refusal();
            }
            return;
          }
          assert !Refused(given[stop]) by {
            reveal Refused();
          }
        case LetterGiven(_) =>
          assert !Refused(given[stop]) by {
            reveal Refused();
          }
      }
      stop := stop + 1;
    }
  }

  // The field that the last -u, -c or --time chooses.
  method ChooseField(given: seq<Given>) returns (explicit: bool, field: TimeField)
    ensures ChosenField(given, explicit, field)
  {
    explicit, field := false, Modified;
    var k := |given|;
    while k > 0
      invariant 0 <= k <= |given|
      invariant forall i | k <= i < |given| :: given[i].SizeGiven?
    {
      if !given[k - 1].SizeGiven? {
        explicit, field := true, FieldOf(given[k - 1]);
        return;
      }
      k := k - 1;
    }
  }

  method ChooseUnits(given: seq<Given>, io: BenchIO.IO) returns (units: Units, fileUnits: Units, people: bool)
    requires forall j | 0 <= j < |given| :: !Refused(given[j])
    ensures ChosenUnits(given, io.env(), units, fileUnits, people)
  {
    hide Refused, SizeOf;
    var posixly := io.GetEnv("POSIXLY_CORRECT");
    var default: nat := if posixly.Ok? then 512 else 1024;
    var k := |given|;
    while k > 0
      invariant 0 <= k <= |given|
      invariant forall i | k <= i < |given| :: !given[i].SizeGiven?
    {
      if given[k - 1].SizeGiven? {
        var reading := ReadSize(given[k - 1].size);
        UsableSize(given[k - 1].size, reading);
        people := reading.HumanReadable?;
        units := if reading.Scale? then Units(reading.block, reading.unit) else Units(default, "");
        fileUnits := units;
        return;
      }
      k := k - 1;
    }
    assert !exists i | 0 <= i < |given| :: given[i].SizeGiven?;
    var own := io.GetEnv("LS_BLOCK_SIZE");
    var general := io.GetEnv("BLOCK_SIZE");
    var value := own;
    if value.Err? {
      value := general;
    }
    if value.Err? {
      value := io.GetEnv("BLOCKSIZE");
    }
    assert SizeVariable(io.env()) == if value.Ok? then CliTypes.Some(value.v) else CliTypes.None;
    if value.Err? {
      return Units(default, ""), Units(1, ""), false;
    }
    var reading := ReadSize(value.v);
    people := reading.HumanReadable?;
    match reading {
      case Scale(block, unit) => units := Units(block, unit);
      case HumanReadable => units := Units(default, "");
      case Unusable(_, kept) => units := Units(if kept == 0 then default else kept, "");
    }
    fileUnits := if own.Ok? || general.Ok? then units else Units(1, "");
  }

  // ---- The order

  method NameLessCore(left: string, right: string) returns (less: bool)
    ensures less == NameLess(left, right)
  {
    var k := 0;
    while k < |left| && k < |right| && left[k] == right[k]
      invariant 0 <= k <= |left| && k <= |right|
      invariant left[..k] == right[..k]
    {
      assert left[..k + 1] == left[..k] + [left[k]] && right[..k + 1] == right[..k] + [right[k]];
      k := k + 1;
    }
    less := k < |right| && (k == |left| || left[k] < right[k]);
    if !less {
      forall same: nat | same <= |left| && same < |right| && left[..same] == right[..same]
        ensures !(same < |left| ==> left[same] < right[same])
      {
        if same < k {
          assert left[..k][same] == left[same] && right[..k][same] == right[same];
        } else if same > k {
          assert left[..same][k] == left[k] && right[..same][k] == right[k];
        }
      }
    }
  }

  method PrecedesCore(settings: Settings, left: Entry, right: Entry) returns (before: bool)
    ensures before == Precedes(settings, left, right)
  {
    var first, second := left, right;
    if settings.reverse {
      first, second := right, left;
    }
    var a := Weight(settings, first);
    var b := Weight(settings, second);
    var less := NameLessCore(first.name, second.name);
    before := a.0 > b.0 || (a.0 == b.0 && (a.1 > b.1 || (a.1 == b.1 && less)));
  }

  method Merge(settings: Settings, left: seq<Entry>, right: seq<Entry>) returns (merged: seq<Entry>)
    requires Ordered(settings, left) && Ordered(settings, right)
    ensures Ordered(settings, merged)
    ensures multiset(merged) == multiset(left) + multiset(right)
  {
    merged := [];
    var i, j := 0, 0;
    while i < |left| || j < |right|
      invariant 0 <= i <= |left| && 0 <= j <= |right|
      invariant multiset(merged) == multiset(left[..i]) + multiset(right[..j])
      invariant Ordered(settings, merged)
      invariant forall m, k | 0 <= m < |merged| && i <= k < |left| :: !Precedes(settings, left[k], merged[m])
      invariant forall m, k | 0 <= m < |merged| && j <= k < |right| :: !Precedes(settings, right[k], merged[m])
      decreases |left| - i + |right| - j
    {
      var takeRight := i == |left|;
      if i < |left| && j < |right| {
        takeRight := PrecedesCore(settings, right[j], left[i]);
      }
      var next := if takeRight then right[j] else left[i];
      // Nothing that remains comes before the entry that is taken.
      forall k | i <= k < |left|
        ensures !Precedes(settings, left[k], next)
      {
        PrecedesIrreflexive(settings, left[k]);
        if takeRight {
          if i < |left| {
            PrecedesAsymmetric(settings, right[j], left[i]);
            if k > i {
              PrecedesComplement(settings, right[j], left[i], left[k]);
            }
          }
        } else if k > i {
          assert !Precedes(settings, left[k], left[i]);
        }
      }
      forall k | j <= k < |right|
        ensures !Precedes(settings, right[k], next)
      {
        PrecedesIrreflexive(settings, right[k]);
        if takeRight {
          if k > j {
            assert !Precedes(settings, right[k], right[j]);
          }
        } else if j < |right| {
          if k > j {
            PrecedesComplement(settings, left[i], right[j], right[k]);
          }
        }
      }
      if takeRight {
        assert right[..j + 1] == right[..j] + [right[j]];
        j := j + 1;
      } else {
        assert left[..i + 1] == left[..i] + [left[i]];
        i := i + 1;
      }
      merged := merged + [next];
    }
    assert left[..i] == left && right[..j] == right;
  }

  method Sort(settings: Settings, entries: seq<Entry>) returns (sorted: seq<Entry>)
    ensures Ordered(settings, sorted)
    ensures multiset(sorted) == multiset(entries)
    decreases |entries|
  {
    if |entries| <= 1 {
      return entries;
    }
    var half := |entries| / 2;
    var left := Sort(settings, entries[..half]);
    var right := Sort(settings, entries[half..]);
    sorted := Merge(settings, left, right);
    assert entries == entries[..half] + entries[half..];
  }

  // ---- One name

  ghost predicate Current(context: Context, io: BenchIO.IO)
    reads io.fsRegion, io.trustedNativeFailuresRegion, io.dirHandlesRegion
  {
    context.fs == io.fs() && context.statuses == io.statusObservations() &&
    context.failures == io.trustedNativeFailures() && context.handles == io.dirHandles()
  }

  method Status(path: Path, follow: bool, io: BenchIO.IO, ghost context: Context)
    returns (answer: IOResult<FileStatus>)
    requires Current(context, io)
    modifies io.statusObservationsRegion
    ensures Current(context, io)
    ensures StatusOf(context, path, follow, answer)
  {
    ghost var ordinal := io.statusCursor();
    answer := io.GetFileStatus(path, follow);
    assert C.GetFileStatusSpec(
        context.statuses, context.failures, ordinal, io.statusCursor(), context.fs, path, follow, answer.Ok?,
        C.ResultValue(answer, DEFAULT_FILE_STATUS), C.ResultErrno(answer));
  }

  method CannotLine(what: string, path: Path, err: int, io: BenchIO.IO) returns (line: Part)
    ensures line == Diag(CannotText(what, path, err))
  {
    var reason := io.GetCLocaleErrnoText(err);
    line := Diag(Utf8.Encode("ls: " + what + " ") + Quote.SpecQuoteAfBytes(Utf8.Encode(path)) +
                 Utf8.Encode(": " + reason + "\n"));
  }

  // Keeps what the listing needs of the answer of a status call.
  method Take(
    settings: Settings, path: Path, name: string, kind: DirectoryEntryKind, answer: IOResult<FileStatus>,
    io: BenchIO.IO, ghost context: Context)
    returns (entry: Entry, diags: seq<Part>)
    requires Current(context, io)
    ensures Current(context, io)
    ensures Taken(context, settings, path, name, kind, answer, entry, diags)
  {
    match answer
    case Err(_) =>
      var line := CannotLine("cannot access", path, C.ResultErrno(answer), io);
      entry, diags := Entry(name, kind, Unavailable(C.ResultErrno(answer))), [line];
    case Ok(status) =>
      if settings.long && status.kind == SymlinkKind {
        var link := io.ReadLink(path);
        assert C.ReadLinkSpec(context.fs, context.failures, path, link);
        if link.Ok? {
          entry, diags := Entry(name, kind, Stated(status, CliTypes.Some(link.v))), [];
        } else {
          var line := CannotLine("cannot read symbolic link", path, C.ResultErrno(link), io);
          entry, diags := Entry(name, kind, Stated(status, CliTypes.None)), [line];
        }
      } else {
        entry, diags := Entry(name, kind, Stated(status, CliTypes.None)), [];
      }
  }

  method TakeOperand(settings: Settings, operand: string, io: BenchIO.IO, ghost context: Context)
    returns (entry: Entry, diags: seq<Part>)
    requires Current(context, io)
    modifies io.statusObservationsRegion
    ensures Current(context, io)
    ensures OperandTaken(context, settings, operand, entry, diags)
    ensures entry.name == operand
  {
    var answer;
    if settings.follow == FollowDirectoryOperands {
      var followed := Status(operand, true, io, context);
      if (followed.Ok? && followed.v.kind == DirectoryKind) ||
         (followed.Err? && C.ResultErrno(followed) !in {Errno.ENOENT, Errno.ELOOP}) {
        answer := followed;
      } else {
        answer := Status(operand, false, io, context);
      }
    } else {
      answer := Status(operand, settings.follow != FollowNone, io, context);
    }
    assert OperandStatus(context, settings, operand, answer);
    entry, diags := Take(settings, operand, operand, UnknownDirentKind, answer, io, context);
  }

  method TakeMember(settings: Settings, dir: Path, item: Item, io: BenchIO.IO, ghost context: Context)
    returns (entry: Entry, diags: seq<Part>)
    requires Current(context, io)
    modifies io.statusObservationsRegion
    ensures Current(context, io)
    ensures Member(context, settings, dir, item, entry, diags)
    ensures entry.name == item.name
  {
    if NeedsStatus(settings, item.kind) {
      var path := Attach(dir, item.name);
      var answer := Status(path, settings.follow == FollowEvery, io, context);
      entry, diags := Take(settings, path, item.name, item.kind, answer, io, context);
    } else {
      entry, diags := Entry(item.name, item.kind, Unasked), [];
    }
  }

  // ---- The lines

  method StatusesCore(entries: seq<Entry>) returns (statuses: seq<FileStatus>)
    ensures statuses == Statuses(entries)
  {
    statuses := [];
    for i := 0 to |entries|
      invariant statuses == Statuses(entries[..i])
    {
      assert entries[..i + 1][..i] == entries[..i];
      if entries[i].look.Stated? {
        statuses := statuses + [entries[i].look.status];
      }
    }
    assert entries[..|entries|] == entries;
  }

  method Measure(settings: Settings, statuses: seq<FileStatus>) returns (widths: Widths, blocks: nat)
    ensures widths == WidthsOf(settings, statuses)
    ensures blocks == BlockSum(statuses)
  {
    widths, blocks := Widths(0, 0, 0, 0, 0), 0;
    for i := 0 to |statuses|
      invariant widths == WidthsOf(settings, statuses[..i])
      invariant blocks == BlockSum(statuses[..i])
    {
      assert statuses[..i + 1][..i] == statuses[..i];
      var status := statuses[i];
      widths := Widths(
        Larger(widths.blocks, |SizeText(settings.units, status.storage.allocatedBlocks * 512)|),
        Larger(widths.links, |Decimal.NatText(status.linkCount)|),
        Larger(widths.owner, |Decimal.NatText(status.ownership.uid)|),
        Larger(widths.group, |Decimal.NatText(status.ownership.gid)|),
        Larger(widths.size, |SizeText(settings.fileUnits, status.storage.size)|));
      blocks := blocks + status.storage.allocatedBlocks;
    }
    assert statuses[..|statuses|] == statuses;
  }

  method Render(settings: Settings, widths: Widths, path: Path, entry: Entry) returns (part: Part)
    ensures Line(settings, widths, path, entry, part)
  {
    match entry.look
    case Unasked => part := Out(Utf8.Encode(BlocksColumn(settings, widths, "?") + entry.name + "\n"));
    case Unavailable(_) =>
      part := Out(Utf8.Encode(
                    BlocksColumn(settings, widths, "?") +
                    (if settings.long then UnknownColumns(settings, widths, entry.kind) else "") + entry.name + "\n"));
    case Stated(status, target) =>
      var blocks := BlocksColumn(settings, widths, SizeText(settings.units, status.storage.allocatedBlocks * 512));
      if !settings.long {
        part := Out(Utf8.Encode(blocks + entry.name + "\n"));
      } else if status.kind in {CharacterDeviceKind, BlockDeviceKind} {
        part := Diag(CliText.NotSupportedText(
                       "ls", "device numbers of " + Quote.SpecQuoteAfBytes(Utf8.Encode(path))));
      } else {
        var time := Calendar.TimeText(
          settings.time, Seconds(settings.field, status.times), Nanoseconds(settings.field, status.times),
          settings.now);
        part := Out(Utf8.Encode(
                      blocks + StatusColumns(settings, widths, status, time) + entry.name +
                      (if target.Some? then " -> " + target.value else "") + "\n"));
      }
  }

  method RenderLines(settings: Settings, widths: Widths, dir: Path, entries: seq<Entry>)
    returns (lines: seq<Part>)
    ensures Lines(settings, widths, dir, entries, lines)
  {
    lines := [];
    for i := 0 to |entries|
      invariant |lines| == i
      invariant forall k | 0 <= k < i :: Line(settings, widths, Attach(dir, entries[k].name), entries[k], lines[k])
    {
      var line := Render(settings, widths, Attach(dir, entries[i].name), entries[i]);
      lines := lines + [line];
    }
  }

  // ---- Directories

  // Reads an open directory to its end and closes it.
  method ReadNames(handle: int, io: BenchIO.IO, ghost context: Context, ghost first: map<int, DirHandleState>)
    returns (items: seq<Item>, readError: int, closeError: int)
    requires context.fs == io.fs() && context.failures == io.trustedNativeFailures()
    requires handle !in context.handles && handle in first && first == context.handles[handle := first[handle]]
    requires io.dirHandles() == first
    requires C.OpenDirectoryUnchangedFields(io.fs(), io.dirHandles(), io.directoryOrigins(), handle)
    modifies io.dirHandlesRegion
    ensures io.dirHandles() == context.handles
    ensures Reading(context, handle, first, items, readError, closeError)
  {
    hide C.ValidFilesystemObservation, BenchWorld.ValidInodeFileSystemData;
    items, readError := [], 0;
    ghost var states: seq<map<int, DirHandleState>> := [first];
    ghost var last := first;
    while true
      invariant handle in io.dirHandles() && io.dirHandles() == context.handles[handle := io.dirHandles()[handle]]
      invariant C.OpenDirectoryUnchangedFields(io.fs(), io.dirHandles(), io.directoryOrigins(), handle)
      invariant |states| == |items| + 1 && states[0] == first && states[|items|] == io.dirHandles()
      invariant forall k | 0 <= k < |items| :: Gave(context, handle, states[k], items[k], states[k + 1])
      invariant readError == 0
      decreases io.dirHandles()[handle].remaining
    {
      ghost var before := io.dirHandles();
      var entry := io.ReadDir(handle);
      if entry.Err? || entry.v.DirectoryEnd? {
        readError := C.ResultErrno(entry);
        last := io.dirHandles();
        assert C.ReadDirSpec(context.fs, before, context.failures, last, handle, false, "", UnknownDirentKind,
                             readError);
        assert last == before by {
          reveal C.ReadDirSpec, C.ReadDirContractFields;
        }
        break;
      }
      assert C.ReadDirSpec(context.fs, before, context.failures, io.dirHandles(), handle, true, entry.v.name,
                           entry.v.kind, 0);
      assert handle in io.dirHandles() && io.dirHandles()[handle].remaining < before[handle].remaining &&
             io.dirHandles() == context.handles[handle := io.dirHandles()[handle]] by {
        reveal C.ReadDirSpec, C.ReadDirContractFields;
      }
      assert Gave(context, handle, before, Item(entry.v.name, entry.v.kind), io.dirHandles());
      items := items + [Item(entry.v.name, entry.v.kind)];
      states := states + [io.dirHandles()];
    }
    ghost var end := states[|items|];
    var closed := io.CloseDir(handle);
    closeError := C.ResultErrno(closed);
    assert C.CloseDirSpec(last, context.failures, context.handles, handle, closed.Ok?, closeError) &&
           io.dirHandles() == context.handles by {
      reveal C.CloseDirSpec, C.CloseDirContractFields;
    }
    assert C.ReadDirSpec(context.fs, end, context.failures, last, handle, false, "", UnknownDirentKind, readError);
  }

  method KeptCore(hidden: Hidden, items: seq<Item>) returns (kept: seq<Item>)
    ensures kept == Kept(hidden, items)
  {
    kept := [];
    for i := 0 to |items|
      invariant kept == Kept(hidden, items[..i])
    {
      assert items[..i + 1][..i] == items[..i];
      if Visible(hidden, items[i].name) {
        kept := kept + [items[i]];
      }
    }
    assert items[..|items|] == items;
  }

  method SubdirectoriesCore(entries: seq<Entry>) returns (below: seq<Entry>)
    ensures below == Subdirectories(entries)
  {
    below := [];
    for i := 0 to |entries|
      invariant below == Subdirectories(entries[..i])
    {
      assert entries[..i + 1][..i] == entries[..i];
      var entry := entries[i];
      if NamesDirectory(entry) && entry.name != "." && entry.name != ".." {
        below := below + [entry];
      }
    }
    assert entries[..|entries|] == entries;
  }

  method JoinCore(dir: Path, name: string) returns (path: Path)
    ensures Joined(dir, name, path)
  {
    var cut := |dir|;
    while cut > 0 && dir[cut - 1] == '/'
      invariant 0 <= cut <= |dir|
      invariant forall i | cut <= i < |dir| :: dir[i] == '/'
    {
      cut := cut - 1;
    }
    path := if cut == 0 then dir + name else dir[..cut] + "/" + name;
    assert EndsAt(dir, cut);
  }

  method ListDirectory(
    settings: Settings, path: Path, operand: bool, io: BenchIO.IO, ghost context: Context,
    ancestors: set<HostInodeKey>, ghost universe: set<HostInodeKey>)
    returns (tree: Tree)
    requires Current(context, io)
    requires universe == HostKeys(context.fs) && ancestors <= universe
    modifies io.dirHandlesRegion, io.statusObservationsRegion
    ensures Current(context, io)
    ensures Listed(context, settings, path, operand, ancestors, tree)
    decreases universe - ancestors, 1
  {
    var serious := if operand then 2 else 1;
    var dots := settings.hidden == ShowAll;
    var result := io.OpenDir(path, dots);
    if result.Err? {
      var err := C.ResultErrno(result);
      var line := CannotLine("cannot open directory", path, err, io);
      tree := Stopped(line.text, serious);
      assert io.dirHandles() == context.handles by {
        reveal C.OpenDirSpec, C.OpenDirContractFields;
      }
      assert C.OpenDirSpec(context.fs, context.handles, context.failures, io.dirHandles(), path, dots, false, 0, err);
      return;
    }
    var handle := result.v;
    ghost var first := io.dirHandles();
    assert C.OpenDirSpec(context.fs, context.handles, context.failures, first, path, dots, true, handle, 0);
    assert handle !in context.handles && handle in first && first == context.handles[handle := first[handle]] by {
      reveal C.OpenDirSpec, C.OpenDirContractFields;
    }
    var inside := ancestors;
    if settings.recursive {
      ghost var ordinal := io.statusCursor();
      var answer := io.GetOpenDirectoryStatus(handle);
      assert HandleStatus(context, first, handle, answer) by {
        assert C.GetOpenDirectoryStatusSpec(
            context.statuses, context.failures, ordinal, io.statusCursor(), context.fs, first, handle, answer.Ok?,
            C.ResultValue(answer, DEFAULT_FILE_STATUS), C.ResultErrno(answer));
      }
      if answer.Err? {
        var line := CannotLine("cannot determine device and inode of", path, C.ResultErrno(answer), io);
        tree := Stopped(line.text, serious);
      } else if answer.v.hostKey in ancestors {
        tree := Stopped(Utf8.Encode("ls: ") + Quote.SpecQuoteFBytes(Utf8.Encode(path)) +
                        Utf8.Encode(": not listing already-listed directory\n"), 2);
      }
      if answer.Err? || answer.v.hostKey in ancestors {
        var closed := io.CloseDir(handle);
        assert io.dirHandles() == context.handles by {
          reveal C.CloseDirSpec, C.CloseDirContractFields;
        }
        return;
      }
      HandleKey(context, first, handle, answer);
      inside := ancestors + {answer.v.hostKey};
    }
    tree := ListOpened(settings, path, operand, io, context, ancestors, inside, universe, handle, first);
  }

  // The subdirectories of one directory, in order.
  method ListChildren(
    settings: Settings, path: Path, below: seq<Entry>, io: BenchIO.IO, ghost context: Context,
    inside: set<HostInodeKey>, ghost universe: set<HostInodeKey>)
    returns (children: seq<Tree>, blocks: seq<Block>, worst: nat)
    requires Current(context, io)
    requires universe == HostKeys(context.fs) && inside <= universe
    modifies io.dirHandlesRegion, io.statusObservationsRegion
    ensures Current(context, io)
    ensures |children| == |below|
    ensures forall m | 0 <= m < |below| :: Child(context, settings, path, below[m].name, inside, children[m])
    ensures blocks == AllBlocks(children) && worst == AllWorst(children)
    decreases universe - inside, 2
  {
    hide Child, Listed;
    children, blocks, worst := [], [], 0;
    for k := 0 to |below|
      invariant Current(context, io)
      invariant |children| == k
      invariant forall m | 0 <= m < k :: Child(context, settings, path, below[m].name, inside, children[m])
      invariant blocks == AllBlocks(children) && worst == AllWorst(children)
    {
      var child := JoinCore(path, below[k].name);
      var subtree := ListDirectory(settings, child, false, io, context, inside, universe);
      assert Child(context, settings, path, below[k].name, inside, subtree) by {
        reveal Child();
      }
      BlocksSnoc(children, subtree);
      children := children + [subtree];
      blocks := blocks + subtree.blocks;
      worst := Larger(worst, subtree.worst);
    }
  }

  method ListOpened(
    settings: Settings, path: Path, operand: bool, io: BenchIO.IO, ghost context: Context,
    ghost ancestors: set<HostInodeKey>, inside: set<HostInodeKey>, ghost universe: set<HostInodeKey>,
    handle: int, ghost first: map<int, DirHandleState>)
    returns (tree: Tree)
    requires context.fs == io.fs() && context.statuses == io.statusObservations()
    requires context.failures == io.trustedNativeFailures()
    requires handle !in context.handles && handle in first && first == context.handles[handle := first[handle]]
    requires io.dirHandles() == first
    requires C.OpenDirectoryUnchangedFields(io.fs(), io.dirHandles(), io.directoryOrigins(), handle)
    requires universe == HostKeys(context.fs)
    requires settings.recursive ==> inside - ancestors != {} && ancestors <= inside && inside <= universe
    modifies io.dirHandlesRegion, io.statusObservationsRegion
    ensures Current(context, io)
    ensures Entered(context, settings, path, operand, inside, handle, first, tree)
    decreases universe - ancestors, 0
  {
    hide Member, Arranged, Line, Reading, Listed, CannotText, Entered, Child;
    var items, readError, closeError := ReadNames(handle, io, context, first);
    var kept := KeptCore(settings.hidden, items);
    var entries: seq<Entry>, diags: seq<seq<Part>> := [], [];
    for i := 0 to |kept|
      invariant Current(context, io)
      invariant |entries| == i && |diags| == i
      invariant forall k | 0 <= k < i :: Member(context, settings, path, kept[k], entries[k], diags[k])
    {
      var entry, reported := TakeMember(settings, path, kept[i], io, context);
      entries, diags := entries + [entry], diags + [reported];
    }
    var shown := Sort(settings, entries);
    assert Arranged(settings, entries, shown) by {
      reveal Arranged();
    }
    var statuses := StatusesCore(entries);
    var widths, blocks := Measure(settings, statuses);
    var lines := RenderLines(settings, widths, path, shown);
    var below: seq<Entry> := [];
    if settings.recursive {
      below := SubdirectoriesCore(shown);
    }
    var children: seq<Tree> := [];
    var blocksBelow: seq<Block>, worstBelow := [], 0;
    if settings.recursive {
      children, blocksBelow, worstBelow := ListChildren(settings, path, below, io, context, inside, universe);
    }
    var reported := Sequences.Concat(diags);
    var trouble: seq<Part> := [];
    if readError != 0 {
      var line := CannotLine("reading directory", path, readError, io);
      trouble := [line];
    }
    if closeError != 0 {
      var line := CannotLine("closing directory", path, closeError, io);
      trouble := trouble + [line];
    }
    assert trouble == Trouble(path, readError, closeError);
    var total: seq<Part> := [];
    if settings.long || settings.blocks {
      total := [Out(Utf8.Encode("total " + SizeText(settings.units, blocks * 512) + "\n"))];
    }
    assert total == TotalLine(settings, statuses);
    var worst := Larger(
      Larger(if AnyDiagnostic(reported) then 1 else 0, if AnyDiagnostic(lines) then 2 else 0),
      Larger(if readError == 0 && closeError == 0 then 0 else if operand then 2 else 1, worstBelow));
    var block := Block(if settings.headers then CliTypes.Some(path) else CliTypes.None,
                       reported + trouble + total + lines);
    tree := Tree([block] + blocksBelow, worst, children);
    EnteredFrom(context, settings, path, operand, inside, handle, first, tree, items, readError, closeError,
                entries, diags, shown, lines, below);
  }

  // ---- The operands and the run

  method FoundCore(entries: seq<Entry>) returns (found: seq<Entry>)
    ensures found == Found(entries)
  {
    found := [];
    for i := 0 to |entries|
      invariant found == Found(entries[..i])
    {
      assert entries[..i + 1][..i] == entries[..i];
      if !entries[i].look.Unavailable? {
        found := found + [entries[i]];
      }
    }
    assert entries[..|entries|] == entries;
  }

  method Split(entries: seq<Entry>) returns (others: seq<Entry>, folders: seq<Entry>)
    ensures others == Others(entries) && folders == Directories(entries)
  {
    others, folders := [], [];
    for i := 0 to |entries|
      invariant others == Others(entries[..i]) && folders == Directories(entries[..i])
    {
      assert entries[..i + 1][..i] == entries[..i];
      if NamesDirectory(entries[i]) {
        folders := folders + [entries[i]];
      } else {
        others := others + [entries[i]];
      }
    }
    assert entries[..|entries|] == entries;
  }

  method FlattenCore(blocks: seq<Block>) returns (parts: seq<Part>)
    ensures parts == Flatten(blocks)
  {
    parts := [];
    var headed := false;
    for i := 0 to |blocks|
      invariant parts == Flatten(blocks[..i])
      invariant headed == Headed(blocks[..i])
    {
      assert blocks[..i + 1][..i] == blocks[..i];
      parts := parts + BlockParts(blocks[i], headed);
      assert Headed(blocks[..i + 1]) == (Headed(blocks[..i]) || blocks[i].header.Some?) by {
        assert blocks[..i + 1][i] == blocks[i];
        assert forall k | 0 <= k < i :: blocks[..i + 1][k] == blocks[..i][k];
      }
      headed := headed || blocks[i].header.Some?;
    }
    assert blocks[..|blocks|] == blocks;
  }

  method ListOperands(
    settings: Settings, directories: bool, operands: seq<string>, count: nat, io: BenchIO.IO, ghost context: Context,
    ghost universe: set<HostInodeKey>)
    returns (report: Report)
    requires Current(context, io)
    requires universe == HostKeys(context.fs)
    modifies io.dirHandlesRegion, io.statusObservationsRegion
    ensures Listing(context, settings, directories, operands, count, report)
  {
    hide OperandTaken, Arranged, Line, Listed, CannotText, Listing;
    var seen: seq<Entry>, diags: seq<seq<Part>> := [], [];
    for i := 0 to |operands|
      invariant Current(context, io)
      invariant |seen| == i && |diags| == i
      invariant forall k | 0 <= k < i :: OperandTaken(context, settings, operands[k], seen[k], diags[k])
    {
      var entry, reported := TakeOperand(settings, operands[i], io, context);
      seen, diags := seen + [entry], diags + [reported];
    }
    var found := FoundCore(seen);
    var shown := Sort(settings, found);
    assert Arranged(settings, found, shown) by {
      reveal Arranged();
    }
    var others, folders := Split(shown);
    var files := others;
    if directories {
      files, folders := shown, [];
    }
    var below := settings.(headers := settings.recursive || !(files == [] && count <= 1 && |folders| == 1));
    var statuses := StatusesCore(seen);
    var widths, _ := Measure(settings, statuses);
    var lines := RenderLines(settings, widths, ".", files);
    var trees: seq<Tree> := [];
    var blocks: seq<Block>, worst := [], 0;
    for k := 0 to |folders|
      invariant Current(context, io)
      invariant |trees| == k
      invariant forall m | 0 <= m < k :: Listed(context, below, folders[m].name, true, {}, trees[m])
      invariant blocks == AllBlocks(trees) && worst == AllWorst(trees)
    {
      var tree := ListDirectory(below, folders[k].name, true, io, context, {}, universe);
      BlocksSnoc(trees, tree);
      trees := trees + [tree];
      blocks := blocks + tree.blocks;
      worst := Larger(worst, tree.worst);
    }
    var reported := Sequences.Concat(diags);
    var flat := FlattenCore(blocks);
    report := Report(
      reported + lines + (if files != [] && folders != [] then [Out("\n")] else []) + flat,
      Larger(if AnyDiagnostic(reported) then 2 else 0, Larger(if AnyDiagnostic(lines) then 2 else 0, worst)));
    ListingFrom(context, settings, directories, operands, count, report, seen, diags, shown, files, folders, below,
                lines, trees);
  }

  method ListRun(raw: LsCmdRaw, now: int, io: BenchIO.IO) returns (report: Report)
    requires forall j | 0 <= j < |raw.given| :: !Refused(raw.given[j])
    modifies io.dirHandlesRegion, io.statusObservationsRegion
    ensures Run(Context(io.fs(), io.statusObservations(), io.trustedNativeFailures(), old(io.dirHandles())),
                raw, io.env(), now, report)
  {
    hide Refused, ChosenField, ChosenUnits, Listed, Listing, StyleReport, CliText.NotSupportedText;
    var variable := io.GetEnv("TIME_STYLE");
    var text := if raw.style.Some? then raw.style.value else if variable.Ok? then variable.v else "locale";
    assert text == StyleText(raw, io.env());
    var style := ReadStyle(text);
    if raw.long && !style.Form? {
      return StyleReport(text);
    }
    var explicit, field := ChooseField(raw.given);
    var key := KeyFor(raw, explicit);
    if field == Born && (raw.long || key == TimeKey) {
      return Rejected(CliText.NotSupportedText("ls", "birth time"), 2);
    }
    var units, fileUnits, people := ChooseUnits(raw.given, io);
    if people && (raw.long || raw.blocks) {
      return Rejected(CliText.NotSupportedText("ls", "human-readable sizes"), 2);
    }
    var settings := Settings(
      raw.hidden, raw.long, raw.blocks, key, raw.reverse, field, FollowFor(raw), raw.recursive,
      raw.recursive, units, fileUnits, if style.Form? then style.form else LocaleForm, now);
    ghost var context := Context(io.fs(), io.statusObservations(), io.trustedNativeFailures(), io.dirHandles());
    if raw.operands == [] && !raw.directories {
      var tree := ListDirectory(settings, ".", true, io, context, {}, HostKeys(context.fs));
      var parts := FlattenCore(tree.blocks);
      report := Report(parts, tree.worst);
    } else {
      report := ListOperands(
        settings, raw.directories, if raw.operands == [] then ["."] else raw.operands, |raw.operands|, io, context,
        HostKeys(context.fs));
    }
  }

  method Prepare(raw: LsCmdRaw, io: BenchIO.IO) returns (report: Report)
    modifies io.dirHandlesRegion, io.statusObservationsRegion, io.nowRegion
    ensures PreparedSpec(raw, io, report)
  {
    hide Refused, Refusal, Run;
    var stop, refused := ReadGiven(raw.given);
    if stop < |raw.given| {
      return refused;
    }
    match raw.mode
    case ModeHelp => return Printed(Utf8.Encode(HelpText), 0);
    case ModeVersion => return Printed(Utf8.Encode(VersionText), 0);
    case ModeUsageError(error) =>
      return Rejected(CliText.OptionErrorText("ls", error) + CliText.TryHelpText("ls"), 2);
    case ModeRun =>
      var now := io.Now();
      report := ListRun(raw, now, io);
  }

  method Print(report: Report, io: BenchIO.IO) returns (exit: int)
    modifies io.stdoutRegion, io.stderrRegion
    ensures Emitted(io, report, OnWriteError, exit)
  {
    var output := Output(report.parts);
    var committed: nat, outErr, reason := 0, 0, "";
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
                         ErrorOutput(report.parts, OnWriteError, committed, outErr,
                                     C.CLocaleErrnoTextResult(outErr)), errCommitted, errErr);
  }

  method RunCore(raw: LsCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.dirHandlesRegion, io.statusObservationsRegion, io.nowRegion, io.stdoutRegion, io.stderrRegion
    ensures PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  {
    hide PreparedSpec;
    var prepared := Prepare(raw, io);
    exit := Print(prepared, io);
    report := prepared;
  }
}
