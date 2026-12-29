include "../Spec/ExpandSpec.dfy"

module ExpandProof {
  import BenchIO
  import opened BenchWorld
  import opened Emission
  import opened Sequences
  import opened ExpandSchema
  import opened ExpandSpec

  // What one more character of a tab list does.
  lemma Scanned(text: string, p: nat)
    requires p < |text|
    ensures WordStart(text, p + 1) == if IsSeparator(text[p]) then p + 1 else WordStart(text, p)
    ensures MarkerAt(text, p + 1) ==
            if text[p] == '/' then Extend else if text[p] == '+' then Increment else MarkerAt(text, p)
    ensures !HasDigit(text[p + 1..p + 1]) && Value(text[p + 1..p + 1]) == 0
    ensures var word := text[WordStart(text, p)..p];
            var longer := text[WordStart(text, p)..p + 1];
            longer == word + [text[p]] &&
            (HasDigit(longer) <==> HasDigit(word) || IsDigit(text[p])) &&
            Value(longer) ==
            (if IsDigit(text[p]) then Value(word) * 10 + (text[p] as int - '0' as int) else Value(word))
  {
    var word := text[WordStart(text, p)..p];
    var longer := text[WordStart(text, p)..p + 1];
    assert longer == word + [text[p]];
    assert longer[..|longer| - 1] == word && longer[|longer| - 1] == text[p];
    assert forall i | 0 <= i < |word| :: longer[i] == word[i];
  }

  lemma FromFirstDigitSkips(text: string, start: nat, from: nat)
    requires start <= from <= |text|
    requires forall i | start <= i < from :: !IsDigit(text[i])
    ensures FromFirstDigit(text[start..]) == FromFirstDigit(text[from..])
    decreases from - start
  {
    if start < from {
      assert text[start..][1..] == text[start + 1..];
      FromFirstDigitSkips(text, start + 1, from);
    }
  }

  lemma LeadingDigitsRun(text: string, first: nat, past: nat)
    requires first <= past <= |text|
    requires forall i | first <= i < past :: IsDigit(text[i])
    requires past == |text| || !IsDigit(text[past])
    ensures LeadingDigits(text[first..]) == text[first..past]
    decreases past - first
  {
    if first < past {
      assert text[first..][1..] == text[first + 1..];
      LeadingDigitsRun(text, first + 1, past);
      assert text[first..past] == [text[first]] + text[first + 1..past];
    }
  }

  // The tab stops that a run holds after the entries that GNU accepted.
  ghost predicate Holds(tabs: TabSpec, entries: seq<Entry>)
  {
    tabs == StopsOf(entries) &&
    (tabs.extend != 0 <==> Gave(entries, Extend)) &&
    (tabs.increment != 0 <==> Gave(entries, Increment))
  }

  function Added(tabs: TabSpec, entry: Entry): TabSpec
  {
    match entry.marker
    case Listed => tabs.(stops := tabs.stops + [entry.value])
    case Extend => tabs.(extend := entry.value)
    case Increment => tabs.(increment := entry.value)
  }

  lemma AddedHolds(tabs: TabSpec, entries: seq<Entry>, entry: Entry)
    requires Holds(tabs, entries)
    requires !entry.marker.Listed? ==> !Gave(entries, entry.marker)
    ensures Holds(Added(tabs, entry), entries + [entry])
  {
    var next := entries + [entry];
    assert next[..|next| - 1] == entries;
    forall marker: Marker
      ensures Gave(next, marker) <==> Gave(entries, marker) || (entry.marker == marker && entry.value != 0)
    {
      assert entry in next;
      assert forall other | other in next :: other in entries || other == entry;
      assert forall other | other in entries :: other in next;
    }
  }

  lemma ListEntriesNext(lists: seq<string>, i: nat)
    requires i < |lists|
    ensures ListEntries(lists[..i + 1]) == ListEntries(lists[..i]) + EntriesBefore(lists[i], |lists[i]| + 1)
  {
    var longer := lists[..i + 1];
    var all: seq<seq<Entry>> :=
      seq(|longer|, j requires 0 <= j < |longer| => EntriesBefore(longer[j], |longer[j]| + 1));
    var shorter := lists[..i];
    var earlier: seq<seq<Entry>> :=
      seq(|shorter|, j requires 0 <= j < |shorter| => EntriesBefore(shorter[j], |shorter[j]| + 1));
    assert all[..i] == earlier;
  }

  // What one more byte of input does.
  lemma ExpandedNext(conversion: Conversion, data: Bytes, before: Bytes, i: nat)
    requires i < |data|
    ensures Expanded(conversion, data[..i + 1], before) ==
            Expanded(conversion, data[..i], before) + Written(conversion, data[i], before + data[..i])
    ensures var line := OpenLine(before + data[..i]);
            var next := OpenLine(before + data[..i + 1]);
            if data[i] == '\n' then
              next == [] && Column(conversion.tabs, next) == 0 && Converts(conversion.initialOnly, next)
            else
              Column(conversion.tabs, next) == NextColumn(conversion.tabs, Column(conversion.tabs, line), data[i]) &&
              (Converts(conversion.initialOnly, next) <==>
               Converts(conversion.initialOnly, line) && (!conversion.initialOnly || IsBlank(data[i])))
  {
    assert data[..i + 1][..i] == data[..i];
    var text := before + data[..i + 1];
    assert text[..|text| - 1] == before + data[..i];
    if data[i] != '\n' {
      var line := OpenLine(before + data[..i]);
      var next := OpenLine(text);
      assert next == line + [data[i]];
      assert next[..|next| - 1] == line;
      if conversion.initialOnly {
        assert next[|line|] == data[i];
        assert forall k | 0 <= k < |line| :: next[k] == line[k];
      }
    }
  }

  twostate lemma ReportImpliesSpec(raw: ExpandCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
    ensures Spec(raw, io, exit)
  {
  }
}
