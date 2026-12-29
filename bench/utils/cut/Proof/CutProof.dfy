include "../Spec/CutSpec.dfy"

module CutProof {
  import BenchIO
  import opened BenchWorld
  import opened CutSchema
  import opened CutSpec
  import opened Emission
  import opened Sequences

  lemma ConcatSnoc<T>(pieces: seq<seq<T>>, piece: seq<T>)
    ensures Concat(pieces + [piece]) == Concat(pieces) + piece
  {
    assert (pieces + [piece])[..|pieces|] == pieces;
  }

  lemma NumberSnoc(text: string, ch: char)
    requires IsDigit(ch)
    ensures Number(text + [ch]) == Number(text) * 10 + (ch as int - '0' as int)
  {
    assert (text + [ch])[..|text|] == text;
  }

  // The first '-' of `text` is at `k`, or `text` has none and `k` is its length.
  lemma DashAt(text: string, k: nat)
    requires k <= |text| && '-' !in text[..k] && (k == |text| || text[k] == '-')
    ensures DashIn(text) == k
  {
    if k > 0 {
      assert text[0] == text[..k][0];
      assert text[1..][..k - 1] == text[..k][1..];
      DashAt(text[1..], k - 1);
    }
  }

  // A part of a list that the program keeps for one item.
  datatype Span = Span(first: nat, last: nat)

  ghost function SpanOf(list: string, start: nat, end: nat): Span
    requires start <= end <= |list|
  {
    Span(FirstNamed(list[start..end]), LastNamed(list[start..end]))
  }

  // `spans` are the ranges of the items that end before position `limit`.
  ghost predicate Holds(list: string, limit: nat, spans: seq<Span>)
  {
    (forall span | span in spans ::
       exists start: nat, end: nat | IsItem(list, start, end) && end < limit :: span == SpanOf(list, start, end)) &&
    (forall start: nat, end: nat | IsItem(list, start, end) && end < limit :: SpanOf(list, start, end) in spans)
  }

  // No item ends at a position that is neither a separator nor the end.
  lemma HoldsInside(list: string, p: nat, spans: seq<Span>)
    requires p < |list| && !IsSeparator(list[p]) && Holds(list, p, spans)
    ensures Holds(list, p + 1, spans)
  {
    forall start: nat, end: nat | IsItem(list, start, end) && end < p + 1
      ensures SpanOf(list, start, end) in spans
    {
      assert end != p;
    }
  }

  lemma HoldsEnd(list: string, p: nat, start: nat, spans: seq<Span>)
    requires p <= |list| && (p == |list| || IsSeparator(list[p]))
    requires start == ItemStart(list, p) && Holds(list, p, spans)
    ensures Holds(list, p + 1, spans + [SpanOf(list, start, p)])
  {
    var more := spans + [SpanOf(list, start, p)];
    assert IsItem(list, start, p);
    forall s: nat, e: nat | IsItem(list, s, e) && e < p + 1
      ensures SpanOf(list, s, e) in more
    {
      if e == p {
        assert s == start;
      }
    }
    forall span | span in more
      ensures exists s: nat, e: nat | IsItem(list, s, e) && e < p + 1 :: span == SpanOf(list, s, e)
    {
      if span in spans {
        var s: nat, e: nat :| IsItem(list, s, e) && e < p && span == SpanOf(list, s, e);
      } else {
        assert span == SpanOf(list, start, p);
      }
    }
  }

  // All ranges give the positions that the list names and those that continue a range.
  lemma SpansName(list: string, spans: seq<Span>, pos: int)
    requires Holds(list, |list| + 1, spans)
    ensures Named(list, pos) <==> exists span | span in spans :: span.first <= pos <= span.last
    ensures (exists start: nat, end: nat | IsItem(list, start, end) ::
               FirstNamed(list[start..end]) < pos <= LastNamed(list[start..end]))
       <==> exists span | span in spans :: span.first < pos <= span.last
  {
    if Named(list, pos) {
      var start: nat, end: nat :| IsItem(list, start, end) &&
                                  FirstNamed(list[start..end]) <= pos <= LastNamed(list[start..end]);
      assert SpanOf(list, start, end) in spans;
    }
    if span :| span in spans && span.first <= pos <= span.last {
      var start: nat, end: nat :| IsItem(list, start, end) && end < |list| + 1 && span == SpanOf(list, start, end);
    }
    if start: nat, end: nat :| IsItem(list, start, end) &&
                               FirstNamed(list[start..end]) < pos <= LastNamed(list[start..end]) {
      assert SpanOf(list, start, end) in spans;
    }
    if span :| span in spans && span.first < pos <= span.last {
      var start: nat, end: nat :| IsItem(list, start, end) && end < |list| + 1 && span == SpanOf(list, start, end);
    }
  }

  twostate lemma ReportImpliesSpec(raw: CutCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
    ensures Spec(raw, io, exit)
  {
  }
}
