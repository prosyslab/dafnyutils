include "../Spec/JoinSpec.dfy"

// Facts about the arguments read so far.
module JoinArgsProof {
  import opened BenchWorld
  import opened JoinSchema
  import opened JoinArgsSpec
  import opened Sequences

  lemma FirstMessageSnoc(messages: seq<Bytes>, message: Bytes)
    ensures FirstMessage(messages + [message]) ==
            if FirstMessage(messages) != [] then FirstMessage(messages) else message
  {
    if messages != [] {
      assert (messages + [message])[1..] == messages[1..] + [message];
      FirstMessageSnoc(messages[1..], message);
    }
  }

  lemma FirstMessageAt(messages: seq<Bytes>, i: nat)
    requires i < |messages| && messages[i] != []
    requires forall j | 0 <= j < i :: messages[j] == []
    ensures FirstMessage(messages) == messages[i]
  {
    if i > 0 {
      assert messages[0] == [];
      FirstMessageAt(messages[1..], i - 1);
    }
  }

  lemma NoMessage(messages: seq<Bytes>)
    requires forall j | 0 <= j < |messages| :: messages[j] == []
    ensures FirstMessage(messages) == []
  {
    if messages != [] {
      assert messages[0] == [];
      NoMessage(messages[1..]);
    }
  }

  lemma ConcatEmpty<T>(pieces: seq<seq<T>>)
    requires forall j | 0 <= j < |pieces| :: pieces[j] == []
    ensures Concat(pieces) == []
  {
    if pieces != [] {
      ConcatEmpty(pieces[..|pieces| - 1]);
    }
  }

  lemma ConcatOne<T>(pieces: seq<seq<T>>, k: nat)
    requires k < |pieces|
    requires forall j | 0 <= j < |pieces| && j != k :: pieces[j] == []
    ensures Concat(pieces) == pieces[k]
  {
    var earlier := pieces[..|pieces| - 1];
    if k == |pieces| - 1 {
      ConcatEmpty(earlier);
    } else {
      ConcatOne(earlier, k);
    }
  }

  lemma ArgumentFaultAt(args: seq<Arg>, p: nat)
    requires p < |args| && Fault(args, p) != []
    requires forall q | 0 <= q < p :: Fault(args, q) == []
    ensures ArgumentFault(args) == Fault(args, p)
  {
    var faults := seq(|args|, i requires 0 <= i < |args| => Fault(args, i));
    FirstMessageAt(faults, p);
  }

  lemma NoArgumentFault(args: seq<Arg>)
    requires forall q | 0 <= q < |args| :: Fault(args, q) == []
    ensures ArgumentFault(args) == []
  {
    var faults := seq(|args|, i requires 0 <= i < |args| => Fault(args, i));
    NoMessage(faults);
  }

  // ---- Counting operands ----

  lemma CountOne(below: set<nat>, above: set<nat>, p: nat, counted: bool)
    requires p !in below
    requires above == if counted then below + {p} else below
    ensures |above| == |below| + if counted then 1 else 0
  {
  }

  lemma CountStep(args: seq<Arg>, p: nat)
    requires p < |args|
    ensures Operands(args, p + 1) == Operands(args, p) + if args[p].Operand? then 1 else 0
    ensures Values(args, p + 1) == Values(args, p) + if args[p].Operand? && MayBeValue(args, p) then 1 else 0
    ensures FilesOnly(args, p + 1) == FilesOnly(args, p) + if args[p].Operand? && !MayBeValue(args, p) then 1 else 0
  {
    CountOne((set q: nat | q < p && q < |args| && args[q].Operand?),
             (set q: nat | q < p + 1 && q < |args| && args[q].Operand?), p, args[p].Operand?);
    CountOne((set q: nat | q < p && q < |args| && args[q].Operand? && MayBeValue(args, q)),
             (set q: nat | q < p + 1 && q < |args| && args[q].Operand? && MayBeValue(args, q)),
             p, args[p].Operand? && MayBeValue(args, p));
    CountOne((set q: nat | q < p && q < |args| && args[q].Operand? && !MayBeValue(args, q)),
             (set q: nat | q < p + 1 && q < |args| && args[q].Operand? && !MayBeValue(args, q)),
             p, args[p].Operand? && !MayBeValue(args, p));
  }

  lemma CountBounds(args: seq<Arg>, p: nat)
    requires p <= |args|
    ensures Operands(args, p) == Values(args, p) + FilesOnly(args, p)
  {
    if p == 0 {
      assert (set q: nat | q < 0 && q < |args| && args[q].Operand?) == {};
      assert (set q: nat | q < 0 && q < |args| && args[q].Operand? && MayBeValue(args, q)) == {};
      assert (set q: nat | q < 0 && q < |args| && args[q].Operand? && !MayBeValue(args, q)) == {};
    } else {
      CountBounds(args, p - 1);
      CountStep(args, p - 1);
    }
  }

  // ---- The operands that may be values ----

  // A -o list is open for the operand at position p.
  predicate OpenList(args: seq<Arg>, p: nat)
    requires p <= |args|
  {
    exists q | 0 <= q < p :: args[q].Format? && args[q].text != "auto" && forall r | q < r < p :: args[r].Operand?
  }

  // `values` are the positions of the operands before p that may be values, in order.
  ghost predicate ValuesListed(args: seq<Arg>, p: nat, values: seq<nat>)
    requires p <= |args|
  {
    |values| == Values(args, p) &&
    (forall k | 0 <= k < |values| ::
       values[k] < p && args[values[k]].Operand? && MayBeValue(args, values[k]) && Values(args, values[k]) == k) &&
    forall q | 0 <= q < p && args[q].Operand? && MayBeValue(args, q) ::
      Values(args, q) < |values| && values[Values(args, q)] == q
  }

  lemma AddOperandStep(args: seq<Arg>, p: nat, values: seq<nat>)
    requires p < |args| && args[p].Operand? && ValuesListed(args, p, values)
    ensures Operands(args, p + 1) == Operands(args, p) + 1
    ensures FilesOnly(args, p + 1) == FilesOnly(args, p) + if MayBeValue(args, p) then 0 else 1
    ensures ValuesListed(args, p + 1, if MayBeValue(args, p) then values + [p] else values)
    ensures OpenList(args, p + 1) == OpenList(args, p)
  {
    CountStep(args, p);
    OpenStep(args, p);
  }

  lemma AddOptionStep(args: seq<Arg>, p: nat, values: seq<nat>)
    requires p < |args| && !args[p].Operand? && ValuesListed(args, p, values)
    ensures Operands(args, p + 1) == Operands(args, p)
    ensures FilesOnly(args, p + 1) == FilesOnly(args, p)
    ensures ValuesListed(args, p + 1, values)
    ensures OpenList(args, p + 1) == (args[p].Format? && args[p].text != "auto")
  {
    CountStep(args, p);
    OpenStep(args, p);
  }

  lemma OpenStep(args: seq<Arg>, p: nat)
    requires p < |args|
    ensures OpenList(args, p + 1) ==
            if args[p].Operand? then OpenList(args, p) else args[p].Format? && args[p].text != "auto"
  {
    if OpenList(args, p + 1) {
      var q :| 0 <= q < p + 1 && args[q].Format? && args[q].text != "auto" &&
               forall r | q < r < p + 1 :: args[r].Operand?;
      if q < p {
        assert args[p].Operand?;
      }
    }
    if args[p].Operand? && OpenList(args, p) {
      var q :| 0 <= q < p && args[q].Format? && args[q].text != "auto" && forall r | q < r < p :: args[r].Operand?;
      assert forall r | q < r < p + 1 :: args[r].Operand?;
    }
  }

  lemma NextAfterShortJoin(args: seq<Arg>, p: nat)
    requires p + 1 < |args| && args[p].ShortJoin? && args[p + 1].Operand?
    ensures MayBeValue(args, p + 1) == !args[p + 1].literal
    ensures Values(args, p + 1) == Values(args, p)
  {
    CountStep(args, p);
  }

  // The only operand that operand p takes.
  lemma TakesOne(args: seq<Arg>, p: nat, values: seq<nat>)
    requires p < |args| && args[p].Operand? && !Extra(args, p) && ValuesListed(args, p, values)
    ensures forall q: nat | q < p ::
              Takes(args, p, q) <==>
              Operands(args, p) >= 2 && Operands(args, p) - 2 < |values| && q == values[Operands(args, p) - 2]
  {
  }

  lemma SettersOfOperand(args: seq<Arg>, p: nat, takes: bool, taken: nat, setters: seq<Setter>)
    requires p < |args| && args[p].Operand?
    requires takes ==> taken < p && args[taken].Operand?
    requires forall q: nat | q < p :: Takes(args, p, q) <==> takes && q == taken
    requires setters ==
             if takes && taken > 0 && args[taken - 1].ShortJoin? && ValidField(args[taken].text)
             then [Setter(args[taken - 1].side, FieldIndex(args[taken].text))] else []
    ensures SettersAt(args, p) == setters
  {
    var pieces: seq<seq<Setter>> := seq(p, q requires 0 <= q < p =>
      if Takes(args, p, q) && q > 0 && args[q - 1].ShortJoin? && ValidField(args[q].text)
      then [Setter(args[q - 1].side, FieldIndex(args[q].text))] else []);
    if takes {
      ConcatOne(pieces, taken);
    } else {
      ConcatEmpty(pieces);
    }
  }

  lemma ColumnsOfOperand(args: seq<Arg>, p: nat, takes: bool, taken: nat, columns: seq<Column>)
    requires p < |args| && args[p].Operand?
    requires takes ==> taken < p && args[taken].Operand?
    requires forall q: nat | q < p :: Takes(args, p, q) <==> takes && q == taken
    requires columns ==
             if takes && !(taken > 0 && args[taken - 1].ShortJoin?) then ListColumns(args[taken].text) else []
    ensures ColumnsAt(args, p) == columns
  {
    var pieces: seq<seq<Column>> := seq(p, q requires 0 <= q < p =>
      if Takes(args, p, q) && !(q > 0 && args[q - 1].ShortJoin?) then ListColumns(args[q].text) else []);
    if takes {
      ConcatOne(pieces, taken);
    } else {
      ConcatEmpty(pieces);
    }
  }

  lemma NumbersOfOperand(args: seq<Arg>, p: nat, takes: bool, taken: nat, numbers: seq<string>)
    requires p < |args| && args[p].Operand?
    requires takes ==> taken < p && args[taken].Operand?
    requires forall q: nat | q < p :: Takes(args, p, q) <==> takes && q == taken
    requires numbers ==
             if !takes then []
             else if taken > 0 && args[taken - 1].ShortJoin? then [args[taken].text]
             else ListNumbers(args[taken].text)
    ensures NumbersAt(args, p) == numbers
  {
    var pieces: seq<seq<string>> := seq(p, q requires 0 <= q < p =>
      if !Takes(args, p, q) then []
      else if q > 0 && args[q - 1].ShortJoin? then [args[q].text]
      else ListNumbers(args[q].text));
    if takes {
      ConcatOne(pieces, taken);
    } else {
      ConcatEmpty(pieces);
    }
  }

  lemma FaultOfOperand(args: seq<Arg>, p: nat, takes: bool, taken: nat)
    requires p < |args| && args[p].Operand? && !Extra(args, p)
    requires takes ==> taken < p && args[taken].Operand?
    requires forall q: nat | q < p :: Takes(args, p, q) <==> takes && q == taken
    ensures Fault(args, p) == if takes then ValueFault(args, p, taken) else []
  {
    var faults := seq(p, q requires 0 <= q < p => if Takes(args, p, q) then ValueFault(args, p, q) else []);
    if takes && ValueFault(args, p, taken) != [] {
      FirstMessageAt(faults, taken);
    } else {
      NoMessage(faults);
    }
  }

  // ---- What the arguments add up ----

  ghost predicate RangedBy(args: seq<Arg>, p: nat)
    requires p <= |args|
  {
    var numbers := Numbers(args, p);
    numbers != [] && OutOfRange(numbers[|numbers| - 1])
  }

  lemma ConcatSnoc<T>(pieces: seq<seq<T>>, piece: seq<T>)
    ensures Concat(pieces + [piece]) == Concat(pieces) + piece
  {
    assert (pieces + [piece])[..|pieces|] == pieces;
  }

  lemma AccumulateStep(args: seq<Arg>, p: nat, setters: seq<Setter>, columns: seq<Column>, numbers: seq<string>,
                       ranged: bool)
    requires p < |args| && SettersAt(args, p) == setters && ColumnsAt(args, p) == columns
    requires NumbersAt(args, p) == numbers && ranged == RangedBy(args, p)
    ensures EarlierSetters(args, p + 1) == EarlierSetters(args, p) + setters
    ensures Columns(args, p + 1) == Columns(args, p) + columns
    ensures RangedBy(args, p + 1) == if numbers != [] then OutOfRange(numbers[|numbers| - 1]) else ranged
  {
    var earlierSetters: seq<seq<Setter>> := seq(p, q requires 0 <= q < p => SettersAt(args, q));
    assert seq(p + 1, q requires 0 <= q < p + 1 => SettersAt(args, q)) == earlierSetters + [setters];
    ConcatSnoc(earlierSetters, setters);
    var earlierColumns: seq<seq<Column>> := seq(p, q requires 0 <= q < p => ColumnsAt(args, q));
    assert seq(p + 1, q requires 0 <= q < p + 1 => ColumnsAt(args, q)) == earlierColumns + [columns];
    ConcatSnoc(earlierColumns, columns);
    var earlierNumbers: seq<seq<string>> := seq(p, q requires 0 <= q < p => NumbersAt(args, q));
    assert seq(p + 1, q requires 0 <= q < p + 1 => NumbersAt(args, q)) == earlierNumbers + [numbers];
    ConcatSnoc(earlierNumbers, numbers);
    assert Numbers(args, p + 1) == Numbers(args, p) + numbers;
  }

  // ---- -e and -t ----

  // The first -e and -t texts before p; all others agree with them.
  ghost predicate FirstOfKind(args: seq<Arg>, p: nat, filler: seq<string>, tab: seq<string>)
    requires p <= |args|
  {
    (filler != [] ==> exists q | 0 <= q < p :: args[q].Filler? && args[q].text == filler[0]) &&
    (forall q | 0 <= q < p && args[q].Filler? :: filler != [] && args[q].text == filler[0]) &&
    (tab != [] ==> exists q | 0 <= q < p :: args[q].Tab? && args[q].text == tab[0]) &&
    (forall q | 0 <= q < p && args[q].Tab? :: tab != [] && TabByte(args[q].text) == TabByte(tab[0]))
  }

  lemma FillerFault(args: seq<Arg>, p: nat, filler: seq<string>, tab: seq<string>)
    requires p < |args| && args[p].Filler? && FirstOfKind(args, p, filler, tab)
    ensures (exists q | 0 <= q < p :: args[q].Filler? && args[q].text != args[p].text) <==>
            filler != [] && filler[0] != args[p].text
  {
  }

  lemma TabFault(args: seq<Arg>, p: nat, filler: seq<string>, tab: seq<string>)
    requires p < |args| && args[p].Tab? && FirstOfKind(args, p, filler, tab)
    ensures (exists q | 0 <= q < p :: args[q].Tab? && TabByte(args[q].text) != TabByte(args[p].text)) <==>
            tab != [] && TabByte(tab[0]) != TabByte(args[p].text)
  {
  }

  lemma KindStep(args: seq<Arg>, p: nat, filler: seq<string>, tab: seq<string>, filler': seq<string>,
                 tab': seq<string>)
    requires p < |args| && FirstOfKind(args, p, filler, tab)
    requires filler' == if args[p].Filler? && filler == [] then [args[p].text] else filler
    requires tab' == if args[p].Tab? && tab == [] then [args[p].text] else tab
    ensures Fault(args, p) == [] ==> FirstOfKind(args, p + 1, filler', tab')
  {
    if Fault(args, p) == [] {
      if args[p].Filler? {
        FillerFault(args, p, filler, tab);
      }
      if args[p].Tab? {
        TabFault(args, p, filler, tab);
      }
    }
  }

  // ---- The files ----

  // The operands before a position that are taken as values, of `seen` that may be.
  function TakenCount(seen: nat, total: nat): nat
  {
    if total < 2 then 0 else if seen < total - 2 then seen else total - 2
  }

  ghost predicate Covered(args: seq<Arg>, p: nat)
    requires p < |args|
  {
    p + 1 < |args| && args[p + 1].Operand? && Taken(args, p + 1)
  }

  ghost predicate LeftBefore(args: seq<Arg>, side: nat, n: nat)
    requires n <= |args|
  {
    exists p | 0 <= p < n :: args[p] == ShortJoin(side) && !Covered(args, p)
  }

  lemma LeftStep(args: seq<Arg>, side: nat, p: nat)
    requires p < |args|
    ensures LeftBefore(args, side, p + 1) == (LeftBefore(args, side, p) || (args[p] == ShortJoin(side) && !Covered(args, p)))
  {
  }

  lemma LeftEnd(args: seq<Arg>, side: nat)
    ensures LeftBefore(args, side, |args|) == ShortJoinLeft(args, side)
  {
  }

  lemma NothingCounted(args: seq<Arg>)
    ensures !OpenList(args, 0) && Values(args, 0) == 0 && FilesOnly(args, 0) == 0
    ensures !LeftBefore(args, 1, 0) && !LeftBefore(args, 2, 0)
  {
    assert (set q: nat | q < 0 && q < |args| && args[q].Operand? && MayBeValue(args, q)) == {};
    assert (set q: nat | q < 0 && q < |args| && args[q].Operand? && !MayBeValue(args, q)) == {};
  }

  lemma MayBeValueAt(args: seq<Arg>, p: nat)
    requires p < |args| && args[p].Operand?
    ensures MayBeValue(args, p) == (!args[p].literal && (OpenList(args, p) || (p > 0 && args[p - 1].ShortJoin?)))
  {
  }

  lemma TakenAt(args: seq<Arg>, p: nat)
    requires p < |args| && args[p].Operand?
    ensures Taken(args, p) == (MayBeValue(args, p) && Values(args, p) + 2 < Operands(args, |args|))
    ensures IsFile(args, p) == !Taken(args, p)
  {
  }

  lemma NotOperand(args: seq<Arg>, p: nat)
    requires p < |args| && !args[p].Operand?
    ensures !IsFile(args, p)
  {
  }
}
