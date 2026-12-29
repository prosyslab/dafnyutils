include "../Spec/ExprSpec.dfy"

module ExprProof {
  import BenchIO
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened Emission
  import opened ExprSchema
  import opened ExprSpec

  // A syntax error replaces every outcome alike, and without one the outcome stays.
  lemma SkippedOutcome(term: Term, outcome: Outcome)
    ensures Skipped(term, outcome) == if Skipped(term, Value([])).Failed? then Skipped(term, Value([])) else outcome
    ensures Skipped(term, Value([])).Failed? <==> Broken(term)
  {
    match term
    case Operation(_, operands) =>
      if operands != [] {
        SkippedOutcome(operands[|operands| - 1], outcome);
      }
    case _ =>
  }

  lemma SkippedComplete(term: Term, outcome: Outcome)
    requires !Broken(term)
    ensures Skipped(term, outcome) == outcome
  {
    SkippedOutcome(term, outcome);
  }

  lemma OperatorIsNotKeyword(operator: string, level: nat)
    requires level < |Levels| && operator in Levels[level]
    ensures operator !in Keywords
  {
  }

  lemma EncodeMinus(digits: string)
    ensures Utf8.Encode("-" + digits) == "-" + Utf8.Encode(digits)
  {
    assert ("-" + digits)[1..] == digits;
  }

  // Where two texts first differ decides their order.
  lemma FirstDifference(a: Bytes, b: Bytes, n: nat)
    requires n <= |a| && n <= |b| && a[..n] == b[..n]
    requires n < |a| && n < |b| ==> a[n] != b[n]
    ensures Less(a, b) <==> if n < |a| && n < |b| then a[n] < b[n] else n == |a| && n < |b|
  {
    if n < |a| && n < |b| {
      forall m: nat | m < |a| && m < |b| && a[..m] == b[..m] && a[m] < b[m]
        ensures m == n
      {
        if m < n {
          assert a[m] == a[..n][m] == b[..n][m] == b[m];
        } else if n < m {
          assert a[n] == a[..m][n] == b[..m][n] == b[n];
        }
      }
      if |a| < |b| && a == b[..|a|] {
        assert false;
      }
    } else if n == |a| {
      assert a == b[..|a|];
    } else {
      forall m: nat | m < |a| && m < |b| && a[..m] == b[..m]
        ensures !(a[m] < b[m])
      {
        assert a[m] == a[..n][m] == b[..n][m] == b[m];
      }
    }
  }

  // Series without the demand that the operands go as far as they can.
  ghost predicate Started(tokens: seq<string>, level: nat, at: int, operands: seq<Term>, operators: seq<string>,
                          ends: seq<int>)
    requires level < |Levels| && 0 <= at <= |tokens|
  {
    |operands| == |ends| == |operators| + 1 &&
    Reads(tokens, level + 1, at, operands[0], ends[0]) &&
    (forall i | 0 <= i < |operators| ::
       !Broken(operands[i]) && at <= ends[i] < |tokens| && operators[i] == tokens[ends[i]] &&
       operators[i] in Levels[level] && Reads(tokens, level + 1, ends[i] + 1, operands[i + 1], ends[i + 1]))
  }

  lemma Extended(tokens: seq<string>, level: nat, at: int, operands: seq<Term>, operators: seq<string>,
                 ends: seq<int>, operand: Term, end: int)
    requires level < |Levels| && 0 <= at <= |tokens|
    requires Started(tokens, level, at, operands, operators, ends)
    requires var last := ends[|operators|];
             !Broken(operands[|operators|]) && at <= last < |tokens| && tokens[last] in Levels[level] &&
             Reads(tokens, level + 1, last + 1, operand, end)
    ensures Started(tokens, level, at, operands + [operand], operators + [tokens[ends[|operators|]]], ends + [end])
    ensures LeftAssociated(operands + [operand], operators + [tokens[ends[|operators|]]]) ==
            Operation(tokens[ends[|operators|]], [LeftAssociated(operands, operators), operand])
  {
    hide Reads;
    var operator := tokens[ends[|operators|]];
    assert (operands + [operand])[..|operands|] == operands;
    assert (operators + [operator])[..|operators|] == operators;
  }

  twostate lemma ReportImpliesSpec(raw: ExprCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(raw, report) && Emitted(io, report, OnWriteError, exit)
    ensures Spec(raw, io, exit)
  {
  }
}
