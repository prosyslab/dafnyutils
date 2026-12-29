include "../Spec/DdSpec.dfy"

module DdProof {
  import opened BenchWorld
  import opened DdSpec

  lemma JoinOneMore(parts: seq<string>, part: string, separator: char)
    requires parts != []
    ensures Join(parts + [part], separator) == Join(parts, separator) + [separator] + part
  {
    assert (parts + [part])[..|parts|] == parts;
  }

  lemma JoinHolds(parts: seq<string>, separator: char)
    requires 1 < |parts|
    ensures separator in Join(parts, separator)
  {
    var head := Join(parts[..|parts| - 1], separator);
    assert Join(parts, separator)[|head|] == separator;
  }

  // A text has one division at its separators.
  lemma PartsUnique(text: string, separator: char, first: seq<string>, second: seq<string>)
    requires Parts(text, separator, first) && Parts(text, separator, second)
    ensures first == second
    decreases |first|
  {
    if |first| == 1 || |second| == 1 {
      if |first| != |second| {
        var whole := if |first| == 1 then first else second;
        var split := if |first| == 1 then second else first;
        JoinHolds(split, separator);
        assert whole[0] in whole;
      }
      assert first == [first[0]] && second == [second[0]];
    } else {
      var a, b := first[|first| - 1], second[|second| - 1];
      var x, y := Join(first[..|first| - 1], separator), Join(second[..|second| - 1], separator);
      assert text == x + [separator] + a && text == y + [separator] + b;
      assert a in first && b in second;
      if |a| < |b| {
        assert b[|b| - |a| - 1] == text[|text| - |a| - 1] == separator;
      } else if |b| < |a| {
        assert a[|a| - |b| - 1] == text[|text| - |b| - 1] == separator;
      }
      assert a == text[|text| - |a|..] && b == text[|text| - |b|..];
      assert x == text[..|x|] && y == text[..|y|];
      assert forall part | part in first[..|first| - 1] :: part in first;
      assert forall part | part in second[..|second| - 1] :: part in second;
      PartsUnique(x, separator, first[..|first| - 1], second[..|second| - 1]);
      assert first == first[..|first| - 1] + [a] && second == second[..|second| - 1] + [b];
    }
  }

  lemma AssignsUnique(operand: string, name: string, value: string, other: string, rest: string)
    requires Assigns(operand, name, value) && Assigns(operand, other, rest)
    requires '=' !in name && '=' !in other
    ensures name == other && value == rest
  {
    if |name| < |other| {
      assert other[|name|] == operand[|name|] == '=';
    } else if |other| < |name| {
      assert name[|other|] == operand[|other|] == '=';
    }
    assert name == operand[..|name|] == other;
    assert value == operand[|name| + 1..] == rest;
  }

  // One operand has one value for a name, so `Lists` can be read from any division of it.
  lemma ListsOne(operand: string, name: string, symbol: string, value: string, parts: seq<string>)
    requires Assigns(operand, name, value) && Parts(value, ',', parts)
    ensures Lists(operand, name, symbol) <==> symbol in parts
  {
    if Lists(operand, name, symbol) {
      var other: string, others: seq<string> :|
        Assigns(operand, name, other) && Parts(other, ',', others) && symbol in others;
      assert other == operand[|name| + 1..] == value;
      PartsUnique(value, ',', parts, others);
    }
  }

  lemma NumberReadUnique(text: string, first: Reading, firstWarnings: nat, second: Reading, secondWarnings: nat)
    requires NumberRead(text, first, firstWarnings) && NumberRead(text, second, secondWarnings)
    ensures first == second && firstWarnings == secondWarnings
  {
    hide FactorOf;
    var factors: seq<string>, last: nat :| NumberReadAt(text, first, firstWarnings, factors, last);
    var others: seq<string>, other: nat :| NumberReadAt(text, second, secondWarnings, others, other);
    PartsUnique(text, 'x', factors, others);
    if last < other {
      var factor := factors[last];
    } else if other < last {
      var factor := factors[other];
    }
  }

  lemma LastValueUnique(operands: seq<string>, name: string, value: string, other: string)
    requires LastValue(operands, name, value) && LastValue(operands, name, other)
    ensures value == other
  {
    var k: nat :| k < |operands| && Assigns(operands[k], name, value) &&
                  forall j: nat | k < j < |operands| :: !(name + "=" <= operands[j]);
    var n: nat :| n < |operands| && Assigns(operands[n], name, other) &&
                  forall j: nat | n < j < |operands| :: !(name + "=" <= operands[j]);
    assert name + "=" <= operands[k] && name + "=" <= operands[n];
    assert k == n;
    assert value == operands[k][|name| + 1..] == other;
  }

  // The value of an accepted number operand is within the limits of its name.
  lemma AcceptedNumber(
    operands: seq<string>, counts: seq<nat>, name: string, value: string, reading: Reading, warnings: nat)
    requires |counts| == |operands|
    requires forall k: nat {:trigger counts[k]} | k < |counts| :: OperandRead(operands[k], counts[k], [])
    requires LastValue(operands, name, value) && NumberRead(value, reading, warnings)
    requires TakesNumber(name)
    ensures reading.Fits? && Least(name) <= reading.n <= Most(name)
  {
    hide *;
    reveal LastValue, Assigns, OperandRead, OperandAt, TakesNumber, Symbols, Least, Most, NumberFault, InvalidNumberText;
    var k: nat :| k < |operands| && Assigns(operands[k], name, value) &&
                  forall j: nat | k < j < |operands| :: !(name + "=" <= operands[j]);
    var count := counts[k];
    assert '=' !in name;
    assert operands[k][|name|] == '=';
    var other: string, rest: string :|
      '=' !in other && Assigns(operands[k], other, rest) && OperandAt(operands[k], count, [], other, rest);
    AssignsUnique(operands[k], name, value, other, rest);
    assert Symbols(name) == [] && name != "if" && name != "of";
    var found: Reading :|
      NumberRead(value, found, count) && [] == NumberFault(Quoteaf(value), name, found);
    NumberReadUnique(value, reading, warnings, found, count);
    var quoted := Quoteaf(value);
    assert |InvalidNumberText(quoted, false)| > 0 && |InvalidNumberText(quoted, true)| > 0;
  }

  lemma ScannedClean(operands: seq<string>, warnings: Bytes) returns (counts: seq<nat>)
    requires Scanned(operands, warnings, [])
    ensures |counts| == |operands|
    ensures forall k: nat {:trigger counts[k]} | k < |counts| :: OperandRead(operands[k], counts[k], [])
  {
    hide OperandRead, CombinationFault;
    counts :| ScannedAt(operands, warnings, [], counts);
  }
}
