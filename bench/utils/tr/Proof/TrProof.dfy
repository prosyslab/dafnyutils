include "../Spec/TrSpec.dfy"

module TrProof {
  import BenchIO
  import opened BenchWorld
  import opened Emission
  import opened Sequences
  import opened TrSchema
  import opened TrSpec

  // The first pass has read `text` up to `at`.
  ghost predicate Unquoting(text: Bytes, at: nat, cuts: seq<nat>, elements: seq<Element>, notes: seq<Bytes>, warnings: Bytes)
  {
    at <= |text| && |cuts| == |elements| + 1 && |notes| == |elements| && cuts[0] == 0 && cuts[|elements|] == at &&
    (forall i | 0 <= i < |elements| ::
       cuts[i] < |text| && cuts[i + 1] == cuts[i] + UnitLength(text[cuts[i]..]) &&
       elements[i] == UnitElement(text[cuts[i]..]) && notes[i] == UnitWarning(text[cuts[i]..])) &&
    warnings == Concat(notes)
  }

  lemma UnquoteStart(text: Bytes)
    ensures Unquoting(text, 0, [0], [], [], [])
  {
  }

  lemma UnquoteStep(text: Bytes, at: nat, cuts: seq<nat>, elements: seq<Element>, notes: seq<Bytes>, warnings: Bytes)
    requires Unquoting(text, at, cuts, elements, notes, warnings) && at < |text|
    ensures Unquoting(text, at + UnitLength(text[at..]), cuts + [at + UnitLength(text[at..])],
                      elements + [UnitElement(text[at..])], notes + [UnitWarning(text[at..])],
                      warnings + UnitWarning(text[at..]))
  {
    ConcatAppend(notes, UnitWarning(text[at..]));
  }

  lemma UnquoteEnd(text: Bytes, cuts: seq<nat>, elements: seq<Element>, notes: seq<Bytes>, warnings: Bytes)
    requires Unquoting(text, |text|, cuts, elements, notes, warnings)
    ensures Unquoted(text, elements, warnings)
  {
  }

  // A unit has at most four bytes, so the first four decide it.
  lemma UnitPrefix(text: Bytes, length: nat)
    requires text != [] && length == if |text| < 4 then |text| else 4
    ensures UnitLength(text[..length]) == UnitLength(text)
    ensures UnitElement(text[..length]) == UnitElement(text)
    ensures UnitWarning(text[..length]) == UnitWarning(text)
  {
  }

  // An escape or a ']' ends the search for the end of a repeat.
  predicate Stops(elements: seq<Element>, k: nat)
  {
    k < |elements| && (elements[k].escaped || elements[k].byte == ']')
  }

  // Delimited by the last closing pairs: there is one after `i` exactly if the last one is.
  lemma DelimitedByLast(elements: seq<Element>, i: nat, colon: int, equals: int)
    requires -1 <= colon < |elements| && -1 <= equals < |elements|
    requires colon >= 0 ==> Bare(elements, colon, ':') && Bare(elements, colon + 1, ']')
    requires forall k | colon < k < |elements| :: !(Bare(elements, k, ':') && Bare(elements, k + 1, ']'))
    requires equals >= 0 ==> Bare(elements, equals, '=') && Bare(elements, equals + 1, ']')
    requires forall k | equals < k < |elements| :: !(Bare(elements, k, '=') && Bare(elements, k + 1, ']'))
    ensures Delimited(elements, i) <==>
            (Bare(elements, i + 1, ':') && i + 2 <= colon) || (Bare(elements, i + 1, '=') && i + 2 <= equals)
  {
    if Bare(elements, i + 1, ':') && i + 2 <= colon {
      assert elements[i + 1].byte == ':';
    }
    if Bare(elements, i + 1, '=') && i + 2 <= equals {
      assert elements[i + 1].byte == '=';
    }
  }

  lemma RepeatedAtStop(elements: seq<Element>, i: nat, stop: nat)
    requires Bare(elements, i + 2, '*') && i + 3 <= stop <= |elements|
    requires forall k | i + 3 <= k < stop :: !Stops(elements, k)
    requires stop < |elements| ==> Stops(elements, stop)
    ensures Repeated(elements, i) <==> stop < |elements| && !elements[stop].escaped
  {
    if stop < |elements| && !elements[stop].escaped {
      assert elements[stop].byte == ']';
      forall k | i + 3 <= k <= stop
        ensures !elements[k].escaped
      {
        assert k < stop ==> !Stops(elements, k);
      }
    }
    if Repeated(elements, i) {
      var j :| i + 3 <= j < |elements| && elements[j].byte == ']' && forall k | i + 3 <= k <= j :: !elements[k].escaped;
      assert Stops(elements, j);
      assert stop <= j;
    }
  }

  // The second pass has read `elements` up to `at`.
  ghost predicate Expanding(elements: seq<Element>, at: nat, cuts: seq<nat>, pieces: seq<Bytes>, bytes: Bytes)
  {
    Cuts(elements, cuts) && cuts[|cuts| - 1] == at && |pieces| == |cuts| - 1 &&
    (forall k | 0 <= k < |pieces| :: cuts[k] < |elements| && pieces[k] == ConstructBytes(elements, cuts[k])) &&
    bytes == Concat(pieces)
  }

  lemma ReadingStart(elements: seq<Element>)
    ensures Expanding(elements, 0, [0], [], [])
  {
  }

  lemma ReadingStep(elements: seq<Element>, at: nat, cuts: seq<nat>, pieces: seq<Bytes>, bytes: Bytes,
                    range: bool, piece: Bytes)
    requires Expanding(elements, at, cuts, pieces, bytes) && at < |elements|
    requires !LeftOutAt(elements, at) && range == (at + 2 < |elements| && Bare(elements, at + 1, '-'))
    requires range ==> elements[at].byte <= elements[at + 2].byte
    requires piece == if range then ByteRange(elements[at].byte, elements[at + 2].byte) else [elements[at].byte]
    ensures var next := at + (if range then 3 else 1);
            next <= |elements| && Expanding(elements, next, cuts + [next], pieces + [piece], bytes + piece)
  {
    assert range == RangeAt(elements, at);
    ConcatAppend(pieces, piece);
  }

  lemma ReadingEnd(elements: seq<Element>, cuts: seq<nat>, pieces: seq<Bytes>, bytes: Bytes)
    requires Expanding(elements, |elements|, cuts, pieces, bytes)
    ensures Constructs(elements, Expanded(bytes))
  {
  }

  lemma ReadingLeftOut(elements: seq<Element>, at: nat, cuts: seq<nat>, pieces: seq<Bytes>, bytes: Bytes)
    requires Expanding(elements, at, cuts, pieces, bytes) && LeftOutAt(elements, at)
    ensures Constructs(elements, LeftOut)
  {
  }

  lemma ReadingReversed(elements: seq<Element>, at: nat, cuts: seq<nat>, pieces: seq<Bytes>, bytes: Bytes)
    requires Expanding(elements, at, cuts, pieces, bytes) && !LeftOutAt(elements, at)
    requires at + 2 < |elements| && Bare(elements, at + 1, '-') && elements[at].byte > elements[at + 2].byte
    ensures Constructs(elements, Reversed(elements[at].byte, elements[at + 2].byte))
  {
    assert ReversedAt(elements, at);
  }

  lemma ConcatAppend<T>(pieces: seq<seq<T>>, piece: seq<T>)
    ensures Concat(pieces + [piece]) == Concat(pieces) + piece
  {
    assert (pieces + [piece])[..|pieces|] == pieces;
  }

  // The translation table after the first `count` places of set1.
  ghost predicate Tabulated(set1: Bytes, set2: Bytes, count: nat, table: seq<RawByte>)
  {
    count <= |set1| && |table| == 256 && (set1 != [] ==> set2 != []) &&
    forall code {:trigger table[code]} | 0 <= code < 256 :: Image(set1[..count], set2, code as char, table[code])
  }

  lemma TranslationStart(set1: Bytes, set2: Bytes, table: seq<RawByte>)
    requires |table| == 256 && (set1 != [] ==> set2 != [])
    requires forall code | 0 <= code < 256 :: table[code] == code as char
    ensures Tabulated(set1, set2, 0, table)
  {
    assert set1[..0] == [];
  }

  lemma TranslationStep(set1: Bytes, set2: Bytes, count: nat, table: seq<RawByte>)
    requires Tabulated(set1, set2, count, table) && count < |set1|
    ensures set2 != [] && |table| == 256
    ensures Tabulated(set1, set2, count + 1,
                      table[set1[count] as int := set2[if count < |set2| then count else |set2| - 1]])
  {
    var next := set1[..count + 1];
    var added := set1[count];
    var image := set2[if count < |set2| then count else |set2| - 1];
    var updated := table[added as int := image];
    assert next == set1[..count] + [added];
    forall code | 0 <= code < 256
      ensures Image(next, set2, code as char, updated[code])
    {
      var byte: RawByte := code as char;
      if byte == added {
        assert next[count] == byte;
      } else {
        assert Image(set1[..count], set2, byte, table[code]);
        if byte in set1[..count] {
          var i :| 0 <= i < count && set1[..count][i] == byte &&
                   (forall j | i < j < count :: set1[..count][j] != byte) &&
                   table[code] == set2[if i < |set2| then i else |set2| - 1];
          assert next[i] == byte && forall j | i < j < |next| :: next[j] != byte;
        }
      }
    }
  }

  lemma TranslationEnd(set1: Bytes, set2: Bytes, table: seq<RawByte>)
    requires Tabulated(set1, set2, |set1|, table)
    ensures |table| == 256
    ensures forall code {:trigger table[code]} | 0 <= code < 256 :: Image(set1, set2, code as char, table[code])
  {
    assert set1[..|set1|] == set1;
  }

  predicate Below(places: seq<nat>, bound: nat)
  {
    forall k | 0 <= k < |places| :: places[k] < bound
  }

  lemma BelowNext(places: seq<nat>, bound: nat)
    requires Below(places, bound)
    ensures Below(places, bound + 1)
  {
  }

  lemma PickStart(input: Bytes)
    ensures Picked(input, [], []) && Below([], 0)
  {
  }

  lemma PickStep(input: Bytes, places: seq<nat>, output: Bytes, i: nat)
    requires Picked(input, places, output) && Below(places, i) && i < |input|
    ensures Picked(input, places + [i], output + [input[i]]) && Below(places + [i], i + 1)
  {
  }

  lemma DeleteEnd(input: Bytes, set1: Bytes, places: seq<nat>, output: Bytes)
    requires Picked(input, places, output)
    requires forall p: nat :: p in places <==> p < |input| && input[p] !in set1
    ensures Deleted(input, set1, output)
  {
  }

  // The byte at `p` does not repeat a byte of `repeated`.
  predicate Survives(input: Bytes, repeated: Bytes, p: nat)
    requires p < |input|
  {
    p == 0 || input[p] != input[p - 1] || input[p] !in repeated
  }

  lemma SqueezeEnd(input: Bytes, repeated: Bytes, places: seq<nat>, output: Bytes)
    requires Picked(input, places, output)
    requires forall p: nat :: p in places <==> p < |input| && Survives(input, repeated, p)
    ensures Squeezed(input, repeated, output)
  {
  }

  // A translation that reaches the input has a byte to translate to.
  lemma TranslationHasTarget(raw: TrCmdRaw, warnings: Bytes, strings: Strings)
    requires 1 <= |raw.operands| <= 2 && OperandsRead(raw, warnings, strings) && strings.Strings?
    ensures Translating(raw) && strings.set1 != [] ==> strings.set2 != []
  {
  }

  twostate lemma ReportImpliesSpec(raw: TrCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
    ensures Spec(raw, io, exit)
  {
  }
}
