include "../Spec/CsplitSpec.dfy"

module CsplitProof {
  import BenchIO
  import C = IOContract
  import opened BenchWorld
  import opened Emission
  import opened Sequences
  import opened CsplitSchema
  import opened CsplitSpec
  import opened InputFiles

  twostate lemma ReportImpliesSpec(raw: CsplitCmdRaw, io: BenchIO.IO, new report: Report, new exit: int)
    requires PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
    ensures Spec(raw, io, exit)
  {
  }

  // A run that ends because FILE cannot be opened.
  lemma NotOpened(
    writer: Writer, calls: Calls, streams: TrustedStreamRequest -> TrustedStreamResult,
    stdinFile: IOResult<StandardFile>, fs: FileSystem, before: InputState, input: Input, numbers: seq<nat>,
    warnings: Bytes, after: InputState, fs2: FileSystem, report: Report, overwritten: bool, read: IOResult<Bytes>,
    taken: InputState)
    requires IsInput(calls, fs, stdinFile, input, OutputName(0), overwritten)
    requires Taken(fs, streams, input, overwritten, before, taken, read) && after.bytes == taken.bytes && fs2 == fs
    requires input.File?
    requires var probed := if overwritten then C.ObservedOpenReadFileResultFields(fs, before, streams, input.path)
                           else read;
             C.ReadResultStage(probed) == OpenFailed &&
             report == Rejected(OpenErrorText(C.QuoteafPathResult(input.path), ErrorReason(probed.e)), 1)
    ensures SplitRun(writer, calls, streams, stdinFile, fs, before, input, numbers, warnings, after, fs2, report)
  {
    hide IsInput, Taken;
  }

  // A run that has the data of the input.
  lemma Opened(
    writer: Writer, calls: Calls, streams: TrustedStreamRequest -> TrustedStreamResult,
    stdinFile: IOResult<StandardFile>, fs: FileSystem, before: InputState, input: Input, numbers: seq<nat>,
    warnings: Bytes, after: InputState, fs2: FileSystem, report: Report, overwritten: bool, read: IOResult<Bytes>,
    taken: InputState, text: Bytes, pieces: seq<Bytes>, missing: Missing, clash: nat, lost: bool)
    requires IsInput(calls, fs, stdinFile, input, OutputName(0), overwritten)
    requires Taken(fs, streams, input, overwritten, before, taken, read) && after.bytes == taken.bytes
    requires input.File? ==>
               C.ReadResultStage(if overwritten then C.ObservedOpenReadFileResultFields(fs, before, streams, input.path)
                                 else read) != OpenFailed
    requires Usable(input, read, text) && Split(text, numbers, pieces, missing)
    requires Clash(calls, fs, stdinFile, input, |C.ReadResultData(read)|, |pieces|, clash)
    requires Loses(text, numbers, |pieces|, clash, lost)
    requires lost ==> fs2 == fs && report == Rejected(warnings + ClashText(C.QuoteafPathResult(OutputName(clash))), 1)
    requires !lost ==> Produced(writer, calls, fs, input, read, text, pieces, missing, warnings, fs2, report)
    ensures SplitRun(writer, calls, streams, stdinFile, fs, before, input, numbers, warnings, after, fs2, report)
  {
    hide IsInput, Taken, Usable, Split, Clash, Loses, Produced;
  }

  // The blanks of a numeral end at `start`, so it has one sign and one run of digits.
  lemma NumeralShape(text: string, sign: string, digits: string, start: nat)
    requires Numeral(text, sign, digits)
    requires start <= |text| && forall k | 0 <= k < start :: Blank(text[k])
    requires start == |text| || !Blank(text[start])
    ensures start + |sign| + |digits| == |text| && text[start..] == sign + digits
  {
    var blanks: string :| (forall c | c in blanks :: Blank(c)) && text == blanks + sign + digits;
    var rest := sign + digits;
    assert text == blanks + rest;
    assert rest[0] == if sign == "" then digits[0] else sign[0];
    assert Digit(digits[0]) by {
      assert digits[0] in digits;
    }
    assert !Blank(rest[0]);
    assert text[|blanks|] == rest[0];
    if |blanks| < start {
      assert Blank(text[|blanks|]);
    } else if start < |blanks| {
      assert text[start] == blanks[start];
      assert blanks[start] in blanks;
    }
  }

  // A position that starts line `line`, with all lines before it.
  ghost predicate Reached(data: Bytes, line: nat, offset: nat)
  {
    1 <= line && offset <= |data| && multiset(data[..offset])['\n'] == line - 1 &&
    if line == 1 then offset == 0 else 0 < offset && data[offset - 1] == '\n'
  }

  lemma ReachedIsOffset(data: Bytes, line: nat, offset: nat)
    requires Reached(data, line, offset)
    ensures LineOffset(data, line, offset)
  {
    assert data == data[..offset] + data[offset..];
  }

  lemma NextLine(data: Bytes, line: nat, offset: nat, newline: nat)
    requires Reached(data, line, offset)
    requires offset <= newline < |data| && data[newline] == '\n' && '\n' !in data[offset..newline]
    ensures Reached(data, line + 1, newline + 1)
  {
    var middle := data[offset..newline];
    assert data[..newline + 1] == data[..offset] + middle + ['\n'];
    assert multiset(middle)['\n'] == 0;
  }

  lemma NoMoreLines(data: Bytes, line: nat, offset: nat)
    requires Reached(data, line, offset)
    requires '\n' !in data[offset..]
    ensures multiset(data)['\n'] == line - 1
  {
    assert data == data[..offset] + data[offset..];
    assert multiset(data[offset..])['\n'] == 0;
  }

  lemma LineStartUnique(data: Bytes, line: nat, first: nat, second: nat)
    requires LineOffset(data, line, first) && LineOffset(data, line, second)
    ensures first == second
  {
    if 1 < line && line - 1 <= multiset(data)['\n'] && first != second {
      var low := if first < second then first else second;
      var high := if first < second then second else first;
      assert data[..high] == data[..low] + data[low..high];
      assert data[low..high][high - 1 - low] == '\n';
      assert '\n' in multiset(data[low..high]);
    }
  }

  // Why a line is missing, and whether GNU had closed the file before it, from the position of the last search.
  lemma Exhausted(data: Bytes, target: nat, line: nat, offset: nat, previous: nat)
    requires 0 < target
    requires Reached(data, line, offset) && line <= target
    requires 1 < line ==> Reached(data, line - 1, previous) && previous < offset
    requires line < target ==> '\n' !in data[offset..]
    requires !(line == target && offset < |data|)
    ensures LineOffset(data, target, |data|)
    ensures ClosedFirst(data, NoLine(target)) <==>
            1 < target && (line == target || (line == target - 1 && offset < |data|))
  {
    if line == target {
      ReachedIsOffset(data, line, offset);
      if 1 < target {
        ReachedIsOffset(data, line - 1, previous);
        assert LineExists(data, target - 1);
      }
    } else {
      NoMoreLines(data, line, offset);
      if 1 < target {
        if line == target - 1 {
          ReachedIsOffset(data, line, offset);
        }
        if line == target - 1 && offset < |data| {
          assert LineExists(data, target - 1);
        } else {
          assert LineOffset(data, target - 1, |data|);
          forall other: nat {:trigger LineOffset(data, target - 1, other)} | other < |data| && LineOffset(data, target - 1, other)
            ensures false
          {
            LineStartUnique(data, target - 1, other, |data|);
          }
        }
      }
    }
  }

  lemma NumbersOrdered(patterns: seq<string>, numbers: seq<nat>, fault: Bytes)
    requires PatternsRead(patterns, numbers, fault)
    ensures forall k: nat {:trigger numbers[k]} | k < |numbers| :: 0 < numbers[k] && (k == 0 || numbers[k - 1] <= numbers[k])
  {
    forall k: nat {:trigger numbers[k]} | k < |numbers|
      ensures 0 < numbers[k] && (k == 0 || numbers[k - 1] <= numbers[k])
    {
      var number := numbers[k];
      assert Accepted(patterns, numbers, k);
    }
  }

  // The PATTERNs that are accepted so far, with the warning, if any, that each of them gave.
  ghost predicate Patterns(patterns: seq<string>, numbers: seq<nat>, lines: seq<Bytes>)
  {
    |lines| == |numbers| <= |patterns| &&
    (forall k: nat {:trigger Accepted(patterns, numbers, k)} | k < |numbers| :: Accepted(patterns, numbers, k)) &&
    forall k: nat {:trigger lines[k]} | k < |numbers| ::
      lines[k] == if 0 < k && numbers[k] == numbers[k - 1] then SameLineText(Quoted(patterns[k])) else []
  }

  lemma NextPattern(patterns: seq<string>, numbers: seq<nat>, lines: seq<Bytes>, value: nat, line: Bytes)
    requires Patterns(patterns, numbers, lines) && |numbers| < |patterns|
    requires Accepted(patterns, numbers + [value], |numbers|)
    requires line == if 0 < |numbers| && value == numbers[|numbers| - 1] then SameLineText(Quoted(patterns[|numbers|])) else []
    ensures Patterns(patterns, numbers + [value], lines + [line])
  {
    var more, texts := numbers + [value], lines + [line];
    forall k: nat | k < |more|
      ensures Accepted(patterns, more, k)
      ensures texts[k] == if 0 < k && more[k] == more[k - 1] then SameLineText(Quoted(patterns[k])) else []
    {
      if k < |numbers| {
        var number := numbers[k];
        assert Accepted(patterns, numbers, k);
        assert more[k] == numbers[k] && texts[k] == lines[k];
        assert 0 < k ==> more[k - 1] == numbers[k - 1];
      }
    }
  }

  lemma PatternsGive(patterns: seq<string>, numbers: seq<nat>, lines: seq<Bytes>, fault: Bytes)
    requires Patterns(patterns, numbers, lines)
    requires fault != [] ==> |numbers| < |patterns| && Refused(patterns, numbers, fault)
    requires fault == [] ==> |numbers| == |patterns|
    ensures PatternsRead(patterns, numbers, fault)
    ensures Warned(patterns, numbers, Concat(lines))
  {
  }

  lemma JoinOneMore(pieces: seq<Bytes>, piece: Bytes)
    ensures Concat(pieces + [piece]) == Concat(pieces) + piece
  {
    assert (pieces + [piece])[..|pieces|] == pieces;
  }

  // The pieces that are cut so far, each at the start of the line that its PATTERN names.
  ghost predicate Cut(data: Bytes, numbers: seq<nat>, pieces: seq<Bytes>, cuts: seq<nat>)
  {
    |pieces| <= |numbers| && |cuts| == |pieces| + 1 && cuts[0] == 0 && cuts[|pieces|] <= |data| &&
    (forall i: nat {:trigger pieces[i]} | i < |pieces| ::
       cuts[i] <= cuts[i + 1] <= |data| && pieces[i] == data[cuts[i]..cuts[i + 1]]) &&
    forall i: nat {:trigger numbers[i]} | i < |pieces| ::
      LineOffset(data, numbers[i], cuts[i + 1]) && cuts[i + 1] < |data|
  }

  lemma NextCut(data: Bytes, numbers: seq<nat>, pieces: seq<Bytes>, cuts: seq<nat>, offset: nat)
    requires Cut(data, numbers, pieces, cuts) && |pieces| < |numbers|
    requires cuts[|pieces|] <= offset < |data| && LineOffset(data, numbers[|pieces|], offset)
    ensures Cut(data, numbers, pieces + [data[cuts[|pieces|]..offset]], cuts + [offset])
  {
    hide LineOffset;
    var more, ends := pieces + [data[cuts[|pieces|]..offset]], cuts + [offset];
    forall i: nat {:trigger more[i]} | i < |more|
      ensures ends[i] <= ends[i + 1] <= |data| && more[i] == data[ends[i]..ends[i + 1]]
      ensures LineOffset(data, numbers[i], ends[i + 1]) && ends[i + 1] < |data|
    {
      if i < |pieces| {
        assert more[i] == pieces[i] && ends[i] == cuts[i] && ends[i + 1] == cuts[i + 1];
      }
    }
  }

  lemma LastCut(data: Bytes, numbers: seq<nat>, pieces: seq<Bytes>, cuts: seq<nat>, missing: Missing)
    requires Cut(data, numbers, pieces, cuts)
    requires missing.AllFound? ==> |pieces| == |numbers|
    requires missing.NoLine? ==>
               |pieces| < |numbers| && missing.line == numbers[|pieces|] && LineOffset(data, missing.line, |data|)
    ensures Split(data, numbers, pieces + [data[cuts[|pieces|]..]], missing)
  {
    hide LineOffset;
    var more, ends := pieces + [data[cuts[|pieces|]..]], cuts + [|data|];
    forall i: nat {:trigger more[i]} | i < |more|
      ensures ends[i] <= ends[i + 1] <= |data| && more[i] == data[ends[i]..ends[i + 1]]
    {
      if i < |pieces| {
        assert more[i] == pieces[i] && ends[i] == cuts[i] && ends[i + 1] == cuts[i + 1];
      } else {
        assert data[cuts[i]..] == data[cuts[i]..|data|];
      }
    }
    forall i: nat {:trigger numbers[i]} | i < |more| - 1
      ensures LineOffset(data, numbers[i], ends[i + 1]) && ends[i + 1] < |data|
    {
      var number := numbers[i];
      assert ends[i + 1] == cuts[i + 1];
    }
    assert CutsAt(data, numbers, more, ends);
  }
}
