include "../Spec/DuSpec.dfy"

module DuProof {
  import BenchIO
  import opened BenchWorld
  import opened Emission
  import opened DuSchema
  import opened DuSpec

  // A number that is too large stays at the limit while it is read.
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
  lemma VerdictSaturates(value: nat, rest: string)
    ensures Verdict(Saturated(value), rest) == Verdict(value, rest)
  {
    if value >= Limit && rest != "" && Power(rest[0]) != 0 {
      var unit: nat := if SuffixLength(rest) == 2 then 1000 else 1024;
      var scale := Pow(unit, Power(rest[0]));
      PowPositive(unit, Power(rest[0]));
      assert value * scale >= value;
      assert Limit * scale >= Limit;
    }
  }

  lemma RunUnique(text: string, from: nat, first: nat, second: nat, digits: string)
    requires Run(text, from, first, digits) && Run(text, from, second, digits)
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
    var blank1: nat :| Run(text, 0, blank1, Blanks) &&
                       var at := if blank1 < |text| && text[blank1] == '+' then blank1 + 1 else blank1;
                       if at < |text| && text[at] in "0123456789" then NumberAt(text, at, first)
                       else if text != "" && text[0] in "eEgGkKmMpPtTyYzZ" then first == Number(1, text)
                       else first == NoNumber;
    var blank2: nat :| Run(text, 0, blank2, Blanks) &&
                       var at := if blank2 < |text| && text[blank2] == '+' then blank2 + 1 else blank2;
                       if at < |text| && text[at] in "0123456789" then NumberAt(text, at, second)
                       else if text != "" && text[0] in "eEgGkKmMpPtTyYzZ" then second == Number(1, text)
                       else second == NoNumber;
    RunUnique(text, 0, blank1, blank2, Blanks);
    var at := if blank1 < |text| && text[blank1] == '+' then blank1 + 1 else blank1;
    if at < |text| && text[at] in "0123456789" {
      var radix := RadixAt(text, at);
      var end1: nat :| Run(text, radix.start, end1, radix.digits) &&
                       first == Number(ValueOf(text[radix.start..end1], radix.base), text[end1..]);
      var end2: nat :| Run(text, radix.start, end2, radix.digits) &&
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
        first == match lead1 case NoNumber => NotASize case Number(value, rest) => Verdict(value, rest);
      var lead2: Lead :|
        LeadingNumber(size, lead2) &&
        second == match lead2 case NoNumber => NotASize case Number(value, rest) => Verdict(value, rest);
      LeadingNumberUnique(size, lead1, lead2);
    }
  }

  // Whether sizes are in bytes after one more word of the command line.
  lemma InBytesNext(given: seq<Given>, i: nat, inBytes: bool, reading: SizeReading)
    requires i < |given| && (inBytes <==> InBytes(given[..i]))
    requires given[i].SizeGiven? ==> SizeOf(given[i].size, reading)
    ensures InBytes(given[..i + 1]) <==>
            if given[i].BytesGiven? then true
            else if given[i].SizeGiven? then reading == ByteUnit
            else inBytes
  {
    var before := given[..i];
    var after := given[..i + 1];
    assert after[i] == given[i];
    assert forall k | 0 <= k < i :: after[k] == before[k];
    if given[i].BadOption? {
      if InBytes(before) {
        var last: nat :|
          last < |before| && !before[last].BadOption? && (forall k | last < k < |before| :: before[k].BadOption?) &&
          (before[last].BytesGiven? || SizeOf(before[last].size, ByteUnit));
        assert after[last] == before[last];
      }
      if InBytes(after) {
        var last: nat :|
          last < |after| && !after[last].BadOption? && (forall k | last < k < |after| :: after[k].BadOption?) &&
          (after[last].BytesGiven? || SizeOf(after[last].size, ByteUnit));
        assert last < i && before[last] == after[last];
      }
    } else {
      if InBytes(after) {
        var last: nat :|
          last < |after| && !after[last].BadOption? && (forall k | last < k < |after| :: after[k].BadOption?) &&
          (after[last].BytesGiven? || SizeOf(after[last].size, ByteUnit));
        assert last == i;
        if given[i].SizeGiven? {
          SizeUnique(given[i].size, reading, ByteUnit);
        }
      }
    }
  }

  // Later answers do not change what is said about an earlier FILE.
  lemma ListedKept(
    operands: seq<string>, names: seq<string>, answers: seq<IOResult<FileStatus>>, name: string,
    answer: IOResult<FileStatus>, i: nat, observations: StatusTimeObservations,
    failures: NativeFailureRequest -> int, fs: FileSystem, part: Part)
    requires i < |answers| < |operands| && |names| == |answers|
    requires FileListed(operands, names, answers, i, observations, failures, fs, part)
    ensures FileListed(operands, names + [name], answers + [answer], i, observations, failures, fs, part)
  {
    var more := answers + [answer];
    assert forall j | 0 <= j <= i :: more[j] == answers[j];
    assert (names + [name])[i] == names[i];
    assert CountedBefore(operands, more, i) == CountedBefore(operands, answers, i);
  }

  twostate lemma ReportImpliesSpec(raw: DuCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
    ensures Spec(raw, io, exit)
  {
  }
}
