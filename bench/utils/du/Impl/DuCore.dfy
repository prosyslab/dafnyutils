include "../Spec/DuSpec.dfy"
include "../Proof/DuProof.dfy"

module DuCore {
  import BenchIO
  import C = IOContract
  import Result = Results
  import CliText
  import Decimal
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened Emission
  import opened DuSchema
  import opened DuSpec
  import opened DuProof

  method RunEnd(text: string, from: nat, digits: string) returns (to: nat)
    requires from <= |text|
    ensures Run(text, from, to, digits)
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
      assert Run(text, radix.start, end, radix.digits);
      exact := Number(ValueOf(text[radix.start..end], radix.base), text[end..]);
      lead := Number(value, text[end..]);
      assert NumberAt(text, at, exact);
    } else if text != "" && text[0] in "eEgGkKmMpPtTyYzZ" {
      exact := Number(1, text);
      lead := Number(1, text);
    } else {
      exact := NoNumber;
      lead := NoNumber;
    }
  }

  method ReadSize(text: string) returns (reading: SizeReading)
    ensures SizeOf(text, reading)
  {
    var size := if text != "" && text[0] == '\'' then text[1..] else text;
    if size != "" && (size <= "human-readable" || size <= "si") {
      return OtherUnit;
    }
    var lead;
    ghost var exact;
    lead, exact := ReadLead(size);
    match lead {
      case NoNumber => reading := NotASize;
      case Number(value, rest) =>
        VerdictSaturates(exact.value, rest);
        reading := Verdict(value, rest);
    }
  }

  // The first refused SIZE, or |given| if every SIZE is accepted. Then `inBytes` says whether sizes are
  // printed in bytes.
  method ReadSizes(given: seq<Given>) returns (stop: nat, reading: SizeReading, inBytes: bool)
    ensures stop <= |given|
    ensures forall i | 0 <= i < stop :: !Refused(given[i])
    ensures stop < |given| ==> given[stop].SizeGiven? && SizeOf(given[stop].size, reading) && Refusal(reading)
    ensures stop == |given| ==> (inBytes <==> InBytes(given))
  {
    stop, reading, inBytes := 0, ByteUnit, false;
    while stop < |given|
      invariant 0 <= stop <= |given|
      invariant forall i | 0 <= i < stop :: !Refused(given[i])
      invariant inBytes <==> InBytes(given[..stop])
    {
      var word := given[stop];
      ghost var before := inBytes;
      if word.SizeGiven? {
        reading := ReadSize(word.size);
        if Refusal(reading) {
          return;
        }
        forall other: SizeReading | SizeOf(word.size, other) ensures !Refusal(other) {
          SizeUnique(word.size, reading, other);
        }
        inBytes := reading == ByteUnit;
      } else if word.BytesGiven? {
        inBytes := true;
      }
      InBytesNext(given, stop, before, reading);
      stop := stop + 1;
    }
    assert given[..stop] == given;
  }

  method Name(operand: string) returns (name: string)
    ensures Named(operand, name)
  {
    if operand == "//" {
      return operand;
    }
    var cut := |operand|;
    while cut > 0 && operand[cut - 1] == '/'
      invariant 0 <= cut <= |operand|
      invariant forall i | cut <= i < |operand| :: operand[i] == '/'
    {
      cut := cut - 1;
    }
    name := operand[..cut] + (if cut < |operand| then "/" else "");
  }

  method ListFiles(operands: seq<string>, io: BenchIO.IO) returns (report: Report)
    modifies io.statusObservationsRegion
    ensures Listed(operands, io.statusObservations(), io.trustedNativeFailures(), io.fs(), report)
  {
    hide StatusOf, Named, CliText.NotSupportedText, CannotText, FilePart;
    var parts: seq<Part> := [];
    var seen: set<HostInodeKey> := {};
    var failed := false;
    ghost var names: seq<string> := [];
    ghost var answers: seq<IOResult<FileStatus>> := [];
    for i := 0 to |operands|
      invariant |names| == |answers| == |parts| == i
      invariant forall k | 0 <= k < i ::
          FileListed(operands, names, answers, k, io.statusObservations(), io.trustedNativeFailures(),
                     io.fs(), parts[k])
      invariant forall key :: key in seen <==>
                              exists k | 0 <= k < i ::
                                operands[k] != "" && answers[k].Ok? && answers[k].v.hostKey == key
      invariant failed <==> exists k | 0 <= k < i :: parts[k].Diag?
    {
      var operand := operands[i];
      var name := Name(operand);
      var answer: IOResult<FileStatus> := Result.Ok(DEFAULT_FILE_STATUS);
      var counted := false;
      if operand != "" {
        answer := LookAt(name, io);
        counted := answer.Ok? && answer.v.hostKey in seen;
      }
      var part := PartFor(operand, name, answer, counted, io);
      ghost var moreNames, moreAnswers := names + [name], answers + [answer];
      forall k | 0 <= k < i
        ensures FileListed(operands, moreNames, moreAnswers, k, io.statusObservations(),
                           io.trustedNativeFailures(), io.fs(), parts[k])
      {
        ListedKept(operands, names, answers, name, answer, k, io.statusObservations(),
                   io.trustedNativeFailures(), io.fs(), parts[k]);
      }
      assert CountedBefore(operands, moreAnswers, i) == counted || operand == "" || answer.Err?;
      assert part == FilePart(operand, name, answer, CountedBefore(operands, moreAnswers, i)) by {
        reveal FilePart();
      }
      assert FileListed(operands, moreNames, moreAnswers, i, io.statusObservations(), io.trustedNativeFailures(),
                        io.fs(), part);
      if operand != "" && answer.Ok? {
        seen := seen + {answer.v.hostKey};
      }
      assert forall k | 0 <= k < i :: (parts + [part])[k] == parts[k];
      assert (parts + [part])[i] == part;
      names, answers, parts := moreNames, moreAnswers, parts + [part];
      failed := failed || part.Diag?;
    }
    report := Report(parts, if failed then 1 else 0);
    assert forall k | 0 <= k < |operands| ::
        FileListed(operands, names, answers, k, io.statusObservations(), io.trustedNativeFailures(), io.fs(),
                   report.parts[k]);
  }

  // The status of `name` itself, not of the target of a symbolic link.
  method LookAt(name: string, io: BenchIO.IO) returns (answer: IOResult<FileStatus>)
    modifies io.statusObservationsRegion
    ensures StatusOf(io.statusObservations(), io.trustedNativeFailures(), io.fs(), name, answer)
  {
    ghost var ordinal := io.statusCursor();
    answer := io.GetFileStatus(name, false);
    assert C.GetFileStatusSpec(
        io.statusObservations(), io.trustedNativeFailures(), ordinal, io.statusCursor(), io.fs(), name, false,
        answer.Ok?, C.ResultValue(answer, DEFAULT_FILE_STATUS), C.ResultErrno(answer));
  }

  method PartFor(operand: string, name: string, answer: IOResult<FileStatus>, counted: bool, io: BenchIO.IO)
    returns (part: Part)
    ensures part == FilePart(operand, name, answer, counted)
  {
    if operand == "" {
      return Diag("du: invalid zero-length file name\n");
    }
    match answer
    case Err(_) =>
      var quoted := io.QuoteafPath(name);
      var reason := io.GetCLocaleErrnoText(C.ResultErrno(answer));
      part := Diag(CannotText(quoted, reason));
    case Ok(status) =>
      if status.kind.DirectoryKind? {
        var quoted := io.QuoteafPath(name);
        part := Diag(CliText.NotSupportedText("du", "directory " + quoted));
      } else if counted {
        part := Out([]);
      } else {
        part := Out(Utf8.Encode(Decimal.NatText(ApparentSize(status)) + "\t" + name + "\n"));
      }
  }

  method Prepare(raw: DuCmdRaw, io: BenchIO.IO) returns (report: Report)
    modifies io.statusObservationsRegion
    ensures PreparedSpec(raw, io, report)
  {
    hide Refused, InBytes, SizeOf, Listed, CliText.NotSupportedText, ErrorLines;
    var stop, reading, inBytes := ReadSizes(raw.given);
    if stop < |raw.given| {
      assert Refused(raw.given[stop]) by { reveal Refused(); }
      return Rejected(
          ErrorLines(raw.given[..stop]) +
          SizeErrorText(reading, raw.given[stop].option, raw.given[stop].size), 1);
    }
    var errors := ErrorLines(raw.given);
    match raw.mode
    case ModeHelp => return Report([Diag(errors), Out(Utf8.Encode(HelpText))], 0);
    case ModeVersion => return Report([Diag(errors), Out(Utf8.Encode(VersionText))], 0);
    case ModeRun =>
      if errors != [] {
        return Rejected(errors + CliText.TryHelpText("du"), 1);
      }
      if !raw.apparentSize {
        return Rejected(CliText.NotSupportedText("du", "disk usage without '--bytes'"), 1);
      }
      if !inBytes {
        return Rejected(CliText.NotSupportedText("du", "a unit other than one byte"), 1);
      }
      report := ListFiles(if raw.operands == [] then ["."] else raw.operands, io);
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

  method RunCore(raw: DuCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.statusObservationsRegion, io.stdoutRegion, io.stderrRegion
    ensures PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  {
    hide PreparedSpec;
    var prepared := Prepare(raw, io);
    exit := Print(prepared, io);
    report := prepared;
  }
}
