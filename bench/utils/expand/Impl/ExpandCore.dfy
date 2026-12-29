include "../Spec/ExpandSpec.dfy"
include "../Proof/ExpandProof.dfy"

module ExpandCore {
  import BenchIO
  import C = IOContract
  import Errnos
  import opened BenchWorld
  import opened Emission
  import opened InputFiles
  import opened Sequences
  import opened ExpandProof
  import opened ExpandSchema
  import opened ExpandSpec

  // The digits that GNU quotes for a word that starts at `start` and is too large.
  method BadNumber(text: string, start: nat) returns (digits: string)
    requires start <= |text|
    ensures digits == LeadingDigits(FromFirstDigit(text[start..]))
  {
    var first := start;
    while first < |text| && !IsDigit(text[first])
      invariant start <= first <= |text|
      invariant forall i | start <= i < first :: !IsDigit(text[i])
    {
      first := first + 1;
    }
    var past := first;
    while past < |text| && IsDigit(text[past])
      invariant first <= past <= |text|
      invariant forall i | first <= i < past :: IsDigit(text[i])
    {
      past := past + 1;
    }
    FromFirstDigitSkips(text, start, first);
    LeadingDigitsRun(text, first, past);
    digits := text[first..past];
    assert FromFirstDigit(text[first..]) == text[first..];
  }

  // Reads one tab list, behind the lists whose entries are `earlier`, in one pass over it.
  method ReadTabList(text: string, before: TabSpec, ghost earlier: seq<Entry>)
    returns (messages: seq<Bytes>, tabs: TabSpec)
    requires Holds(before, earlier)
    ensures messages == TabListMessages(text, earlier)
    ensures messages == [] ==> Holds(tabs, earlier + EntriesBefore(text, |text| + 1))
  {
    hide *;
    reveal IsSeparator, IsMarker, IsDigit;
    messages, tabs := [], before;
    ghost var entries := earlier;
    var start: nat := 0;
    var marker := Listed;
    var digits := false;
    var value: nat := 0;
    assert WordStart(text, 0) == 0 && MarkerAt(text, 0) == Listed && EntriesBefore(text, 0) == [] by {
      reveal WordStart, MarkerAt, EntriesBefore;
    }
    assert !HasDigit(text[0..0]) && Value(text[0..0]) == 0 by {
      reveal HasDigit, Value;
    }
    assert earlier + [] == earlier;
    for p := 0 to |text|
      invariant start == WordStart(text, p) && marker == MarkerAt(text, p)
      invariant digits == HasDigit(text[start..p]) && value == Value(text[start..p])
      invariant entries == earlier + EntriesBefore(text, p) && Holds(tabs, entries)
      invariant Findings(text, 0, earlier) == messages + Findings(text, p, earlier)
    {
      var ch := text[p];
      Scanned(text, p);
      ghost var finding := FindingAt(text, p, earlier);
      assert Findings(text, p, earlier) ==
             (match finding
              case Fine => Findings(text, p + 1, earlier)
              case Note(message) => [message] + Findings(text, p + 1, earlier)
              case Fatal(message) => [message]) by {
        reveal Findings;
      }
      assert EndsNumber(text, p) <==> IsSeparator(ch) && digits by {
        reveal EndsNumber;
      }
      ghost var ended := if EndsNumber(text, p) then [EntryAt(text, p)] else [];
      assert EntriesBefore(text, p + 1) == EntriesBefore(text, p) + ended by {
        reveal EntriesBefore;
      }
      assert earlier + EntriesBefore(text, p + 1) == entries + ended;
      ghost var found := messages;
      if IsSeparator(ch) {
        var repeated := digits &&
                        ((marker.Extend? && tabs.extend != 0) || (marker.Increment? && tabs.increment != 0));
        assert repeated <==> Repeats(text, p, earlier) by {
          reveal Repeats, Holds;
        }
        assert finding == if repeated then Fatal(RepeatMessage(marker)) else Fine by {
          reveal FindingAt;
        }
        if repeated {
          messages := messages + [RepeatMessage(marker)];
          assert messages == TabListMessages(text, earlier) by {
            reveal TabListMessages;
          }
          return;
        }
        if digits {
          var entry := Entry(marker, value);
          assert ended == [entry] by {
            reveal EntryAt;
          }
          assert !entry.marker.Listed? ==> !Gave(entries, entry.marker) by {
            reveal Holds;
          }
          AddedHolds(tabs, entries, entry);
          tabs, entries := Added(tabs, entry), entries + [entry];
        }
        start, digits, value := p + 1, false, 0;
      } else if IsMarker(ch) {
        if digits {
          var message := Quote([ch]) + " specifier not at start of number: " + Quote(text[p..]);
          assert finding == Note(message) by {
            reveal FindingAt;
          }
          messages := messages + [message];
        } else {
          assert finding == Fine by {
            reveal FindingAt;
          }
        }
        marker := if ch == '/' then Extend else Increment;
      } else if IsDigit(ch) {
        var next := value * 10 + (ch as int - '0' as int);
        if value <= MaxTab < next {
          var bad := BadNumber(text, start);
          var message := "tab stop is too large " + Quote(bad);
          assert finding == Note(message) by {
            reveal FindingAt;
          }
          messages := messages + [message];
        } else {
          assert finding == Fine by {
            reveal FindingAt;
          }
        }
        digits, value := true, next;
      } else {
        var message := "tab size contains invalid character(s): " + Quote(text[p..]);
        assert finding == Fatal(message) by {
          reveal FindingAt;
        }
        messages := messages + [message];
        assert messages == TabListMessages(text, earlier) by {
          reveal TabListMessages;
        }
        return;
      }
      assert messages + Findings(text, p + 1, earlier) == found + Findings(text, p, earlier);
    }
    assert Findings(text, |text|, earlier) == [] by {
      reveal Findings;
    }
    assert EndsNumber(text, |text|) <==> digits by {
      reveal EndsNumber;
    }
    var repeated := digits &&
                    ((marker.Extend? && tabs.extend != 0) || (marker.Increment? && tabs.increment != 0));
    assert repeated <==> Repeats(text, |text|, earlier) by {
      reveal Repeats, Holds;
    }
    assert TabListMessages(text, earlier) ==
           if messages == [] && repeated then [RepeatMessage(marker)] else messages by {
      reveal TabListMessages;
    }
    ghost var ended := if EndsNumber(text, |text|) then [EntryAt(text, |text|)] else [];
    assert EntriesBefore(text, |text| + 1) == EntriesBefore(text, |text|) + ended by {
      reveal EntriesBefore;
    }
    assert earlier + EntriesBefore(text, |text| + 1) == entries + ended;
    if messages == [] && repeated {
      messages := [RepeatMessage(marker)];
    } else if messages == [] && digits {
      var entry := Entry(marker, value);
      assert ended == [entry] by {
        reveal EntryAt;
      }
      assert !entry.marker.Listed? ==> !Gave(entries, entry.marker) by {
        reveal Holds;
      }
      AddedHolds(tabs, entries, entry);
      tabs, entries := Added(tabs, entry), entries + [entry];
    } else if messages == [] {
      assert ended == [];
      assert entries + ended == entries;
    }
  }

  // Reads the tab lists in order and ends at the first one that GNU refuses.
  method ReadTabLists(lists: seq<string>) returns (messages: seq<Bytes>, tabs: TabSpec)
    ensures messages == [] ==> !Refuses(lists) && tabs == StopsOf(ListEntries(lists))
    ensures messages != [] ==> exists i: nat :: FirstRefused(lists, i) && messages == ListMessages(lists, i)
    ensures messages != [] ==> Refuses(lists)
  {
    hide *;
    messages, tabs := [], TabSpec([], 0, 0);
    assert Holds(tabs, ListEntries(lists[..0])) by {
      reveal Holds, StopsOf, ListedStops, LastValue, Gave, ListEntries, Concat;
    }
    for i := 0 to |lists|
      invariant messages == [] && Holds(tabs, ListEntries(lists[..i]))
      invariant forall j: nat | j < i :: ListMessages(lists, j) == []
    {
      ghost var earlier := ListEntries(lists[..i]);
      messages, tabs := ReadTabList(lists[i], tabs, earlier);
      assert messages == ListMessages(lists, i) by {
        reveal ListMessages;
      }
      if messages != [] {
        assert FirstRefused(lists, i) by {
          reveal FirstRefused;
        }
        assert Refuses(lists) by {
          reveal Refuses;
        }
        return;
      }
      ListEntriesNext(lists, i);
    }
    assert lists[..|lists|] == lists;
    assert !Refuses(lists) by {
      reveal Refuses;
    }
    assert tabs == StopsOf(ListEntries(lists)) by {
      reveal Holds;
    }
  }

  // Converts one input. `column` and `converting` describe the line that is open before it.
  method ExpandData(conversion: Conversion, data: Bytes, ghost before: Bytes, column: nat, converting: bool)
    returns (output: Bytes, nextColumn: nat, nextConverting: bool)
    requires column == Column(conversion.tabs, OpenLine(before))
    requires converting == Converts(conversion.initialOnly, OpenLine(before))
    ensures output == Expanded(conversion, data, before)
    ensures nextColumn == Column(conversion.tabs, OpenLine(before + data))
    ensures nextConverting == Converts(conversion.initialOnly, OpenLine(before + data))
  {
    hide *;
    output, nextColumn, nextConverting := [], column, converting;
    assert before + data[..0] == before;
    assert Expanded(conversion, data[..0], before) == [] by {
      reveal Expanded;
    }
    for i := 0 to |data|
      invariant output == Expanded(conversion, data[..i], before)
      invariant nextColumn == Column(conversion.tabs, OpenLine(before + data[..i]))
      invariant nextConverting == Converts(conversion.initialOnly, OpenLine(before + data[..i]))
    {
      ExpandedNext(conversion, data, before, i);
      var byte := data[i];
      var written := [byte];
      if byte == '\t' && nextConverting {
        written := Spaces(NextStop(conversion.tabs, nextColumn) - nextColumn);
      }
      assert written == Written(conversion, byte, before + data[..i]) by {
        reveal Written;
      }
      output := output + written;
      if byte == '\n' {
        nextColumn := 0;
        nextConverting := true;
        assert Converts(conversion.initialOnly, []) by {
          reveal Converts;
        }
      } else {
        nextColumn := NextColumn(conversion.tabs, nextColumn, byte);
        nextConverting := nextConverting && (!conversion.initialOnly || IsBlank(byte));
      }
    }
    assert data[..|data|] == data;
  }

  method ReadInputs(inputs: seq<Input>, io: BenchIO.IO) returns (results: seq<IOResult<Bytes>>)
    modifies io.stdinRegion
    ensures InputsRead(inputs, io.fs(), io.trustedStreams(), old(io.stdin()), io.stdin(), results)
  {
    results := [];
    ghost var states := [io.stdin()];
    for i := 0 to |inputs|
      invariant |results| == i && |states| == i + 1
      invariant states[0] == old(io.stdin()) && states[i] == io.stdin()
      invariant forall j: nat | j < i ::
          InputRead(inputs[j], io.fs(), io.trustedStreams(), states[j], states[j + 1], results[j])
    {
      var result;
      match inputs[i] {
        case Stdin => result := io.ReadStdin();
        case File(path) => result := io.ReadFile(path);
      }
      results := results + [result];
      states := states + [io.stdin()];
    }
  }

  method Render(
    conversion: Conversion, inputs: seq<Input>, results: seq<IOResult<Bytes>>, closing: seq<Part>, io: BenchIO.IO
  ) returns (report: Report)
    requires |results| == |inputs|
    ensures RunReport(conversion, inputs, results, closing, report)
  {
    hide *;
    var writes: seq<seq<Part>> := [];
    ghost var before: Bytes := [];
    var column, converting := 0, true;
    var failed := false;
    assert column == Column(conversion.tabs, OpenLine(before)) &&
           converting == Converts(conversion.initialOnly, OpenLine(before)) by {
      reveal Column, Converts, OpenLine;
    }
    assert |Texts(results)| == |results| && Concat(Texts(results)[..0]) == before by {
      reveal Texts, Concat;
    }
    for i := 0 to |inputs|
      invariant |writes| == i && |Texts(results)| == |results|
      invariant before == Concat(Texts(results)[..i])
      invariant column == Column(conversion.tabs, OpenLine(before))
      invariant converting == Converts(conversion.initialOnly, OpenLine(before))
      invariant failed <==> exists j: nat | j < i :: results[j].Err?
      invariant forall j: nat | j < i ::
          writes[j] == InputWrites(conversion, inputs[j], results[j], Concat(Texts(results)[..j]))
    {
      var data := C.ReadResultData(results[i]);
      var output, nextColumn, nextConverting := ExpandData(conversion, data, before, column, converting);
      var diagnostic: Bytes := [];
      if results[i].Err? {
        failed := true;
        var reason := io.GetCLocaleErrnoText(C.IOErrorErrno(results[i].e));
        diagnostic := ReadErrorText(inputs[i], reason);
      }
      var write := [Out(output), Diag(diagnostic)];
      assert write == InputWrites(conversion, inputs[i], results[i], before) by {
        reveal InputWrites, ErrorReason;
      }
      assert Concat(Texts(results)[..i + 1]) == before + data by {
        reveal Concat, Texts;
        assert Texts(results)[..i + 1][..i] == Texts(results)[..i];
      }
      writes := writes + [write];
      before, column, converting := before + data, nextColumn, nextConverting;
    }
    report := Report(Concat(writes) + closing, if closing != [] || failed then 1 else 0);
    assert RunReport(conversion, inputs, results, closing, report) by {
      reveal RunReport;
    }
  }

  // Reads the inputs and builds everything that the run prints.
  method Prepare(raw: ExpandCmdRaw, io: BenchIO.IO) returns (report: Report)
    modifies io.stdinRegion
    ensures PreparedSpec(raw, io, report)
  {
    hide HelpText, VersionText, RunReport, Refuses, FirstRefused, ListMessages, ListEntries, StopsOf, TabsError;
    var messages, tabs := ReadTabLists(raw.tabLists);
    if messages != [] {
      return Rejected(ErrorLines(messages), 1);
    }
    match raw.mode {
      case ModeHelp => return Printed(HelpText(), 0);
      case ModeVersion => return Printed(VersionText(), 0);
      case ModeRun =>
    }
    var error := TabsError(tabs);
    if error != [] {
      return Rejected(ErrorLines([error]), 1);
    }
    var inputs := InputsOf(raw.operands);
    var stdinFile := io.GetStandardFile(StandardInput);
    var closing: seq<Part> := [];
    if Stdin in inputs && stdinFile.Err? && C.IOErrorErrno(stdinFile.e) == Errnos.EBADF {
      var reason := io.GetCLocaleErrnoText(Errnos.EBADF);
      closing := [Diag(CloseInputText(reason))];
    }
    assert closing == ClosingWrites(inputs, stdinFile);
    var results := ReadInputs(inputs, io);
    report := Render(Conversion(tabs, raw.initialOnly), inputs, results, closing, io);
  }

  method Print(report: Report, io: BenchIO.IO) returns (exit: int)
    modifies io.stdoutRegion, io.stderrRegion
    ensures Emitted(io, report, OnWriteError, exit)
  {
    var output := Output(report.parts);
    var committed: nat, outErr := 0, 0;
    var reason := "";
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
                         ErrorOutput(report.parts, OnWriteError, committed, outErr, C.CLocaleErrnoTextResult(outErr)),
                         errCommitted, errErr);
  }

  method RunCore(raw: ExpandCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.stdinRegion, io.stdoutRegion, io.stderrRegion
    ensures PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  {
    var prepared := Prepare(raw, io);
    exit := Print(prepared, io);
    report := prepared;
  }
}
