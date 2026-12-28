include "../../../core/CliTypes.dfy"
include "../../../core/Sequences.dfy"
include "../../../core/StringEscaping.dfy"
include "../../../core/Utf8.dfy"

module ExpandSchema {
  import StringEscaping
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened CliTypes
  import opened Sequences

  // A number of a tab list stands alone, after "/" or after "+".
  datatype Marker = Listed | Extend | Increment
  datatype Entry = Entry(marker: Marker, value: nat)

  // The listed tab stops and the sizes given by "/N" and "+N", 0 if there is none.
  datatype TabSpec = TabSpec(stops: seq<nat>, extend: nat, increment: nat)

  // `whileReading`: GNU reports the diagnostics while it reads the options, not after them.
  datatype ExpandMode = ModeRun | ModeHelp | ModeVersion | ModeBadTabs(diagnostics: Bytes, whileReading: bool)

  datatype ExpandCmdRaw = ExpandCmdRaw(mode: ExpandMode, initialOnly: bool, tabs: TabSpec, operands: seq<string>)

  // Commas and blanks cut a tab list into words.
  predicate IsSeparator(ch: char)
  {
    ch == ',' || ch == ' ' || ch == '\t'
  }

  predicate IsMarker(ch: char)
  {
    ch == '/' || ch == '+'
  }

  predicate IsDigit(ch: char)
  {
    '0' <= ch <= '9'
  }

  predicate HasDigit(text: string)
  {
    exists i | 0 <= i < |text| :: IsDigit(text[i])
  }

  // The number that the digits of `text` spell. GNU reads past a misplaced "/" or "+".
  function Value(text: string): nat
  {
    if text == "" then 0
    else
      var last := text[|text| - 1];
      var rest := Value(text[..|text| - 1]);
      if IsDigit(last) then rest * 10 + (last as int - '0' as int) else rest
  }

  // Where the word that holds position `p` starts.
  function WordStart(text: string, p: nat): (start: nat)
    requires p <= |text|
    ensures start <= p
  {
    if p == 0 || IsSeparator(text[p - 1]) then p else WordStart(text, p - 1)
  }

  // The last "/" or "+" before position `p` holds for a number that ends there.
  function MarkerAt(text: string, p: nat): Marker
    requires p <= |text|
  {
    if p == 0 then Listed
    else if text[p - 1] == '/' then Extend
    else if text[p - 1] == '+' then Increment
    else MarkerAt(text, p - 1)
  }

  predicate EndsNumber(text: string, end: nat)
    requires end <= |text|
  {
    (end == |text| || IsSeparator(text[end])) && HasDigit(text[WordStart(text, end)..end])
  }

  function EntryAt(text: string, end: nat): Entry
    requires end <= |text|
  {
    Entry(MarkerAt(text, end), Value(text[WordStart(text, end)..end]))
  }

  // The entries of the words that end before position `p`.
  function EntriesBefore(text: string, p: nat): seq<Entry>
    requires p <= |text| + 1
  {
    if p == 0 then []
    else EntriesBefore(text, p - 1) + (if EndsNumber(text, p - 1) then [EntryAt(text, p - 1)] else [])
  }

  // GNU refuses a second "/N" or "+N" unless every one before it was 0.
  predicate Repeats(entry: Entry, earlier: seq<Entry>)
  {
    !entry.marker.Listed? && exists other | other in earlier :: other.marker == entry.marker && other.value != 0
  }

  // INTMAX_MAX, the largest tab stop.
  const MaxTab: nat := 9223372036854775807

  function Quote(text: string): Bytes
  {
    StringEscaping.SpecLocaleQuoteBytes(Utf8.Encode(text))
  }

  function RepeatMessage(marker: Marker): Bytes
  {
    Quote(if marker.Extend? then "/" else "+") + " specifier only allowed with the last value"
  }

  function LeadingDigits(text: string): string
  {
    if text != "" && IsDigit(text[0]) then [text[0]] + LeadingDigits(text[1..]) else ""
  }

  function FromFirstDigit(text: string): string
  {
    if text != "" && !IsDigit(text[0]) then FromFirstDigit(text[1..]) else text
  }

  // What is wrong at one position of a tab list. After a `Fatal` finding GNU reads no further.
  datatype Finding = Fine | Note(message: Bytes) | Fatal(message: Bytes)

  // `earlier` are the entries of the tab lists before this one.
  function FindingAt(text: string, p: nat, earlier: seq<Entry>): Finding
    requires p < |text|
  {
    var start := WordStart(text, p);
    var word := text[start..p];
    var ch := text[p];
    if IsSeparator(ch) then
      if EndsNumber(text, p) && Repeats(EntryAt(text, p), earlier + EntriesBefore(text, p))
      then Fatal(RepeatMessage(MarkerAt(text, p)))
      else Fine
    else if IsMarker(ch) then
      if HasDigit(word) then Note(Quote([ch]) + " specifier not at start of number: " + Quote(text[p..])) else Fine
    else if IsDigit(ch) then
      if Value(word) <= MaxTab < Value(word + [ch])
      then Note("tab stop is too large " + Quote(LeadingDigits(FromFirstDigit(text[start..]))))
      else Fine
    else Fatal("tab size contains invalid character(s): " + Quote(text[p..]))
  }

  // The messages from position `p` on.
  function Findings(text: string, p: nat, earlier: seq<Entry>): seq<Bytes>
    requires p <= |text|
    decreases |text| - p
  {
    if p == |text| then []
    else
      match FindingAt(text, p, earlier)
      case Fine => Findings(text, p + 1, earlier)
      case Note(message) => [message] + Findings(text, p + 1, earlier)
      case Fatal(message) => [message]
  }

  // Every message about one tab list. GNU adds the last number only if nothing was wrong before.
  function TabListMessages(text: string, earlier: seq<Entry>): seq<Bytes>
  {
    var found := Findings(text, 0, earlier);
    if found == [] && EndsNumber(text, |text|) && Repeats(EntryAt(text, |text|), earlier + EntriesBefore(text, |text|))
    then [RepeatMessage(MarkerAt(text, |text|))]
    else found
  }

  function ListedStops(entries: seq<Entry>): seq<nat>
  {
    if entries == [] then []
    else
      var last := entries[|entries| - 1];
      ListedStops(entries[..|entries| - 1]) + (if last.marker.Listed? then [last.value] else [])
  }

  // The value of the last entry with `marker`, 0 if there is none.
  function LastValue(entries: seq<Entry>, marker: Marker): nat
  {
    if entries == [] then 0
    else if entries[|entries| - 1].marker == marker then entries[|entries| - 1].value
    else LastValue(entries[..|entries| - 1], marker)
  }

  // The first stop that is 0 or not above the one before it.
  function StopsError(stops: seq<nat>, previous: nat): Bytes
  {
    if stops == [] then []
    else if stops[0] == 0 then "tab size cannot be 0"
    else if stops[0] <= previous then "tab sizes must be ascending"
    else StopsError(stops[1..], stops[0])
  }

  // What GNU checks after the options.
  function TabsError(tabs: TabSpec): Bytes
  {
    var error := StopsError(tabs.stops, 0);
    if error != [] then error
    else if tabs.extend != 0 && tabs.increment != 0 then "'/' specifier is mutually exclusive with '+'"
    else []
  }

  function ErrorLine(message: Bytes): Bytes
  {
    "expand: " + message + "\n"
  }

  function ErrorLines(messages: seq<Bytes>): Bytes
  {
    var lines: seq<Bytes> := seq(|messages|, i requires 0 <= i < |messages| => ErrorLine(messages[i]));
    Concat(lines)
  }

  // The long options in the order of GNU's `longopts`, then the historical form such as -4 or -3,7.
  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([
                          OptionDecl("expand.tabs", ['t'], ["tabs"], ReqArg),
                          OptionDecl("expand.initial", ['i'], ["initial"], NoArg),
                          OptionDecl("expand.help", [], ["help"], NoArg, Exits),
                          OptionDecl("expand.version", [], ["version"], NoArg, Exits),
                          OptionDecl("expand.digits", "0123456789", [], OptArg)
                        ]);
  }

  // The tab list of an option: the value of -t, or the digit of the historical form with what follows it.
  function TabText(option: OptOccurrence): string
  {
    var value := if option.value.Some? then option.value.value else "";
    if option.key == "expand.digits" && option.src.Short? then [option.src.ch] + value else value
  }

  // The reader stops at the first tab list that GNU refuses and at the first --help or --version.
  method Decode(parsed: ParsedArgs) returns (raw: ExpandCmdRaw)
  {
    raw := ExpandCmdRaw(ModeRun, false, TabSpec([], 0, 0), parsed.positionals);
    var entries: seq<Entry> := [];
    for i := 0 to |parsed.options|
    {
      var option := parsed.options[i];
      match option.key
      case "expand.help" => return raw.(mode := ModeHelp);
      case "expand.version" => return raw.(mode := ModeVersion);
      case "expand.initial" => raw := raw.(initialOnly := true);
      case _ =>
        var text := TabText(option);
        var messages := TabListMessages(text, entries);
        if messages != [] {
          return raw.(mode := ModeBadTabs(ErrorLines(messages), true));
        }
        entries := entries + EntriesBefore(text, |text| + 1);
    }
    var tabs := TabSpec(ListedStops(entries), LastValue(entries, Extend), LastValue(entries, Increment));
    var error := TabsError(tabs);
    if error != [] {
      return raw.(mode := ModeBadTabs(ErrorLines([error]), false));
    }
    raw := raw.(tabs := tabs);
  }
}
