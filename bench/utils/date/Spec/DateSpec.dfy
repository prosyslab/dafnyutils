include "../../../core/CliText.dfy"
include "../../../core/Emission.dfy"
include "DateSchema.dfy"
include "DateModel.dfy"

module DateSpec {
  import BenchIO
  import C = IOContract
  import CliText
  import Quote = StringEscaping
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened Emission
  import opened DateSchema
  import M = DateModel

  const HelpText: string := @"Usage: date [OPTION]... [+FORMAT]
  or:  date [OPTION]... MMDDhhmm[[CC]YY][.ss]
Display date and time in the given FORMAT.
With -s, or with MMDDhhmm[[CC]YY][.ss], set the date and time first.

Mandatory arguments to long options are mandatory for short options too.
  -d, --date=STRING
         display time described by STRING, not 'now'
      --debug
         annotate the parsed date,
         and warn about questionable usage to standard error
  -f, --file=DATEFILE
         like --date; once for each line of DATEFILE;
         if DATEFILE is -, read names from standard input
  -I[FMT], --iso-8601[=FMT]
         output date/time in ISO 8601 format.
         FMT='date' (default), 'hours', 'minutes', 'seconds', or 'ns'
         for date and time to the indicated precision.
         Example: 2006-08-14T02:34:56-06:00
      --resolution
         output the available resolution of timestamps.
         Example: 0.000000001
  -R, --rfc-email
         output date and time in RFC 5322 format.
         Example: Mon, 14 Aug 2006 02:34:56 +0000
      --rfc-3339=FMT
         output date/time in RFC 3339 format.
         FMT='date', 'seconds', or 'ns'
         for date and time to the indicated precision.
         Example: 2006-08-14 02:34:56-06:00
  -r, --reference=FILE
         display the last modification time of FILE
  -s, --set=STRING
         set time described by STRING
  -u, --utc, --universal
         print or set Coordinated Universal Time (UTC)
      --help
         display this help and exit
      --version
         output version information and exit

All options that specify the date to display are mutually exclusive.
I.e.: --date, --file, --reference, --resolution.

FORMAT controls the output.  Interpreted sequences are:

  %%   a literal %
  %a   locale's abbreviated weekday name (e.g., Sun)
  %A   locale's full weekday name (e.g., Sunday)
  %b   locale's abbreviated month name (e.g., Jan)
  %B   locale's full month name (e.g., January)
  %c   locale's date and time (e.g., Thu Mar  3 23:05:25 2005)
  %C   century; like %Y, except omit last two digits (e.g., 20)
  %d   day of month (e.g., 01)
  %D   date (ambiguous); same as %m/%d/%y
  %e   day of month, space padded; same as %_d
  %F   full date; like %+4Y-%m-%d
  %g   last two digits of year of ISO week number (ambiguous; 00-99); see %G
  %G   year of ISO week number; normally useful only with %V
  %h   same as %b
  %H   hour (00..23)
  %I   hour (01..12)
  %j   day of year (001..366)
  %k   hour, space padded ( 0..23); same as %_H
  %l   hour, space padded ( 1..12); same as %_I
  %m   month (01..12)
  %M   minute (00..59)
  %n   a newline
  %N   nanoseconds (000000000..999999999)
  %p   locale's equivalent of either AM or PM; blank if not known
  %P   like %p, but lower case
  %q   quarter of year (1..4)
  %r   locale's 12-hour clock time (e.g., 11:11:04 PM)
  %R   24-hour hour and minute; same as %H:%M
  %s   seconds since the Epoch (1970-01-01 00:00 UTC)
  %S   second (00..60)
  %t   a tab
  %T   time; same as %H:%M:%S
  %u   day of week (1..7); 1 is Monday
  %U   week number of year, with Sunday as first day of week (00..53)
  %V   ISO week number, with Monday as first day of week (01..53)
  %w   day of week (0..6); 0 is Sunday
  %W   week number of year, with Monday as first day of week (00..53)
  %x   locale's date (can be ambiguous; e.g., 12/31/99)
  %X   locale's time representation (e.g., 23:13:48)
  %y   last two digits of year (ambiguous; 00..99)
  %Y   year
  %z   +hhmm numeric time zone (e.g., -0400)
  %:z  +hh:mm numeric time zone (e.g., -04:00)
  %::z  +hh:mm:ss numeric time zone (e.g., -04:00:00)
  %:::z  numeric time zone with : to necessary precision (e.g., -04, +05:30)
  %Z   alphabetic time zone abbreviation (e.g., EDT)

By default, date pads numeric fields with zeroes.
The following optional flags may follow '%':

  -  (hyphen) do not pad the field
  _  (underscore) pad with spaces
  0  (zero) pad with zeros
  +  pad with zeros, and put '+' before future years with >4 digits
  ^  use upper case if possible
  #  use opposite case if possible

After any flags comes an optional field width, as a decimal number;
then an optional modifier, which is either
E to use the locale's alternate representations if available, or
O to use the locale's alternate numeric symbols if available.

Examples:
Convert seconds since the Epoch (1970-01-01 UTC) to a date
  $ date --date='@2147483647'

Show the time on the west coast of the US (use tzselect(1) to find TZ)
  $ TZ='America/Los_Angeles' date

Show the local time for 9AM next Friday on the west coast of the US
  $ date --date='TZ=""America/Los_Angeles"" 09:00 next Fri'

Report bugs to: bug-coreutils@gnu.org
GNU coreutils home page: <https://www.gnu.org/software/coreutils/>
General help using GNU software: <https://www.gnu.org/gethelp/>
Report any translation bugs to <https://translationproject.org/team/>
Full documentation <https://www.gnu.org/software/coreutils/date>
or available locally via: info '(coreutils) date invocation'
"

  const VersionText: string := @"date (GNU coreutils) 9.10.13-2cf49
Copyright (C) 2026 Free Software Foundation, Inc.
License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.
This is free software: you are free to change and redistribute it.
There is NO WARRANTY, to the extent permitted by law.

Written by David MacKenzie.
"

  const OnWriteError := OutputFailure("date: write error", 1, AtExit)

  datatype Precision = Hours | Minutes | Days | Seconds | Nanoseconds

  // The arguments of --iso-8601 and of --rfc-3339, in the order in which GNU lists them.
  const IsoWords: seq<(string, Precision)> := [
    ("hours", Hours), ("minutes", Minutes), ("date", Days), ("seconds", Seconds), ("ns", Nanoseconds)]
  const Rfc3339Words: seq<(string, Precision)> := [("date", Days), ("seconds", Seconds), ("ns", Nanoseconds)]

  predicate Accepted(shortcut: Shortcut)
  {
    match shortcut
    case Iso(word) => word.None? || CliText.MatchWord(word.value, IsoWords).WordMatched?
    case Rfc3339(word) => CliText.MatchWord(word, Rfc3339Words).WordMatched?
    case Email => true
  }

  // GNU judges each argument when it reads it, so the first refused one ends the run.
  predicate FirstRefused(shortcuts: seq<Shortcut>, i: nat)
  {
    i < |shortcuts| && !Accepted(shortcuts[i]) && forall j: nat | j < i :: Accepted(shortcuts[j])
  }

  function RefusalText(shortcut: Shortcut): Bytes
    requires !Accepted(shortcut)
  {
    match shortcut
    case Iso(word) => CliText.InvalidWordText("date", "--iso-8601", word.value, IsoWords)
    case Rfc3339(word) => CliText.InvalidWordText("date", "--rfc-3339", word, Rfc3339Words)
  }

  function ShortcutFormat(shortcut: Shortcut): string
    requires Accepted(shortcut)
  {
    match shortcut
    case Email => "%a, %d %b %Y %H:%M:%S %z"
    case Iso(word) =>
      (match if word.None? then Days else CliText.MatchWord(word.value, IsoWords).meaning
       case Hours => "%Y-%m-%dT%H%:z"
       case Minutes => "%Y-%m-%dT%H:%M%:z"
       case Days => "%Y-%m-%d"
       case Seconds => "%Y-%m-%dT%H:%M:%S%:z"
       case Nanoseconds => "%Y-%m-%dT%H:%M:%S,%N%:z")
    case Rfc3339(word) =>
      (match CliText.MatchWord(word, Rfc3339Words).meaning
       case Days => "%Y-%m-%d"
       case Seconds => "%Y-%m-%d %H:%M:%S%:z"
       case _ => "%Y-%m-%d %H:%M:%S.%N%:z")
  }

  predicate HasFormatOperand(operands: seq<string>)
  {
    |operands| == 1 && operands[0] != "" && operands[0][0] == '+'
  }

  // The +FORMAT operand, else that of the last -I, -R or --rfc-3339, else the default of the C locale.
  function OutputFormat(raw: DateCmdRaw): string
    requires forall shortcut | shortcut in raw.shortcuts :: Accepted(shortcut)
  {
    if HasFormatOperand(raw.operands) then raw.operands[0][1..]
    else if raw.shortcuts != [] then ShortcutFormat(raw.shortcuts[|raw.shortcuts| - 1])
    else "%a %b %e %H:%M:%S %Z %Y"
  }

  predicate IsDigits(text: string)
  {
    forall i | 0 <= i < |text| :: '0' <= text[i] <= '9'
  }

  // The value of the two digits of `text` at `at`.
  function Pair(text: string, at: nat): int
    requires at + 2 <= |text|
  {
    (text[at] as int - '0' as int) * 10 + (text[at + 1] as int - '0' as int)
  }

  // MMDDhhmm[[CC]YY][.ss], the operand with which GNU sets the clock.
  predicate ClockOperand(text: string)
  {
    var dotted := |text| >= 3 && text[|text| - 3] == '.';
    var time := if dotted then text[..|text| - 3] else text;
    (|time| == 8 || |time| == 10 || |time| == 12) && IsDigits(time) &&
    1 <= Pair(time, 0) <= 12 && 1 <= Pair(time, 2) <= 31 && Pair(time, 4) <= 23 && Pair(time, 6) <= 59 &&
    (dotted ==> IsDigits(text[|text| - 2..]) && Pair(text[|text| - 2..], 0) <= 60)
  }

  function UsageText(line: Bytes): Bytes
  {
    "date: " + line + "\n" + CliText.TryHelpText("date")
  }

  function InvalidDateText(quoted: Bytes): Bytes
  {
    "date: invalid date " + quoted + "\n"
  }

  // An operand without '+' is an error beside -d or -r. Alone it sets the clock, which the benchmark leaves out.
  function OperandText(raw: DateCmdRaw, quoted: Bytes): Bytes
    requires |raw.operands| == 1
  {
    if raw.date.Some? || raw.reference.Some? then
      UsageText("the argument " + quoted + " lacks a leading '+';\n" +
                "when using an option to specify date(s), any non-option\n" +
                "argument must be a format string beginning with '+'")
    else if ClockOperand(raw.operands[0]) then CliText.NotSupportedText("date", "setting the clock")
    else InvalidDateText(quoted)
  }

  // A '%' that starts a directive is followed by a character of `characters`.
  predicate HasDirective(format: string, characters: set<char>)
    decreases |format|
  {
    |format| >= 2 &&
    if format[0] != '%' then HasDirective(format[1..], characters)
    else format[1] in characters || HasDirective(format[2..], characters)
  }

  // What stands behind the '%' of a directive with a flag, a width or a modifier.
  const ModifierStarts: set<char> :=
    {'_', '-', '+', '0', '^', '#', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'E', 'O'}

  // What the system answers during the run.
  datatype Calls = Calls(
    statusTimes: StatusTimeObservations,
    failures: NativeFailureRequest -> int,
    parses: map<TimeParseRequest, ParsedTimeResult>,
    now: int
  )

  // A time in seconds since the epoch, with nanoseconds.
  datatype Instant = Instant(sec: int, nsec: int)

  // The result of the search for the time to show.
  datatype Source = Found(instant: Instant) | Failed(diagnostic: Bytes)

  function ReferenceText(path: string, reason: string): Bytes
  {
    "date: " + Quote.SpecQuoteFBytes(Utf8.Encode(path)) + ": " + Utf8.Encode(reason) + "\n"
  }

  // The time is the modification time of -r's file, or what the native parser makes of the -d text and the
  // clock, or else the clock, which has no nanoseconds here. Which texts the parser accepts, and what time they
  // name, is an observation and not stated here.
  ghost predicate SourceOf(raw: DateCmdRaw, calls: Calls, fs: FileSystem, source: Source)
  {
    if raw.reference.Some? then
      var path := raw.reference.value;
      exists status: IOResult<FileTimeStatus> ::
        C.FileTimesResultFields(calls.statusTimes, calls.failures, fs, path, true, status) &&
        match status
        case Err(error) => source == Failed(ReferenceText(path, ErrorReason(error)))
        case Ok(file) => source == Found(Instant(file.mtimeSec, file.mtimeNsec))
    else if raw.date.Some? then
      var reading := C.TrustedTimeParseResultFields(calls.parses, DateParseRequest(raw.date.value, calls.now, 0));
      source == if reading.ok then Found(Instant(reading.sec, reading.nsec))
      else Failed(InvalidDateText(C.QuoteArgumentResult(Utf8.Encode(raw.date.value))))
    else source == Found(Instant(calls.now, 0))
  }

  // One printed piece of a directive: a number of a fixed width, or a text.
  datatype Atom = Numeric(value: int, width: nat, pad: char) | Text(text: string)

  function Weekday(seconds: int): int
  {
    (seconds / 86400 + 4) % 7
  }

  // The day of the year, from 1.
  function Ordinal(seconds: int, year: int): int
  {
    seconds / 86400 + 719468 - M.MarchYearStart(year - 1) - 305
  }

  // The Thursday of the week, whose year and day give the ISO 8601 week.
  function IsoThursday(seconds: int): int
  {
    seconds + (3 - (seconds / 86400 + 3) % 7) * 86400
  }

  function MonthName(month: int, full: bool): string
  {
    var abbreviated := map[1 := "Jan", 2 := "Feb", 3 := "Mar", 4 := "Apr", 5 := "May", 6 := "Jun",
                           7 := "Jul", 8 := "Aug", 9 := "Sep", 10 := "Oct", 11 := "Nov", 12 := "Dec"];
    var names := map[1 := "January", 2 := "February", 3 := "March", 4 := "April", 5 := "May", 6 := "June",
                     7 := "July", 8 := "August", 9 := "September", 10 := "October", 11 := "November",
                     12 := "December"];
    if month in names then (if full then names[month] else abbreviated[month]) else ""
  }

  function WeekdayName(weekday: int, full: bool): string
  {
    var short := map[0 := "Sun", 1 := "Mon", 2 := "Tue", 3 := "Wed", 4 := "Thu", 5 := "Fri", 6 := "Sat"];
    var names := map[0 := "Sunday", 1 := "Monday", 2 := "Tuesday", 3 := "Wednesday", 4 := "Thursday",
                     5 := "Friday", 6 := "Saturday"];
    if weekday in names then (if full then names[weekday] else short[weekday]) else ""
  }

  // %g. GNU adds the step to the next ISO year to the remainder of the calendar year, so the last days of a
  // negative century year print 01 and not 99.
  function IsoShortYear(year: int, isoYear: int): int
  {
    if year < 0 && year % 100 == 0 && isoYear == year + 1 then 1
    else (if isoYear < 0 then -isoYear else isoYear) % 100
  }

  // The year that the C library prints for %c, whose 32-bit signed arithmetic overflows.
  function LibraryYear(year: int): int
  {
    if year < 0x8000_0000 then year else year - 0x1_0000_0000
  }

  // The directive %`code` in UTC and the C locale. An unknown directive prints itself.
  function Meaning(code: char, seconds: int, nanos: int, civil: M.Civil, iso: M.Civil): seq<Atom>
  {
    var y := Numeric(civil.year, 4, '0');
    var m := Numeric(civil.month, 2, '0');
    var d := Numeric(civil.day, 2, '0');
    var h := Numeric(civil.hour, 2, '0');
    var minute := Numeric(civil.minute, 2, '0');
    var second := Numeric(civil.second, 2, '0');
    var month := Text(MonthName(civil.month, false));
    var weekday := Text(WeekdayName(Weekday(seconds), false));
    var hour12 := Numeric((civil.hour + 11) % 12 + 1, 2, '0');
    var ampm := Text(if civil.hour < 12 then "AM" else "PM");
    var shortYear := Numeric((if civil.year < 0 then -civil.year else civil.year) % 100, 2, '0');
    var colon := Text(":");
    var slash := Text("/");
    var dash := Text("-");
    var space := Text(" ");
    match code
    case '%' => [Text("%")]
    case 'Y' => [y]
    case 'm' => [m]
    case 'd' => [d]
    case 'H' => [h]
    case 'M' => [minute]
    case 'S' => [second]
    case 's' => [Numeric(seconds, 1, '0')]
    case 'N' => [Numeric(nanos, 9, '0')]
    case 'a' => [weekday]
    case 'A' => [Text(WeekdayName(Weekday(seconds), true))]
    case 'b' => [month]
    case 'h' => [month]
    case 'B' => [Text(MonthName(civil.month, true))]
    case 'C' =>
      if civil.year < 0 then [Text("-"), Numeric((-civil.year) / 100, 1, '0')]
      else [Numeric(civil.year / 100, 2, '0')]
    case 'y' => [shortYear]
    case 'e' => [Numeric(civil.day, 2, ' ')]
    case 'k' => [Numeric(civil.hour, 2, ' ')]
    case 'l' => [Numeric((civil.hour + 11) % 12 + 1, 2, ' ')]
    case 'I' => [hour12]
    case 'j' => [Numeric(Ordinal(seconds, civil.year), 3, '0')]
    case 'u' => [Numeric((seconds / 86400 + 3) % 7 + 1, 1, '0')]
    case 'w' => [Numeric(Weekday(seconds), 1, '0')]
    case 'q' => [Numeric((civil.month - 1) / 3 + 1, 1, '0')]
    case 'U' => [Numeric((Ordinal(seconds, civil.year) + 6 - Weekday(seconds)) / 7, 2, '0')]
    case 'W' => [Numeric((Ordinal(seconds, civil.year) + 6 - (seconds / 86400 + 3) % 7) / 7, 2, '0')]
    case 'G' => [Numeric(iso.year, 4, '0')]
    case 'g' => [Numeric(IsoShortYear(civil.year, iso.year), 2, '0')]
    case 'V' => [Numeric((Ordinal(IsoThursday(seconds), iso.year) - 1) / 7 + 1, 2, '0')]
    case 'p' => [ampm]
    case 'P' => [Text(if civil.hour < 12 then "am" else "pm")]
    case 'n' => [Text("\n")]
    case 't' => [Text("\t")]
    case 'z' => [Text("+0000")]
    case 'Z' => [Text("UTC")]
    case 'T' => [h, colon, minute, colon, second]
    case 'X' => [h, colon, minute, colon, second]
    case 'R' => [h, colon, minute]
    case 'r' => [hour12, colon, minute, colon, second, space, ampm]
    case 'D' => [m, slash, d, slash, shortYear]
    case 'x' => [m, slash, d, slash, Numeric(civil.year % 100, 2, '0')]
    case 'F' => [Text(if civil.year >= 10000 then "+" else ""), y, dash, m, dash, d]
    case 'c' =>
      [weekday, space, month, space, Numeric(civil.day, 2, ' '), space, h, colon, minute, colon, second, space,
       Numeric(LibraryYear(civil.year), 1, '0')]
    case _ => [Text("%" + [code])]
  }

  ghost predicate AtomText(atom: Atom, text: string)
  {
    match atom
    case Numeric(value, width, pad) => M.NumberText(value, width, pad, text)
    case Text(value) => text == value
  }

  ghost predicate AtomPartition(atoms: seq<Atom>, text: string, cuts: seq<nat>)
  {
    |cuts| == |atoms| + 1 && cuts[0] == 0 && cuts[|atoms|] == |text| &&
    (forall i: int | 0 <= i < |cuts| :: cuts[i] <= |text|) &&
    (forall i: int | 0 <= i < |atoms| :: cuts[i] <= cuts[i + 1] && AtomText(atoms[i], text[cuts[i]..cuts[i + 1]]))
  }

  // format[lo..hi] is one character or directive, and `text` is what it prints.
  ghost predicate Token(
    format: string, lo: nat, hi: nat, seconds: int, nanos: int, civil: M.Civil, iso: M.Civil, text: string)
  {
    lo < hi <= |format| &&
    if format[lo] != '%' then hi == lo + 1 && text == [format[lo]]
    else if lo + 1 == |format| then hi == lo + 1 && text == "%"
    else if lo + 2 < |format| && format[lo + 1] == ':' && format[lo + 2] == 'z' then
      hi == lo + 3 && text == "+00:00"
    else if lo + 3 < |format| && format[lo + 1..lo + 3] == "::" && format[lo + 3] == 'z' then
      hi == lo + 4 && text == "+00:00:00"
    else if lo + 4 < |format| && format[lo + 1..lo + 4] == ":::" && format[lo + 4] == 'z' then
      hi == lo + 5 && text == "+00"
    else
      hi == lo + 2 &&
      exists cuts: seq<nat> {:trigger AtomPartition(Meaning(format[lo + 1], seconds, nanos, civil, iso), text, cuts)} ::
        AtomPartition(Meaning(format[lo + 1], seconds, nanos, civil, iso), text, cuts)
  }

  ghost predicate FormatPartition(
    format: string, seconds: int, nanos: int, civil: M.Civil, iso: M.Civil, text: string,
    inputCuts: seq<nat>, outputCuts: seq<nat>)
  {
    |inputCuts| == |outputCuts| && |inputCuts| > 0 && inputCuts[0] == 0 && outputCuts[0] == 0 &&
    inputCuts[|inputCuts| - 1] == |format| && outputCuts[|outputCuts| - 1] == |text| &&
    (forall i: int | 0 <= i < |inputCuts| :: inputCuts[i] <= |format| && outputCuts[i] <= |text|) &&
    (forall i: int | 0 <= i < |inputCuts| - 1 ::
       inputCuts[i] < inputCuts[i + 1] && outputCuts[i] <= outputCuts[i + 1] &&
       Token(format, inputCuts[i], inputCuts[i + 1], seconds, nanos, civil, iso,
             text[outputCuts[i]..outputCuts[i + 1]]))
  }

  ghost predicate Formatted(format: string, seconds: int, nanos: int, civil: M.Civil, iso: M.Civil, text: string)
  {
    exists inputCuts: seq<nat>, outputCuts: seq<nat> ::
      FormatPartition(format, seconds, nanos, civil, iso, text, inputCuts, outputCuts)
  }

  // The formatted time and a newline. A year that does not fit GNU's struct tm is an error.
  ghost predicate Shown(format: string, instant: Instant, report: Report)
  {
    exists civil: M.Civil, iso: M.Civil ::
      M.Calendar(instant.sec, civil) && M.Calendar(IsoThursday(instant.sec), iso) &&
      if -2147481748 <= civil.year <= 2147485547 then
        exists text: string ::
          Formatted(format, instant.sec, instant.nsec, civil, iso, text) &&
          report == Printed(Utf8.Encode(text + "\n"), 0)
      else
        exists digits: string ::
          M.NumberText(instant.sec, 1, '0', digits) &&
          report == Report(
            [Diag("date: time " + C.QuoteArgumentResult(Utf8.Encode(digits)) + " is out of range\n"), Out("\n")], 1)
  }

  // Format flags, widths and modifiers are left out, and so is %N of the current time.
  ghost predicate Rendered(raw: DateCmdRaw, format: string, instant: Instant, report: Report)
  {
    if HasDirective(format, ModifierStarts) then
      report == Rejected(
        CliText.NotSupportedText(
          "date", "a flag, width or modifier in format " + C.QuoteArgumentResult(Utf8.Encode(format))), 1)
    else if raw.date.None? && raw.reference.None? && HasDirective(format, {'N'}) then
      report == Rejected(CliText.NotSupportedText("date", "'%N' of the current time"), 1)
    else Shown(format, instant, report)
  }

  // A refused argument of -I or --rfc-3339 decides first, then --help or --version, then the checks of the
  // command line, then the time source.
  twostate predicate PreparedSpec(raw: DateCmdRaw, io: BenchIO.IO, report: Report)
    reads io.statusObservationsRegion
  {
    var calls := Calls(io.statusObservations(), old(io.trustedNativeFailures()), old(io.trustedTimeParses()),
                       old(io.now()));
    if exists shortcut | shortcut in raw.shortcuts :: !Accepted(shortcut) then
      exists i: nat :: FirstRefused(raw.shortcuts, i) && report == Rejected(RefusalText(raw.shortcuts[i]), 1)
    else if !raw.mode.ModeRun? then
      report == Printed(Utf8.Encode(if raw.mode.ModeHelp? then HelpText else VersionText), 0)
    else if raw.date.Some? && raw.reference.Some? then
      report == Rejected(UsageText("the options to specify dates for printing are mutually exclusive"), 1)
    else if |raw.operands| > 1 then
      report == Rejected(UsageText("extra operand " + C.QuoteArgumentResult(Utf8.Encode(raw.operands[1]))), 1)
    else if HasFormatOperand(raw.operands) && raw.shortcuts != [] then
      report == Rejected("date: multiple output formats specified\n", 1)
    else if |raw.operands| == 1 && !HasFormatOperand(raw.operands) then
      report == Rejected(OperandText(raw, C.QuoteArgumentResult(Utf8.Encode(raw.operands[0]))), 1)
    else
      exists source: Source ::
        SourceOf(raw, calls, old(io.fs()), source) &&
        match source
        case Failed(diagnostic) => report == Rejected(diagnostic, 1)
        case Found(instant) => Rendered(raw, OutputFormat(raw), instant, report)
  }

  twostate predicate Spec(raw: DateCmdRaw, io: BenchIO.IO, exit: int)
    reads io.statusObservationsRegion, io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  }
}
