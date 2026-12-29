include "JoinSchema.dfy"
include "../../../core/CliText.dfy"
include "../../../core/Decimal.dfy"
include "../../../core/Sequences.dfy"
include "../../../core/StringEscaping.dfy"

// What the arguments of join mean: which operands are files, what GNU refuses, and what the options choose.
module JoinArgsSpec {
  import CliText
  import Decimal
  import StringEscaping
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened JoinSchema
  import opened Sequences

  function Quote(text: string): Bytes
  {
    StringEscaping.SpecLocaleQuoteBytes(Utf8.Encode(text))
  }

  // ---- Numbers ----

  // strtol reads white space, one sign and digits; join takes nothing behind the digits.
  predicate IsSpace(ch: char)
  {
    ch == ' ' || '\t' <= ch <= '\r'
  }

  predicate IsDigit(ch: char)
  {
    '0' <= ch <= '9'
  }

  function DropSpaces(text: string): string
  {
    if text != "" && IsSpace(text[0]) then DropSpaces(text[1..]) else text
  }

  function DigitsOf(text: string): string
  {
    var body := DropSpaces(text);
    if body != "" && (body[0] == '+' || body[0] == '-') then body[1..] else body
  }

  predicate IsNumber(text: string)
  {
    var digits := DigitsOf(text);
    digits != "" && forall i | 0 <= i < |digits| :: IsDigit(digits[i])
  }

  function Magnitude(digits: string): nat
  {
    if digits == "" then 0
    else
      var last := digits[|digits| - 1];
      Magnitude(digits[..|digits| - 1]) * 10 + (if IsDigit(last) then last as int - '0' as int else 0)
  }

  function NumberValue(text: string): int
  {
    var body := DropSpaces(text);
    if body != "" && body[0] == '-' then -Magnitude(DigitsOf(text)) else Magnitude(DigitsOf(text))
  }

  // The largest value of intmax_t, long and ptrdiff_t.
  const MaxNumber: nat := 9223372036854775807

  predicate OutOfRange(text: string)
  {
    IsNumber(text) && !(-MaxNumber - 1 <= NumberValue(text) <= MaxNumber)
  }

  // A field number is above 0. One that strtol cannot hold, of either sign, stands for the largest.
  predicate ValidField(text: string)
  {
    IsNumber(text) && (OutOfRange(text) || NumberValue(text) > 0)
  }

  // Fields are counted from 0 here.
  function FieldIndex(text: string): nat
    requires ValidField(text)
  {
    (if OutOfRange(text) then MaxNumber else NumberValue(text)) - 1
  }

  // The FILENUM of -a and -v: 1 or 2, and 0 if the text is neither.
  function FileNumber(text: string): nat
  {
    if IsNumber(text) && (NumberValue(text) == 1 || NumberValue(text) == 2) then NumberValue(text) else 0
  }

  // ---- -t ----

  predicate MultiByteTab(text: string)
  {
    text != "\\0" && |Utf8.Encode(text)| > 1
  }

  // -t '' takes the whole line as one field and "\0" stands for the NUL byte.
  function TabByte(text: string): RawByte
  {
    var bytes := Utf8.Encode(text);
    if text == "\\0" then '\0' else if bytes == [] then '\n' else bytes[0]
  }

  // ---- -o ----

  predicate IsListSeparator(ch: char)
  {
    ch == ',' || ch == ' ' || ch == '\t'
  }

  // The text between the separators.
  function Split(text: string): (pieces: seq<string>)
    ensures pieces != []
  {
    if text == "" then [""]
    else
      var earlier := Split(text[..|text| - 1]);
      var ch := text[|text| - 1];
      if IsListSeparator(ch) then earlier + [""]
      else earlier[..|earlier| - 1] + [earlier[|earlier| - 1] + [ch]]
  }

  // A separator at the end of a list adds no item.
  function Items(text: string): seq<string>
  {
    var pieces := Split(text);
    if |pieces| > 1 && pieces[|pieces| - 1] == "" then pieces[..|pieces| - 1] else pieces
  }

  // An output column: field `index` of line `file`, and the join field for file 0.
  datatype Column = Column(file: nat, index: nat)

  // An item is "0", or 1 or 2 with "." and a field number.
  function ItemFault(item: string): Bytes
  {
    if item == "0" then []
    else if item != "" && item[0] == '0' then "join: invalid field specifier: " + Quote(item) + "\n"
    else if item != "" && (item[0] == '1' || item[0] == '2') then
      if |item| < 2 || item[1] != '.' then "join: invalid field specifier: " + Quote(item) + "\n"
      else if !ValidField(item[2..]) then "join: invalid field number: " + Quote(item[2..]) + "\n"
      else []
    else "join: invalid file number in field spec: " + Quote(item) + "\n"
  }

  function ColumnOf(item: string): Column
  {
    if |item| >= 2 && (item[0] == '1' || item[0] == '2') && ValidField(item[2..])
    then Column(if item[0] == '1' then 1 else 2, FieldIndex(item[2..]))
    else Column(0, 0)
  }

  function FirstMessage(messages: seq<Bytes>): Bytes
  {
    if messages == [] then []
    else if messages[0] != [] then messages[0]
    else FirstMessage(messages[1..])
  }

  function ListFault(text: string): Bytes
  {
    var items := Items(text);
    FirstMessage(seq(|items|, i requires 0 <= i < |items| => ItemFault(items[i])))
  }

  function ListColumns(text: string): seq<Column>
  {
    var items := Items(text);
    seq(|items|, i requires 0 <= i < |items| => ColumnOf(items[i]))
  }

  function ItemNumbers(item: string): seq<string>
  {
    if |item| >= 2 && (item[0] == '1' || item[0] == '2') then [item[2..]] else []
  }

  // The field numbers that GNU converts in a list.
  function ListNumbers(text: string): seq<string>
  {
    var items := Items(text);
    var numbers: seq<seq<string>> := seq(|items|, i requires 0 <= i < |items| => ItemNumbers(items[i]));
    Concat(numbers)
  }

  // ---- Operands ----

  // An operand may be the list of the -o before it, also behind other such operands.
  predicate AfterList(args: seq<Arg>, p: nat)
    requires p < |args|
  {
    args[p].Operand? && !args[p].literal &&
    exists q | 0 <= q < p :: args[q].Format? && args[q].text != "auto" && forall r | q < r < p :: args[r].Operand?
  }

  // ... or the field of the -j1 or -j2 before it.
  predicate AfterShortJoin(args: seq<Arg>, p: nat)
    requires p < |args|
  {
    args[p].Operand? && !args[p].literal && p > 0 && args[p - 1].ShortJoin?
  }

  predicate MayBeValue(args: seq<Arg>, p: nat)
    requires p < |args|
  {
    AfterList(args, p) || AfterShortJoin(args, p)
  }

  // The operands before argument `p`, those of them that may be values, and those that can only be files.
  ghost function Operands(args: seq<Arg>, p: nat): nat
  {
    |set q: nat | q < p && q < |args| && args[q].Operand?|
  }

  ghost function Values(args: seq<Arg>, p: nat): nat
  {
    |set q: nat | q < p && q < |args| && args[q].Operand? && MayBeValue(args, q)|
  }

  ghost function FilesOnly(args: seq<Arg>, p: nat): nat
  {
    |set q: nat | q < p && q < |args| && args[q].Operand? && !MayBeValue(args, q)|
  }

  // join has room for two files: each further operand takes the first value that may be one out of them.
  // With two operands that can only be files, the next one is too many.
  ghost predicate Extra(args: seq<Arg>, p: nat)
    requires p < |args|
  {
    args[p].Operand? && FilesOnly(args, p) >= 2
  }

  // Operand `p` takes the earlier operand `q` as a value.
  ghost predicate Takes(args: seq<Arg>, p: nat, q: nat)
    requires p < |args|
  {
    args[p].Operand? && !Extra(args, p) && q < p && args[q].Operand? && MayBeValue(args, q) &&
    Values(args, q) + 2 == Operands(args, p)
  }

  // Operand `q` is taken as a value by the end of the command line.
  ghost predicate Taken(args: seq<Arg>, q: nat)
    requires q < |args|
  {
    MayBeValue(args, q) && Values(args, q) + 2 < Operands(args, |args|)
  }

  ghost predicate IsFile(args: seq<Arg>, p: nat)
  {
    p < |args| && args[p].Operand? && !Taken(args, p)
  }

  ghost function FileSet(args: seq<Arg>): set<nat>
  {
    set p: nat | p < |args| && IsFile(args, p)
  }

  // ---- Join fields ----

  // GNU sets the join field of one file to an index.
  datatype Setter = Setter(side: nat, value: nat)

  // -j sets both files, the one of file 1 first.
  function Settings(side: nat, value: nat): seq<Setter>
  {
    if side == 0 then [Setter(1, value), Setter(2, value)] else [Setter(side, value)]
  }

  function SideValues(setters: seq<Setter>, side: nat): seq<nat>
  {
    var values: seq<seq<nat>> := seq(|setters|, i requires 0 <= i < |setters| =>
                                   if setters[i].side == side then [setters[i].value] else []);
    Concat(values)
  }

  // A second, different value is refused. The message names the value that is set and the new one.
  function SetterFault(earlier: seq<Setter>, setter: Setter): Bytes
  {
    var values := SideValues(earlier, setter.side);
    if values != [] && values[0] != setter.value
    then "join: incompatible join fields " + Utf8.Encode(Decimal.NatText(values[0])) + ", " +
            Utf8.Encode(Decimal.NatText(setter.value)) + "\n"
    else []
  }

  // The first refusal among `setters`, which follow `earlier`.
  function SettersFault(earlier: seq<Setter>, setters: seq<Setter>): Bytes
  {
    FirstMessage(seq(|setters|, i requires 0 <= i < |setters| => SetterFault(earlier + setters[..i], setters[i])))
  }

  // The fields that argument `p` sets: -1, -2 and -j, and an operand that takes the field of -j1 or -j2.
  ghost function SettersAt(args: seq<Arg>, p: nat): seq<Setter>
    requires p < |args|
  {
    match args[p]
    case JoinField(side, text) => if ValidField(text) then Settings(side, FieldIndex(text)) else []
    case Operand(_, _) =>
      var taken: seq<seq<Setter>> := seq(p, q requires 0 <= q < p =>
                                       if Takes(args, p, q) && q > 0 && args[q - 1].ShortJoin? && ValidField(args[q].text)
                                       then [Setter(args[q - 1].side, FieldIndex(args[q].text))] else []);
      Concat(taken)
    case _ => []
  }

  ghost function EarlierSetters(args: seq<Arg>, p: nat): seq<Setter>
    requires p <= |args|
  {
    var setters: seq<seq<Setter>> := seq(p, q requires 0 <= q < p => SettersAt(args, q));
    Concat(setters)
  }

  // ---- What GNU refuses while it reads the arguments ----

  // Operand `q` read as the value of an option before it.
  ghost function ValueFault(args: seq<Arg>, p: nat, q: nat): Bytes
    requires q < p < |args|
  {
    if q > 0 && args[q].Operand? && args[q - 1].ShortJoin? then
      if !ValidField(args[q].text) then "join: invalid field number: " + Quote(args[q].text) + "\n"
      else SettersFault(EarlierSetters(args, p), SettersAt(args, p))
    else if args[q].Operand? then ListFault(args[q].text)
    else []
  }

  // What GNU reports when it reads argument `p` after arguments that it accepted. Empty if nothing is wrong.
  ghost function Fault(args: seq<Arg>, p: nat): Bytes
    requires p < |args|
  {
    match args[p]
    case Unpairable(text, _) =>
      if FileNumber(text) == 0 then "join: invalid file number: " + Quote(text) + "\n" else []
    case Filler(text) =>
      if exists q | 0 <= q < p :: args[q].Filler? && args[q].text != text
      then "join: conflicting empty-field replacement strings\n" else []
    case Tab(text) =>
      if MultiByteTab(text) then "join: multi-character tab " + Quote(text) + "\n"
      else if exists q | 0 <= q < p :: args[q].Tab? && TabByte(args[q].text) != TabByte(text)
      then "join: incompatible tabs\n" else []
    case JoinField(_, text) =>
      if !ValidField(text) then "join: invalid field number: " + Quote(text) + "\n"
      else SettersFault(EarlierSetters(args, p), SettersAt(args, p))
    case Format(text) => if text == "auto" then [] else ListFault(text)
    case Operand(text, _) =>
      if Extra(args, p) then
        "join: extra operand " + StringEscaping.SpecQuoteAfBytes(Utf8.Encode(text)) + "\n" + CliText.TryHelpText("join")
      else
        FirstMessage(seq(p, q requires 0 <= q < p => if Takes(args, p, q) then ValueFault(args, p, q) else []))
    case _ => []
  }

  // The first refusal, which ends the run.
  ghost function ArgumentFault(args: seq<Arg>): Bytes
  {
    FirstMessage(seq(|args|, p requires 0 <= p < |args| => Fault(args, p)))
  }

  // ---- What GNU checks after the arguments ----

  function MissingOperandText(raw: JoinCmdRaw, files: nat): Bytes
  {
    if files == 0 then "join: missing operand\n" + CliText.TryHelpText("join")
    else
      // GNU names the last argument. It has cut an -o list at its first separator, also in the argument itself.
      var args := raw.args;
      var named := if args != [] && args[|args| - 1].Format? && args[|args| - 1].text != "auto"
                   then Split(raw.last)[0] else raw.last;
      "join: missing operand after " + Quote(named) + "\n" + CliText.TryHelpText("join")
  }

  // -j1 or -j2 that no operand followed as its field stands for -j 1 or -j 2.
  ghost predicate ShortJoinLeft(args: seq<Arg>, side: nat)
  {
    exists p | 0 <= p < |args| ::
      args[p] == ShortJoin(side) && !(p + 1 < |args| && args[p + 1].Operand? && Taken(args, p + 1))
  }

  ghost function LateSetters(args: seq<Arg>): seq<Setter>
  {
    (if ShortJoinLeft(args, 1) then Settings(0, 0) else []) +
    (if ShortJoinLeft(args, 2) then Settings(0, 1) else [])
  }

  ghost function LateFault(args: seq<Arg>): Bytes
  {
    SettersFault(EarlierSetters(args, |args|), LateSetters(args))
  }

  // ---- What the accepted arguments choose ----

  // The join field of one file: the value of its first setter, or the first field.
  ghost function JoinIndex(args: seq<Arg>, side: nat): nat
  {
    var values := SideValues(EarlierSetters(args, |args|) + LateSetters(args), side);
    if values == [] then 0 else values[0]
  }

  function TabTexts(args: seq<Arg>): seq<string>
  {
    var texts: seq<seq<string>> := seq(|args|, p requires 0 <= p < |args| => if args[p].Tab? then [args[p].text] else []);
    Concat(texts)
  }

  function FillerTexts(args: seq<Arg>): seq<string>
  {
    var texts: seq<seq<string>> := seq(|args|, p requires 0 <= p < |args| => if args[p].Filler? then [args[p].text] else []);
    Concat(texts)
  }

  // How -t cuts a line: at runs of blanks without it, else at one byte.
  datatype FieldSplit = Blanks | At(byte: RawByte)

  function SplitAt(args: seq<Arg>): FieldSplit
  {
    var tabs := TabTexts(args);
    if tabs == [] then Blanks else At(TabByte(tabs[0]))
  }

  // The output separator is the -t byte, and a space without -t or with -t ''.
  function OutputSeparator(args: seq<Arg>): Bytes
  {
    if exists p | 0 <= p < |args| :: args[p].Tab? && args[p].text != "" then
      var tabs := TabTexts(args);
      if tabs == [] then " " else [TabByte(tabs[0])]
    else " "
  }

  // The -o lists that argument `p` adds: its own, or those of an operand that it takes.
  ghost function ColumnsAt(args: seq<Arg>, p: nat): seq<Column>
    requires p < |args|
  {
    match args[p]
    case Format(text) => if text == "auto" then [] else ListColumns(text)
    case Operand(_, _) =>
      var taken: seq<seq<Column>> :=
        seq(p, q requires 0 <= q < p =>
          if Takes(args, p, q) && !(q > 0 && args[q - 1].ShortJoin?) then ListColumns(args[q].text) else []);
      Concat(taken)
    case _ => []
  }

  ghost function Columns(args: seq<Arg>, p: nat): seq<Column>
    requires p <= |args|
  {
    var columns: seq<seq<Column>> := seq(p, q requires 0 <= q < p => ColumnsAt(args, q));
    Concat(columns)
  }

  // The numbers that GNU converts at argument `p`, in order.
  ghost function NumbersAt(args: seq<Arg>, p: nat): seq<string>
    requires p < |args|
  {
    match args[p]
    case Unpairable(text, _) => [text]
    case JoinField(_, text) => [text]
    case Format(text) => if text == "auto" then [] else ListNumbers(text)
    case Operand(_, _) =>
      var taken: seq<seq<string>> := seq(p, q requires 0 <= q < p =>
                                       if !Takes(args, p, q) then []
                                       else if q > 0 && args[q - 1].ShortJoin? then [args[q].text]
                                       else ListNumbers(args[q].text));
      Concat(taken)
    case _ => []
  }

  ghost function Numbers(args: seq<Arg>, p: nat): seq<string>
    requires p <= |args|
  {
    var numbers: seq<seq<string>> := seq(p, q requires 0 <= q < p => NumbersAt(args, q));
    Concat(numbers)
  }

  // errno still says that a number was too large if the last converted one was.
  ghost predicate RangeErrorLeft(args: seq<Arg>)
  {
    var numbers := Numbers(args, |args|);
    numbers != [] && OutOfRange(numbers[|numbers| - 1])
  }
}
