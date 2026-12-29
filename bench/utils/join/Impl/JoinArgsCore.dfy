include "../Proof/JoinArgsProof.dfy"

// Reads the arguments of join in one pass. The loops also handle very long arguments.
module JoinArgsCore {
  import CliText
  import Decimal
  import StringEscaping
  import Utf8 = Utf8Semantics
  import C = IOContract
  import opened BenchWorld
  import opened JoinSchema
  import opened JoinArgsSpec
  import opened Sequences
  import opened JoinArgsProof

  method LocaleQuote(bytes: Bytes) returns (quoted: Bytes)
    ensures quoted == StringEscaping.SpecLocaleQuoteBytes(bytes)
  {
    var body: Bytes := [];
    for i := |bytes| downto 0
      invariant body == StringEscaping.SpecLocaleQuoteBody(bytes[i..])
    {
      assert bytes[i..][0] == bytes[i] && bytes[i..][1..] == bytes[i + 1..];
      var piece := if bytes[i] == 0 as char then StringEscaping.SpecNulEscape(bytes[i + 1..])
      else StringEscaping.SpecLocaleQuoteByte(bytes[i]);
      body := piece + body;
    }
    assert bytes[0..] == bytes;
    quoted := "'" + body + "'";
  }

  method QuoteText(text: string) returns (quoted: Bytes)
    ensures quoted == Quote(text)
  {
    quoted := LocaleQuote(Utf8.Encode(text));
  }

  // The number in `text` as strtol reads it. `value` is exact unless it is out of range.
  method ParseNumber(text: string) returns (isNumber: bool, outOfRange: bool, value: int)
    ensures isNumber == IsNumber(text)
    ensures outOfRange == OutOfRange(text)
    ensures isNumber && !outOfRange ==> value == NumberValue(text)
  {
    var start := 0;
    while start < |text| && IsSpace(text[start])
      invariant start <= |text|
      invariant DropSpaces(text) == DropSpaces(text[start..])
    {
      assert text[start..][1..] == text[start + 1..];
      start := start + 1;
    }
    assert DropSpaces(text[start..]) == text[start..];
    var negative := start < |text| && text[start] == '-';
    if start < |text| && (text[start] == '+' || text[start] == '-') {
      assert text[start..][1..] == text[start + 1..];
      start := start + 1;
    }
    var digits := text[start..];
    assert digits == DigitsOf(text);
    var magnitude := 0;
    var large := false;
    var allDigits := true;
    for i := 0 to |digits|
      invariant allDigits == forall k | 0 <= k < i :: IsDigit(digits[k])
      invariant !large ==> magnitude == Magnitude(digits[..i]) && magnitude <= MaxNumber + 1
      invariant large ==> Magnitude(digits[..i]) > MaxNumber + 1
    {
      assert digits[..i + 1][..i] == digits[..i];
      var digit := if IsDigit(digits[i]) then digits[i] as int - '0' as int else 0;
      allDigits := allDigits && IsDigit(digits[i]);
      if !large {
        magnitude := magnitude * 10 + digit;
        large := magnitude > MaxNumber + 1;
      }
    }
    assert digits[..|digits|] == digits;
    isNumber := digits != "" && allDigits;
    value := if negative then -magnitude else magnitude;
    outOfRange := isNumber && (large || (!negative && magnitude > MaxNumber));
  }

  method FieldNumber(text: string) returns (valid: bool, index: nat, outOfRange: bool)
    ensures valid == ValidField(text)
    ensures valid ==> index == FieldIndex(text)
    ensures outOfRange == OutOfRange(text)
  {
    var isNumber, large, value := ParseNumber(text);
    outOfRange := large;
    valid := isNumber && (large || value > 0);
    index := if !valid then 0 else (if large then MaxNumber else value) - 1;
  }

  // Whether the last number that was converted, if any, is out of range.
  method LastOutOfRange(numbers: seq<string>, earlier: bool) returns (ranged: bool)
    ensures ranged == if numbers != [] then OutOfRange(numbers[|numbers| - 1]) else earlier
  {
    ranged := earlier;
    if numbers != [] {
      var _, large, _ := ParseNumber(numbers[|numbers| - 1]);
      ranged := large;
    }
  }

  method SplitList(text: string) returns (pieces: seq<string>)
    ensures pieces == Split(text)
  {
    pieces := [];
    var start := 0;
    for i := 0 to |text|
      invariant start <= i
      invariant Split(text[..i]) == pieces + [text[start..i]]
    {
      assert text[..i + 1][..i] == text[..i];
      if IsListSeparator(text[i]) {
        pieces := pieces + [text[start..i]];
        start := i + 1;
        assert text[start..i + 1] == "";
      } else {
        assert text[start..i + 1] == text[start..i] + [text[i]];
      }
    }
    assert text[..|text|] == text;
    pieces := pieces + [text[start..]];
  }

  // The refusal, column and converted number of one item of an -o list.
  method ReadItem(item: string) returns (fault: Bytes, column: Column, numbers: seq<string>)
    ensures fault == ItemFault(item) && column == ColumnOf(item) && numbers == ItemNumbers(item)
  {
    fault, column, numbers := [], Column(0, 0), [];
    var named := item != "" && (item[0] == '1' || item[0] == '2');
    if |item| >= 2 && named {
      numbers := [item[2..]];
    }
    if item == "0" {
    } else if item != "" && item[0] == '0' {
      var quoted := QuoteText(item);
      fault := "join: invalid field specifier: " + quoted + "\n";
    } else if named {
      if |item| < 2 || item[1] != '.' {
        var quoted := QuoteText(item);
        fault := "join: invalid field specifier: " + quoted + "\n";
        if |item| >= 2 {
          var valid, index, _ := FieldNumber(item[2..]);
          if valid {
            column := Column(if item[0] == '1' then 1 else 2, index);
          }
        }
      } else {
        var valid, index, _ := FieldNumber(item[2..]);
        if !valid {
          var quoted := QuoteText(item[2..]);
          fault := "join: invalid field number: " + quoted + "\n";
        } else {
          column := Column(if item[0] == '1' then 1 else 2, index);
        }
      }
    } else {
      var quoted := QuoteText(item);
      fault := "join: invalid file number in field spec: " + quoted + "\n";
    }
  }

  method ReadList(text: string) returns (fault: Bytes, columns: seq<Column>, numbers: seq<string>)
    ensures fault == ListFault(text) && columns == ListColumns(text) && numbers == ListNumbers(text)
  {
    var pieces := SplitList(text);
    var items := if |pieces| > 1 && pieces[|pieces| - 1] == "" then pieces[..|pieces| - 1] else pieces;
    assert items == Items(text);
    ghost var faults := seq(|items|, i requires 0 <= i < |items| => ItemFault(items[i]));
    ghost var converted := seq(|items|, i requires 0 <= i < |items| => ItemNumbers(items[i]));
    ghost var named := seq(|items|, i requires 0 <= i < |items| => ColumnOf(items[i]));
    assert ListFault(text) == FirstMessage(faults) && ListNumbers(text) == Concat(converted);
    assert ListColumns(text) == named;
    fault, columns, numbers := ReadItems(items, faults, named, converted);
  }

  method ReadItems(items: seq<string>, ghost faults: seq<Bytes>, ghost named: seq<Column>,
                   ghost converted: seq<seq<string>>)
    returns (fault: Bytes, columns: seq<Column>, numbers: seq<string>)
    requires |faults| == |items| && |named| == |items| && |converted| == |items|
    requires forall i | 0 <= i < |items| ::
               faults[i] == ItemFault(items[i]) && named[i] == ColumnOf(items[i]) && converted[i] == ItemNumbers(items[i])
    ensures fault == FirstMessage(faults) && columns == named && numbers == Concat(converted)
  {
    hide *;
    fault, columns, numbers := [], [], [];
    assert faults[..0] == [] && named[..0] == [] && converted[..0] == [];
    assert FirstMessage(faults[..0]) == [] && Concat(converted[..0]) == [] by { reveal FirstMessage, Concat; }
    for i := 0 to |items|
      invariant fault == FirstMessage(faults[..i])
      invariant columns == named[..i]
      invariant numbers == Concat(converted[..i])
    {
      var itemFault, column, itemNumbers := ReadItem(items[i]);
      assert faults[..i + 1] == faults[..i] + [itemFault];
      FirstMessageSnoc(faults[..i], itemFault);
      assert named[..i + 1] == named[..i] + [column];
      assert converted[..i + 1] == converted[..i] + [itemNumbers];
      ConcatSnoc(converted[..i], itemNumbers);
      if fault == [] {
        fault := itemFault;
      }
      columns := columns + [column];
      numbers := numbers + itemNumbers;
    }
    assert faults[..|items|] == faults && named[..|items|] == named && converted[..|items|] == converted;
  }

  // What the arguments before position p have set.
  datatype Scan = Scan(
    setters: seq<Setter>, columns: seq<Column>, ranged: bool, operands: nat, filesOnly: nat, values: seq<nat>,
    openList: bool, filler: seq<string>, tab: seq<string>
  )

  ghost predicate Scanned(args: seq<Arg>, p: nat, s: Scan)
    requires p <= |args|
  {
    s.setters == EarlierSetters(args, p) && s.columns == Columns(args, p) && s.ranged == RangedBy(args, p) &&
    s.operands == Operands(args, p) && s.filesOnly == FilesOnly(args, p) && s.filesOnly <= 2 &&
    s.operands == s.filesOnly + |s.values| && ValuesListed(args, p, s.values) && s.openList == OpenList(args, p) &&
    FirstOfKind(args, p, s.filler, s.tab)
  }

  method {:isolate_assertions} ScanOperand(args: seq<Arg>, p: nat, s: Scan) returns (fault: Bytes, t: Scan)
    requires p < |args| && args[p].Operand? && Scanned(args, p, s)
    ensures fault == Fault(args, p)
    ensures fault == [] ==> Scanned(args, p + 1, t)
  {
    var text := args[p].text;
    t := s;
    if s.filesOnly >= 2 {
      var quoted := StringEscaping.SpecQuoteAfBytes(Utf8.Encode(text));
      fault := "join: extra operand " + quoted + "\n" + CliText.TryHelpText("join");
      return;
    }
    assert !Extra(args, p);
    var setters: seq<Setter>, columns: seq<Column>, numbers: seq<string> := [], [], [];
    fault := [];
    var takes := s.operands >= 2 && s.operands - 2 < |s.values|;
    var q: nat := if takes then s.values[s.operands - 2] else 0;
    TakesOne(args, p, s.values);
    if takes {
      if q > 0 && args[q - 1].ShortJoin? {
        var valid, index, _ := FieldNumber(args[q].text);
        numbers := [args[q].text];
        if valid {
          setters := [Setter(args[q - 1].side, index)];
        }
      } else {
        var listFault, listColumns, listNumbers := ReadList(args[q].text);
        fault, columns, numbers := listFault, listColumns, listNumbers;
      }
    }
    SettersOfOperand(args, p, takes, q, setters);
    ColumnsOfOperand(args, p, takes, q, columns);
    NumbersOfOperand(args, p, takes, q, numbers);
    FaultOfOperand(args, p, takes, q);
    if takes && q > 0 && args[q - 1].ShortJoin? {
      if !ValidField(args[q].text) {
        var quoted := QuoteText(args[q].text);
        fault := "join: invalid field number: " + quoted + "\n";
      } else {
        fault := SettersFault(s.setters, setters);
      }
    }
    var mayBeValue := !args[p].literal && (s.openList || (p > 0 && args[p - 1].ShortJoin?));
    assert mayBeValue == MayBeValue(args, p);
    var ranged := LastOutOfRange(numbers, s.ranged);
    AddOperandStep(args, p, s.values);
    t := s.(
    setters := s.setters + setters, columns := s.columns + columns,
    ranged := ranged,
    operands := s.operands + 1,
    filesOnly := if mayBeValue then s.filesOnly else s.filesOnly + 1,
    values := if mayBeValue then s.values + [p] else s.values
    );
    AccumulateStep(args, p, setters, columns, numbers, s.ranged);
    KindStep(args, p, s.filler, s.tab, s.filler, s.tab);
  }

  method {:isolate_assertions} ScanOption(args: seq<Arg>, p: nat, s: Scan) returns (fault: Bytes, t: Scan)
    requires p < |args| && !args[p].Operand? && Scanned(args, p, s)
    requires forall q | 0 <= q < p :: Fault(args, q) == []
    ensures fault == Fault(args, p)
    ensures fault == [] ==> Scanned(args, p + 1, t)
  {
    var setters: seq<Setter>, columns: seq<Column>, numbers: seq<string> := [], [], [];
    var filler, tab := s.filler, s.tab;
    var openList := false;
    fault := [];
    match args[p] {
      case Unpairable(text, _) =>
        numbers := [text];
        var isNumber, outOfRange, value := ParseNumber(text);
        if !(isNumber && !outOfRange && (value == 1 || value == 2)) {
          var quoted := QuoteText(text);
          fault := "join: invalid file number: " + quoted + "\n";
        }
      case Filler(text) =>
        FillerFault(args, p, s.filler, s.tab);
        if s.filler != [] && s.filler[0] != text {
          fault := "join: conflicting empty-field replacement strings\n";
        }
        if filler == [] {
          filler := [text];
        }
      case Tab(text) =>
        TabFault(args, p, s.filler, s.tab);
        if MultiByteTab(text) {
          var quoted := QuoteText(text);
          fault := "join: multi-character tab " + quoted + "\n";
        } else if s.tab != [] && TabByte(s.tab[0]) != TabByte(text) {
          fault := "join: incompatible tabs\n";
        }
        if tab == [] {
          tab := [text];
        }
      case JoinField(side, text) =>
        numbers := [text];
        var valid, index, _ := FieldNumber(text);
        if !valid {
          var quoted := QuoteText(text);
          fault := "join: invalid field number: " + quoted + "\n";
        } else {
          setters := Settings(side, index);
          fault := SettersFault(s.setters, setters);
        }
      case Format(text) =>
        if text != "auto" {
          var listFault, listColumns, listNumbers := ReadList(text);
          fault, columns, numbers := listFault, listColumns, listNumbers;
          openList := true;
        }
      case _ =>
    }
    var ranged := LastOutOfRange(numbers, s.ranged);
    t := s.(
    setters := s.setters + setters, columns := s.columns + columns,
    ranged := ranged,
    openList := openList, filler := filler, tab := tab
    );
    assert SettersAt(args, p) == setters;
    assert ColumnsAt(args, p) == columns;
    assert NumbersAt(args, p) == numbers;
    AccumulateStep(args, p, setters, columns, numbers, s.ranged);
    AddOptionStep(args, p, s.values);
    KindStep(args, p, s.filler, s.tab, filler, tab);
  }

  method ScanArgs(args: seq<Arg>) returns (fault: Bytes, s: Scan)
    ensures fault == ArgumentFault(args)
    ensures fault == [] ==> Scanned(args, |args|, s) && forall q | 0 <= q < |args| :: Fault(args, q) == []
  {
    s := Scan([], [], false, 0, 0, [], false, [], []);
    assert Scanned(args, 0, s);
    for p := 0 to |args|
      invariant Scanned(args, p, s)
      invariant forall q | 0 <= q < p :: Fault(args, q) == []
    {
      if args[p].Operand? {
        fault, s := ScanOperand(args, p, s);
      } else {
        fault, s := ScanOption(args, p, s);
      }
      if fault != [] {
        ArgumentFaultAt(args, p);
        return;
      }
    }
    fault := [];
    NoArgumentFault(args);
  }

  // The operands that are not taken as values, and whether a -j1 or -j2 is left over.
  method {:isolate_assertions} FilePositions(args: seq<Arg>, s: Scan) returns (files: seq<nat>, left1: bool, left2: bool)
    requires Scanned(args, |args|, s)
    ensures forall i | 0 <= i < |files| :: IsFile(args, files[i])
    ensures forall i, j | 0 <= i < j < |files| :: files[i] < files[j]
    ensures forall p: nat | IsFile(args, p) :: p in files
    ensures |files| <= 2
    ensures left1 == ShortJoinLeft(args, 1) && left2 == ShortJoinLeft(args, 2)
  {
    hide *;
    reveal TakenCount, Covered;
    files, left1, left2 := [], false, false;
    var open := false;
    var seen: nat := 0;
    ghost var others: nat := 0;
    var total := s.operands;
    assert total == Operands(args, |args|) by { reveal Scanned; }
    NothingCounted(args);
    assert TakenCount(0, total) == 0;
    for p := 0 to |args|
      invariant open == OpenList(args, p) && seen == Values(args, p) && others == FilesOnly(args, p)
      invariant forall i | 0 <= i < |files| :: files[i] < p && IsFile(args, files[i])
      invariant forall i, j | 0 <= i < j < |files| :: files[i] < files[j]
      invariant forall r: nat | r < p && IsFile(args, r) :: r in files
      invariant |files| == others + seen - TakenCount(seen, total)
      invariant left1 == LeftBefore(args, 1, p)
      invariant left2 == LeftBefore(args, 2, p)
    {
      CountStep(args, p);
      OpenStep(args, p);
      if args[p].Operand? {
        MayBeValueAt(args, p);
        var mayBeValue := !args[p].literal && (open || (p > 0 && args[p - 1].ShortJoin?));
        var taken := mayBeValue && seen + 2 < total;
        TakenAt(args, p);
        if !taken {
          files := files + [p];
        }
        if mayBeValue {
          seen := seen + 1;
        } else {
          others := others + 1;
        }
      } else {
        NotOperand(args, p);
        if args[p].ShortJoin? {
          var covered := false;
          if p + 1 < |args| && args[p + 1].Operand? {
            NextAfterShortJoin(args, p);
            TakenAt(args, p + 1);
            covered := !args[p + 1].literal && seen + 2 < total;
          }
          if !covered && args[p].side == 1 {
            left1 := true;
          }
          if !covered && args[p].side == 2 {
            left2 := true;
          }
        }
        open := args[p].Format? && args[p].text != "auto";
      }
      LeftStep(args, 1, p);
      LeftStep(args, 2, p);
    }
    reveal IsFile;
    CountBounds(args, |args|);
    assert seen == |s.values| && others == s.filesOnly && total == others + seen && others <= 2 by {
      reveal Scanned, ValuesListed;
    }
    LeftEnd(args, 1);
    LeftEnd(args, 2);
  }
}
