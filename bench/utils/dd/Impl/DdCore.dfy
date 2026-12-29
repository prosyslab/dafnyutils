include "../Spec/DdSpec.dfy"
include "../Proof/DdProof.dfy"

module DdCore {
  import BenchIO
  import C = IOContract
  import CliText
  import Errnos
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened DdSchema
  import opened Emission
  import Spec = DdSpec
  import Proof = DdProof

  // Reading the operands

  method Split(text: string, separator: char) returns (parts: seq<string>)
    ensures Spec.Parts(text, separator, parts)
  {
    parts := [];
    var start := 0;
    for i := 0 to |text|
      invariant 0 <= start <= i
      invariant separator !in text[start..i]
      invariant parts == [] ==> start == 0
      invariant forall part | part in parts :: separator !in part
      invariant parts != [] ==> Spec.Join(parts, separator) + [separator] == text[..start]
    {
      if text[i] == separator {
        var part := text[start..i];
        if parts != [] {
          Proof.JoinOneMore(parts, part, separator);
        }
        assert text[..i + 1] == text[..start] + part + [separator];
        parts := parts + [part];
        start := i + 1;
      } else {
        assert text[start..i + 1] == text[start..i] + [text[i]];
      }
    }
    var last := text[start..];
    assert text[start..|text|] == last;
    if parts != [] {
      Proof.JoinOneMore(parts, last, separator);
    }
    assert text == text[..start] + last;
    parts := parts + [last];
  }

  // NAME and VALUE of an operand with "=".
  method Divide(operand: string) returns (name: string, value: string)
    requires '=' in operand
    ensures '=' !in name && Spec.Assigns(operand, name, value)
  {
    var i := 0;
    while operand[i] != '='
      invariant 0 <= i < |operand| && '=' in operand[i..]
      invariant '=' !in operand[..i]
      decreases |operand| - i
    {
      assert operand[i..] == [operand[i]] + operand[i + 1..];
      assert operand[..i + 1] == operand[..i] + [operand[i]];
      i := i + 1;
    }
    name, value := operand[..i], operand[i + 1..];
    assert operand == name + "=" + value;
  }

  method ReadFactor(text: string) returns (factor: Spec.Factor)
    ensures factor == Spec.FactorOf(text)
  {
    var blanks := 0;
    while blanks < |text| && Spec.Blank(text[blanks])
      invariant 0 <= blanks <= |text|
      invariant Spec.BlankCount(text) == blanks + Spec.BlankCount(text[blanks..])
    {
      assert text[blanks..][1..] == text[blanks + 1..];
      blanks := blanks + 1;
    }
    var signed := text[blanks..];
    var unsigned := if signed != "" && signed[0] == '+' then signed[1..] else signed;
    var digits, value := 0, 0;
    while digits < |unsigned| && Spec.Digit(unsigned[digits])
      invariant 0 <= digits <= |unsigned|
      invariant Spec.DigitCount(unsigned) == digits + Spec.DigitCount(unsigned[digits..])
      invariant value == Spec.DigitsValue(unsigned[..digits])
    {
      assert unsigned[digits..][1..] == unsigned[digits + 1..];
      assert unsigned[..digits + 1][..digits] == unsigned[..digits];
      value := 10 * value + (unsigned[digits] as int - '0' as int);
      digits := digits + 1;
    }
    if digits == 0 && (text == "" || text[0] !in Spec.UnitLetters + "Q") {
      return Spec.Factor(0, false);
    }
    var mantissa := if digits == 0 then 1 else value;
    var suffixed := if digits == 0 then text else unsigned[digits..];
    var unit := Spec.UnitLength(suffixed);
    var rest := suffixed[unit..];
    var byte := rest != "" && rest[0] == 'B' && |rest| < |text| && text[|text| - |rest| - 1] != 'B';
    factor := Spec.Factor(mantissa * Spec.UnitValue(suffixed[..unit]), rest == (if byte then "B" else ""));
  }

  method ReadNumber(text: string) returns (reading: Spec.Reading, warnings: nat)
    ensures Spec.NumberRead(text, reading, warnings)
  {
    hide Spec.FactorOf, Spec.Parts;
    var factors := Split(text, 'x');
    assert factors != [] by {
      reveal Spec.Parts;
    }
    var last := 0;
    var product := 1;
    warnings := 0;
    var factor := ReadFactor(factors[0]);
    while factor.clean && last + 1 < |factors|
      invariant 0 <= last < |factors|
      invariant factor == Spec.FactorOf(factors[last])
      invariant forall j: nat {:trigger factors[j]} | j < last :: Spec.FactorOf(factors[j]).clean
      invariant product == Spec.Product(factors[..last])
      invariant warnings == multiset(factors[..last])["0"]
    {
      assert factors[..last + 1][..last] == factors[..last];
      assert factors[..last + 1] == factors[..last] + [factors[last]];
      product := product * factor.value;
      if factors[last] == "0" {
        warnings := warnings + 1;
      }
      last := last + 1;
      factor := ReadFactor(factors[last]);
    }
    if !factor.clean && factor.value <= Spec.Largest {
      reading := Spec.Broken(if last == 0 then factor.value else 0);
      warnings := 0;
    } else {
      assert factors[..last + 1][..last] == factors[..last];
      product := product * factor.value;
      reading := if product > Spec.Largest then Spec.TooLarge else Spec.Fits(product);
    }
    assert Spec.NumberReadAt(text, reading, warnings, factors, last);
  }

  // The diagnostic for the first symbol that GNU does not know.
  method CheckSymbols(name: string, value: string, io: BenchIO.IO) returns (fault: Bytes)
    ensures Spec.SymbolFault(name, value, fault)
  {
    var parts := Split(value, ',');
    var symbols := Spec.Symbols(name);
    var k := 0;
    while k < |parts| && parts[k] in symbols
      invariant 0 <= k <= |parts|
      invariant forall j: nat | j < k :: parts[j] in symbols
    {
      k := k + 1;
    }
    if k < |parts| {
      var quoted := io.QuoteArgument(Utf8.Encode(parts[k]));
      fault := Spec.UsageText(Utf8.Encode(Spec.SymbolRefusal(name)) + ": " + quoted);
      assert parts[k] in parts;
    } else {
      fault := [];
      assert forall part | part in parts :: part in symbols;
    }
  }

  method ReadOperand(operand: string, io: BenchIO.IO) returns (warnings: nat, fault: Bytes)
    ensures Spec.OperandRead(operand, warnings, fault)
  {
    warnings := 0;
    if '=' !in operand {
      var quoted := io.QuoteafPath(operand);
      fault := Spec.UnknownOperandText(quoted);
      return;
    }
    var name, value := Divide(operand);
    if name == "if" || name == "of" {
      fault := [];
    } else if Spec.Symbols(name) != [] {
      fault := CheckSymbols(name, value, io);
    } else {
      var reading;
      reading, warnings := ReadNumber(value);
      if Spec.TakesNumber(name) {
        var quoted := io.QuoteafPath(value);
        fault := Spec.NumberFault(quoted, name, reading);
      } else {
        var quoted := io.QuoteafPath(operand);
        fault := Spec.UnknownOperandText(quoted);
      }
    }
    assert Spec.OperandAt(operand, warnings, fault, name, value);
  }

  method ListsSymbol(operand: string, name: string, symbol: string) returns (found: bool)
    ensures found <==> Spec.Lists(operand, name, symbol)
  {
    if name + "=" <= operand {
      var value := operand[|name| + 1..];
      assert operand == name + "=" + value;
      var parts := Split(value, ',');
      Proof.ListsOne(operand, name, symbol, value, parts);
      found := symbol in parts;
    } else {
      found := false;
    }
  }

  method ListedIn(operands: seq<string>, name: string, symbol: string) returns (found: bool)
    ensures found <==> Spec.Listed(operands, name, symbol)
  {
    hide Spec.Lists;
    found := false;
    for k := 0 to |operands|
      invariant found <==> exists j: nat | j < k :: Spec.Lists(operands[j], name, symbol)
    {
      var here := ListsSymbol(operands[k], name, symbol);
      found := found || here;
    }
  }

  // The value of the last `name` operand.
  method LastOf(operands: seq<string>, name: string) returns (found: bool, value: string)
    ensures found <==> Spec.Given(operands, name)
    ensures found ==> Spec.LastValue(operands, name, value)
  {
    var k := |operands|;
    while k > 0 && !(name + "=" <= operands[k - 1])
      invariant 0 <= k <= |operands|
      invariant forall j: nat | k <= j < |operands| :: !(name + "=" <= operands[j])
    {
      k := k - 1;
    }
    found := k > 0;
    value := "";
    if found {
      value := operands[k - 1][|name| + 1..];
      assert Spec.Assigns(operands[k - 1], name, value);
    } else {
      forall j: nat, other: string | j < |operands| && Spec.Assigns(operands[j], name, other)
        ensures false
      {
        assert name + "=" <= operands[j];
      }
    }
  }

  method CombinationFault(operands: seq<string>, io: BenchIO.IO) returns (fault: Bytes)
    ensures fault == Spec.CombinationFault(operands)
  {
    hide Spec.Listed, Spec.Given;
    var fullblock := ListedIn(operands, "oflag", "fullblock");
    var ascii := ListedIn(operands, "conv", "ascii");
    var ebcdic := ListedIn(operands, "conv", "ebcdic");
    var ibm := ListedIn(operands, "conv", "ibm");
    var block := ListedIn(operands, "conv", "block");
    var unblock := ListedIn(operands, "conv", "unblock");
    var lcase := ListedIn(operands, "conv", "lcase");
    var ucase := ListedIn(operands, "conv", "ucase");
    var excl := ListedIn(operands, "conv", "excl");
    var nocreat := ListedIn(operands, "conv", "nocreat");
    var directIn := ListedIn(operands, "iflag", "direct");
    var uncachedIn := ListedIn(operands, "iflag", "nocache");
    var directOut := ListedIn(operands, "oflag", "direct");
    var uncachedOut := ListedIn(operands, "oflag", "nocache");
    var sized, _ := LastOf(operands, "cbs");
    if fullblock {
      var quoted := io.QuoteArgument(Utf8.Encode("fullblock"));
      fault := Spec.UsageText("invalid output flag: " + quoted);
    } else if (ascii && ebcdic) || (ascii && ibm) || (ebcdic && ibm) {
      fault := "dd: cannot combine any two of {ascii,ebcdic,ibm}\n";
    } else if sized && (block || ebcdic || ibm) && (unblock || ascii) {
      fault := "dd: cannot combine block and unblock\n";
    } else if lcase && ucase {
      fault := "dd: cannot combine lcase and ucase\n";
    } else if excl && nocreat {
      fault := "dd: cannot combine excl and nocreat\n";
    } else if (directIn && uncachedIn) || (directOut && uncachedOut) {
      fault := "dd: cannot combine direct and nocache\n";
    } else {
      fault := [];
    }
  }

  method Scan(operands: seq<string>, io: BenchIO.IO) returns (warnings: Bytes, fault: Bytes)
    ensures Spec.Scanned(operands, warnings, fault)
  {
    hide Spec.OperandRead, Spec.CombinationFault;
    ghost var counts: seq<nat> := [];
    var total: nat := 0;
    warnings := [];
    var k := 0;
    while k < |operands|
      invariant 0 <= k <= |operands| && k == |counts|
      invariant forall j: nat {:trigger counts[j]} | j < |counts| :: Spec.OperandRead(operands[j], counts[j], [])
      invariant total == Spec.Total(counts)
      invariant warnings == Spec.ZeroWarnings(total)
    {
      var count;
      count, fault := ReadOperand(operands[k], io);
      for i := 0 to count
        invariant warnings == Spec.ZeroWarnings(total + i)
      {
        warnings := warnings + Spec.ZeroWarning;
      }
      if fault != [] {
        assert Spec.ScannedAt(operands, warnings, fault, counts);
        return;
      }
      assert (counts + [count])[..k] == counts;
      counts := counts + [count];
      total := total + count;
      k := k + 1;
    }
    fault := CombinationFault(operands, io);
    assert Spec.ScannedAt(operands, warnings, fault, counts);
  }

  // Left-out operands

  method IsLeftOut(operand: string) returns (out: bool)
    ensures out <==> Spec.LeftOut(operand)
  {
    if '=' !in operand {
      forall name: string, value: string | Spec.Assigns(operand, name, value)
        ensures false
      {
        assert operand[|name|] == '=';
      }
      return false;
    }
    var name, value := Divide(operand);
    forall other: string, rest: string | '=' !in other && Spec.Assigns(operand, other, rest)
      ensures other == name && rest == value
    {
      Proof.AssignsUnique(operand, name, value, other, rest);
    }
    if name in ["if", "of", "skip", "iseek", "seek", "oseek"] {
      return true;
    }
    if name != "conv" && name != "iflag" && name != "oflag" {
      return false;
    }
    var parts := Split(value, ',');
    forall others: seq<string> | Spec.Parts(value, ',', others)
      ensures others == parts
    {
      Proof.PartsUnique(value, ',', parts, others);
    }
    var implemented := Spec.Implemented(name);
    var k := 0;
    while k < |parts| && parts[k] in implemented
      invariant 0 <= k <= |parts|
      invariant forall j: nat | j < k :: parts[j] in implemented
    {
      k := k + 1;
    }
    out := k < |parts|;
    if out {
      assert parts[k] in parts;
    } else {
      assert forall part | part in parts :: part in implemented;
    }
  }

  method IsSilent(operands: seq<string>) returns (silent: bool)
    ensures silent <==> Spec.Silent(operands)
  {
    var found, value := LastOf(operands, "status");
    if !found {
      forall other: string | Spec.LastValue(operands, "status", other)
        ensures false
      {
      }
      return false;
    }
    var parts := Split(value, ',');
    forall other: string, others: seq<string> |
      Spec.LastValue(operands, "status", other) && Spec.Parts(other, ',', others)
      ensures others == parts
    {
      Proof.LastValueUnique(operands, "status", value, other);
      Proof.PartsUnique(value, ',', parts, others);
    }
    silent := parts[|parts| - 1] == "none";
  }

  method FindRefusal(operands: seq<string>, io: BenchIO.IO) returns (text: Bytes)
    ensures Spec.Refusal(operands, text)
  {
    hide Spec.LeftOut, Spec.Silent;
    var k := 0;
    while k < |operands|
      invariant 0 <= k <= |operands|
      invariant forall j: nat | j < k :: !Spec.LeftOut(operands[j])
    {
      var out := IsLeftOut(operands[k]);
      if out {
        var quoted := io.QuoteafPath(operands[k]);
        text := CliText.NotSupportedText("dd", "operand " + quoted);
        return;
      }
      k := k + 1;
    }
    var silent := IsSilent(operands);
    text := if silent then [] else CliText.NotSupportedText("dd", "copying without 'status=none'");
  }

  // Settings

  method Number(operands: seq<string>, name: string, otherwise: int, ghost counts: seq<nat>) returns (n: int)
    requires |counts| == |operands|
    requires forall k: nat {:trigger counts[k]} | k < |counts| :: Spec.OperandRead(operands[k], counts[k], [])
    requires name in ["ibs", "obs", "bs"] && Spec.Least(name) <= otherwise <= Spec.Most(name)
    ensures Spec.Setting(operands, name, otherwise, n) && Spec.Least(name) <= n <= Spec.Most(name)
  {
    hide Spec.OperandRead, Spec.NumberRead;
    var found, value := LastOf(operands, name);
    if !found {
      return otherwise;
    }
    var reading, warnings := ReadNumber(value);
    Proof.AcceptedNumber(operands, counts, name, value, reading, warnings);
    n := reading.n;
  }

  method CountOf(operands: seq<string>, ghost counts: seq<nat>) returns (count: int, countBytes: bool)
    requires |counts| == |operands|
    requires forall k: nat {:trigger counts[k]} | k < |counts| :: Spec.OperandRead(operands[k], counts[k], [])
    ensures Spec.Counted(operands, count, countBytes)
  {
    hide Spec.OperandRead, Spec.NumberRead, Spec.Listed;
    var flag := ListedIn(operands, "iflag", "count_bytes");
    var found, value := LastOf(operands, "count");
    if !found {
      return -1, flag;
    }
    var reading, warnings := ReadNumber(value);
    Proof.AcceptedNumber(operands, counts, "count", value, reading, warnings);
    count := if reading.n == Spec.Largest then -1 else reading.n;
    countBytes := 'B' in value || flag;
  }

  method Configure(operands: seq<string>, ghost counts: seq<nat>) returns (config: Spec.Config)
    requires |counts| == |operands|
    requires forall k: nat {:trigger counts[k]} | k < |counts| :: Spec.OperandRead(operands[k], counts[k], [])
    ensures Spec.Configured(operands, config)
  {
    hide Spec.OperandRead, Spec.Setting, Spec.Counted, Spec.Listed, Spec.Given;
    var both, _ := LastOf(operands, "bs");
    var ibs, obs;
    if both {
      ibs := Number(operands, "bs", 512, counts);
      obs := ibs;
    } else {
      ibs := Number(operands, "ibs", 512, counts);
      obs := Number(operands, "obs", 512, counts);
    }
    var lower := ListedIn(operands, "conv", "lcase");
    var upper := ListedIn(operands, "conv", "ucase");
    var swab := ListedIn(operands, "conv", "swab");
    var padded := ListedIn(operands, "conv", "sync");
    var fullblock := ListedIn(operands, "iflag", "fullblock");
    var count, countBytes := CountOf(operands, counts);
    config := Spec.Config(ibs, obs, both && !lower && !upper && !swab, fullblock, lower, upper, swab, padded,
                          count, countBytes);
  }

  // Conversions

  function Render(config: Spec.Config, data: Bytes): Bytes
  {
    seq(|data|, i requires 0 <= i < |data| => Spec.CaseByte(config, data[Spec.SourceIndex(i, |data|, config.swab)]))
  }

  function RenderSlice(config: Spec.Config, data: Bytes, start: nat, end: nat): Bytes
    requires start <= end <= |data|
    ensures RenderSlice(config, data, start, end) == Render(config, data)[start..end]
  {
    seq(end - start, i requires 0 <= i < end - start =>
      Spec.CaseByte(config, data[Spec.SourceIndex(start + i, |data|, config.swab)]))
  }

  function Pad(config: Spec.Config, data: Bytes): Bytes
    requires |data| <= config.ibs
    ensures Spec.Padded(config, data, Pad(config, data))
  {
    if data == [] || !config.sync then data
    else data + seq(config.ibs - |data|, i => '\0')
  }

  // Copying

  lemma RenderPrefix(config: Spec.Config, a: Bytes, b: Bytes, length: nat)
    requires |a| <= |b| && b[..|a|] == a
    requires length <= Spec.Ready(|a|, config.swab)
    ensures Render(config, a)[..length] == Render(config, b)[..length]
  {
    forall i: nat | i < length
      ensures Render(config, a)[i] == Render(config, b)[i]
    {
      assert Spec.SourceIndex(i, |a|, config.swab) == Spec.SourceIndex(i, |b|, config.swab);
    }
  }

  method ReadBlock(io: BenchIO.IO, limit: nat, fullblock: bool) returns (data: Bytes, err: int)
    requires 0 < limit <= 9223372036854775806
    modifies io.stdinRegion
    ensures Spec.BlockResult(old(io.stdin()), io.trustedStreams(), limit, fullblock) == (Spec.Block(data, err), io.stdin())
    ensures 0 <= err && |data| <= limit
    ensures err != 0 ==> data == []
    ensures err == 0 && data != [] && (fullblock ==> |data| == limit) ==>
              |io.stdin().bytes| < |old(io.stdin().bytes)|
  {
    ghost var before := io.stdin();
    ghost var streams := io.trustedStreams();
    data := [];
    err := 0;
    ghost var whole := Spec.BlockResult(before, streams, limit, fullblock);
    assert [] + whole.0.data == whole.0.data;
    while true
      invariant |data| < limit
      invariant |io.stdin().bytes| + |data| <= |before.bytes|
      invariant !fullblock ==> data == []
      invariant var rest := Spec.BlockResult(io.stdin(), streams, limit - |data|, fullblock);
                Spec.BlockResult(before, streams, limit, fullblock) ==
                (if rest.0.err != 0 then rest.0 else Spec.Block(data + rest.0.data, 0), rest.1)
      decreases limit - |data|
    {
      var read := io.ReadStdinChunk(limit - |data|);
      var part := C.ReadResultData(read);
      err := C.ResultErrno(read);
      if err != 0 {
        data := [];
        return;
      }
      if !fullblock || part == [] || limit - |data| <= |part| {
        data := data + part;
        return;
      }
      ghost var rest := Spec.BlockResult(io.stdin(), streams, limit - |data| - |part|, true);
      assert data + (part + rest.0.data) == (data + part) + rest.0.data;
      data := data + part;
    }
  }

  lemma InputAppend(
    config: Spec.Config, streams: TrustedStreamRequest -> TrustedStreamResult,
    before: InputState, middle: InputState, after: InputState,
    records: seq<Spec.Block>, states: seq<InputState>, data: Bytes, cuts: seq<nat>,
    record: Spec.Block, padded: Bytes
  )
    requires Spec.InputPartition(config, streams, before, middle, records, states, data, cuts)
    requires forall i: nat | i < |records| :: !Spec.Ends(config, records[i], i)
    requires Spec.CountAllows(config, |records|)
    requires 0 < Spec.ReadLimit(config, |records|) <= 9223372036854775806
    requires Spec.BlockResult(middle, streams, Spec.ReadLimit(config, |records|), config.fullblock) == (record, after)
    requires Spec.Padded(config, record.data, padded)
    ensures Spec.InputPartition(config, streams, before, after, records + [record], states + [after],
                                data + padded, cuts + [|data + padded|])
  {
    reveal Spec.InputAt();
    forall i: nat | i < |records| + 1
      ensures Spec.InputAt(config, streams, records + [record], states + [after],
                           data + padded, cuts + [|data + padded|], i)
    {
      if i < |records| {
        assert Spec.InputAt(config, streams, records, states, data, cuts, i);
        assert (data + padded)[cuts[i]..cuts[i + 1]] == data[cuts[i]..cuts[i + 1]];
      } else {
        assert (data + padded)[|data|..] == padded;
      }
    }
  }

  lemma OutputExtend(
    config: Spec.Config, streams: TrustedStreamRequest -> TrustedStreamResult,
    before: Bytes, after: Bytes, records: seq<Spec.Block>, dataCuts: seq<nat>,
    data: Bytes, added: Bytes, record: Spec.Block,
    writes: seq<Spec.Write>, states: seq<Bytes>, cuts: seq<nat>
  )
    requires Spec.OutputPartition(config, streams, before, after, records, dataCuts,
                                  Render(config, data), writes, states, cuts)
    requires forall j: nat | j < |writes| :: !writes[j].final
    requires |writes| == 0 || writes[|writes| - 1].err == 0
    requires cuts[|writes|] <= Spec.Ready(|data|, config.swab)
    requires forall i: nat | i < |dataCuts| :: dataCuts[i] <= |data|
    ensures Spec.OutputPartition(config, streams, before, after, records + [record], dataCuts + [|data + added|],
                                 Render(config, data + added), writes, states, cuts)
  {
    reveal Spec.OutputAt();
    RenderPrefix(config, data, data + added, cuts[|writes|]);
    forall j: nat | j < |writes|
      ensures Spec.OutputAt(config, streams, records + [record], dataCuts + [|data + added|],
                            Render(config, data + added), writes, states, cuts, j)
    {
      assert Spec.OutputAt(config, streams, records, dataCuts, Render(config, data), writes, states, cuts, j);
      assert Render(config, data)[cuts[j]..cuts[j + 1]] ==
             Render(config, data)[..cuts[|writes|]][cuts[j]..cuts[j + 1]];
      assert Render(config, data + added)[cuts[j]..cuts[j + 1]] ==
             Render(config, data + added)[..cuts[|writes|]][cuts[j]..cuts[j + 1]];
    }
  }

  lemma OutputAppend(
    config: Spec.Config, streams: TrustedStreamRequest -> TrustedStreamResult,
    before: Bytes, middle: Bytes, after: Bytes,
    records: seq<Spec.Block>, dataCuts: seq<nat>, output: Bytes,
    writes: seq<Spec.Write>, states: seq<Bytes>, cuts: seq<nat>, write: Spec.Write
  )
    requires Spec.OutputPartition(config, streams, before, middle, records, dataCuts, output, writes, states, cuts)
    requires |writes| == 0 || writes[|writes| - 1].err == 0
    requires forall j: nat | j < |writes| :: !writes[j].final
    requires Spec.OutputAt(config, streams, records, dataCuts, output,
                           writes + [write], states + [after], cuts + [write.end], |writes|)
    ensures Spec.OutputPartition(config, streams, before, after, records, dataCuts, output,
                                 writes + [write], states + [after], cuts + [write.end])
  {
    reveal Spec.OutputAt();
    forall j: nat | j < |writes| + 1
      ensures Spec.OutputAt(config, streams, records, dataCuts, output,
                            writes + [write], states + [after], cuts + [write.end], j)
    {
      if j < |writes| {
        assert Spec.OutputAt(config, streams, records, dataCuts, output, writes, states, cuts, j);
      }
    }
  }

  method EmitSlice(
    config: Spec.Config, io: BenchIO.IO, data: Bytes, start: nat, end: nat, final: bool,
    ghost preOut: Bytes, ghost records: seq<Spec.Block>, ghost dc: seq<nat>,
    ghost writes: seq<Spec.Write>, ghost outs: seq<Bytes>, ghost oc: seq<nat>
  ) returns (err: int, ghost observation: Spec.Write)
    requires Spec.OutputPartition(config, io.trustedStreams(), preOut, io.stdout(), records, dc, Render(config, data),
                                  writes, outs, oc)
    requires start == oc[|writes|]
    requires |writes| == 0 || writes[|writes| - 1].err == 0
    requires forall j: nat | j < |writes| :: !writes[j].final
    requires Spec.WriteBoundary(config, records, dc, |data|, |writes|, start, end, |records|, final)
    modifies io.stdoutRegion
    ensures observation.err == err && observation.end == end &&
            observation.readCount == |records| && observation.final == final
    ensures Spec.OutputPartition(config, io.trustedStreams(), preOut, io.stdout(), records, dc, Render(config, data),
                                 writes + [observation], outs + [io.stdout()], oc + [end])
  {
    ghost var beforeWrite := io.stdout();
    var result := io.WriteStdout(RenderSlice(config, data, start, end));
    err := C.ResultErrno(result);
    observation := Spec.Write(end, |records|, final, C.WriteResultCommitted(result), err);
    assert Spec.OutputAt(config, io.trustedStreams(), records, dc, Render(config, data),
                         writes + [observation], outs + [io.stdout()], oc + [end], |writes|) by {
      reveal Spec.OutputAt();
    }
    OutputAppend(config, io.trustedStreams(), preOut, beforeWrite, io.stdout(), records, dc,
                 Render(config, data), writes, outs, oc, observation);
  }

  method FlushFull(
    config: Spec.Config, io: BenchIO.IO, data: Bytes, start: nat,
    ghost preOut: Bytes, ghost records: seq<Spec.Block>, ghost dc: seq<nat>,
    ghost oldWrites: seq<Spec.Write>, ghost oldOuts: seq<Bytes>, ghost oldCuts: seq<nat>
  ) returns (submitted: nat, err: int, ghost writes: seq<Spec.Write>, ghost outs: seq<Bytes>, ghost oc: seq<nat>)
    requires !Spec.Direct(config) && |records| > 0 && |dc| == |records| + 1
    requires Spec.OutputPartition(config, io.trustedStreams(), preOut, io.stdout(), records, dc, Render(config, data),
                                  oldWrites, oldOuts, oldCuts)
    requires start == oldCuts[|oldWrites|] && start <= Spec.Ready(|data|, config.swab)
    requires start == |oldWrites| * config.obs
    requires Spec.Ready(dc[|records| - 1], config.swab) < start + config.obs
    requires dc[|records|] == |data|
    requires |oldWrites| == 0 || oldWrites[|oldWrites| - 1].err == 0
    requires forall j: nat | j < |oldWrites| :: !oldWrites[j].final
    modifies io.stdoutRegion
    ensures Spec.OutputPartition(config, io.trustedStreams(), preOut, io.stdout(), records, dc, Render(config, data),
                                 writes, outs, oc)
    ensures submitted == oc[|writes|] && submitted <= Spec.Ready(|data|, config.swab)
    ensures submitted == |writes| * config.obs
    ensures err == (if |writes| == 0 then 0 else writes[|writes| - 1].err)
    ensures forall j: nat | j < |writes| :: !writes[j].final
    ensures err == 0 ==> Spec.Ready(|data|, config.swab) < submitted + config.obs
    ensures err != 0 ==> |writes| > 0 && writes[|writes| - 1].readCount == |records|
  {
    submitted := start;
    err := 0;
    writes, outs, oc := oldWrites, oldOuts, oldCuts;
    while submitted + config.obs <= Spec.Ready(|data|, config.swab) && err == 0
      invariant Spec.OutputPartition(config, io.trustedStreams(), preOut, io.stdout(), records, dc, Render(config, data),
                                     writes, outs, oc)
      invariant submitted == oc[|writes|] && submitted <= Spec.Ready(|data|, config.swab)
      invariant submitted == |writes| * config.obs
      invariant Spec.Ready(dc[|records| - 1], config.swab) < submitted + config.obs
      invariant forall j: nat | j < |writes| :: !writes[j].final
      invariant err == (if |writes| == 0 then 0 else writes[|writes| - 1].err)
      invariant err != 0 ==> |writes| > 0 && writes[|writes| - 1].readCount == |records|
      decreases |data| - submitted
    {
      var end := submitted + config.obs;
      var error, observation := EmitSlice(config, io, data, submitted, end, false, preOut, records, dc, writes, outs, oc);
      err := error;
      writes := writes + [observation];
      outs := outs + [io.stdout()];
      oc := oc + [end];
      submitted := end;
    }
  }

  method {:isolate_assertions} ReadAndAppend(
    config: Spec.Config, io: BenchIO.IO, data: Bytes, ordinal: nat,
    ghost preIn: InputState, ghost preOut: Bytes,
    ghost records: seq<Spec.Block>, ghost ins: seq<InputState>, ghost dc: seq<nat>,
    ghost writes: seq<Spec.Write>, ghost outs: seq<Bytes>, ghost oc: seq<nat>
  ) returns (block: Bytes, padded: Bytes, err: int)
    requires ordinal == |records| && Spec.CountAllows(config, ordinal)
    requires Spec.InputPartition(config, io.trustedStreams(), preIn, io.stdin(), records, ins, data, dc)
    requires Spec.OutputPartition(config, io.trustedStreams(), preOut, io.stdout(), records, dc, Render(config, data),
                                  writes, outs, oc)
    requires forall i: nat | i < |records| :: !Spec.Ends(config, records[i], i)
    requires forall j: nat | j < |writes| :: !writes[j].final
    requires |writes| == 0 || writes[|writes| - 1].err == 0
    requires oc[|writes|] <= Spec.Ready(|data|, config.swab)
    requires forall i: nat | i < |dc| :: dc[i] <= |data|
    modifies io.stdinRegion
    ensures Spec.InputPartition(config, io.trustedStreams(), preIn, io.stdin(),
                                records + [Spec.Block(block, err)], ins + [io.stdin()], data + padded,
                                dc + [|data + padded|])
    ensures Spec.OutputPartition(config, io.trustedStreams(), preOut, io.stdout(),
                                 records + [Spec.Block(block, err)], dc + [|data + padded|],
                                 Render(config, data + padded), writes, outs, oc)
    ensures Spec.Padded(config, block, padded)
    ensures 0 <= err && |block| <= config.ibs
    ensures err != 0 ==> block == []
    ensures !Spec.Ends(config, Spec.Block(block, err), ordinal) ==> |io.stdin().bytes| < |old(io.stdin().bytes)|
  {
    var limit := Spec.ReadLimit(config, ordinal);
    assert 0 < limit <= config.ibs;
    ghost var previousIn := io.stdin();
    var input, error := ReadBlock(io, limit, config.fullblock);
    block, err := input, error;
    padded := Pad(config, block);
    InputAppend(config, io.trustedStreams(), preIn, previousIn, io.stdin(), records, ins,
                data, dc, Spec.Block(block, err), padded);
    OutputExtend(config, io.trustedStreams(), preOut, io.stdout(), records, dc, data, padded,
                 Spec.Block(block, err), writes, outs, oc);
  }

  // The progress of the copy loop, packaged so that its sequence bounds are not checked again at every step.
  opaque ghost predicate LoopProgress(
    config: Spec.Config, data: Bytes, ordinal: nat, submitted: nat,
    records: seq<Spec.Block>, dc: seq<nat>, writes: seq<Spec.Write>, oc: seq<nat>,
    readErr: int, writeErr: int, buffered: bool, done: bool
  )
  {
    |dc| == |records| + 1 && |oc| == |writes| + 1 &&
    ordinal == |records| && submitted == oc[|writes|] && dc[|records|] == |data| &&
    (forall i: nat | i < |dc| :: dc[i] <= |data|) &&
    (Spec.Direct(config) ==> !config.swab) &&
    (forall j: nat | j < |writes| :: !writes[j].final) &&
    readErr == (if ordinal == 0 then 0 else records[ordinal - 1].err) &&
    writeErr == (if |writes| == 0 then 0 else writes[|writes| - 1].err) &&
    (writeErr != 0 ==> buffered == Spec.BufferedFailure(config, writes)) &&
    (!done ==> (readErr == 0 && writeErr == 0 &&
                (forall i: nat | i < ordinal :: !Spec.Ends(config, records[i], i)))) &&
    (done ==> Spec.InputEnded(config, records) || writeErr != 0) &&
    (writeErr != 0 ==> |writes| > 0 && writes[|writes| - 1].readCount == ordinal) &&
    (!Spec.Direct(config) ==> submitted == |writes| * config.obs) &&
    (writeErr == 0 ==> (
         if Spec.Direct(config) then submitted == |data|
         else submitted <= Spec.Ready(|data|, config.swab) < submitted + config.obs))
  }

  // Writes what is left of the output and reports what went wrong.
  method {:isolate_assertions} FinishCopy(
    config: Spec.Config, io: BenchIO.IO, data: Bytes, initialSubmitted: nat,
    readErr: int, initialWriteErr: int, initialBuffered: bool, warnings: Bytes, closing: Bytes,
    ghost ordinal: nat, ghost done: bool, ghost preIn: InputState, ghost preOut: Bytes,
    ghost records: seq<Spec.Block>, ghost ins: seq<InputState>, ghost dc: seq<nat>,
    ghost initialWrites: seq<Spec.Write>, ghost initialOuts: seq<Bytes>, ghost initialCuts: seq<nat>
  ) returns (exit: int)
    requires Spec.InputPartition(config, io.trustedStreams(), preIn, io.stdin(), records, ins, data, dc)
    requires Spec.OutputPartition(config, io.trustedStreams(), preOut, io.stdout(), records, dc,
                                  Render(config, data), initialWrites, initialOuts, initialCuts)
    requires LoopProgress(config, data, ordinal, initialSubmitted, records, dc, initialWrites, initialCuts,
                          readErr, initialWriteErr, initialBuffered, done)
    requires initialWriteErr == 0 ==> Spec.InputEnded(config, records)
    modifies io.stdoutRegion, io.stderrRegion
    ensures Spec.Copied(config, io.trustedStreams(), closing, warnings, preIn, io.stdin(), preOut, io.stdout(),
                        old(io.stderr()), io.stderr(), exit)
  {
    reveal LoopProgress();
    ghost var streams := io.trustedStreams();
    var submitted := initialSubmitted;
    var writeErr := initialWriteErr;
    var buffered := initialBuffered;
    ghost var writes, outs, oc := initialWrites, initialOuts, initialCuts;
    if writeErr == 0 && !Spec.Direct(config) && submitted < |data| {
      assert |data| - submitted <= config.obs;
      var error, observation := EmitSlice(config, io, data, submitted, |data|, true, preOut, records, dc,
                                          writes, outs, oc);
      writeErr := error;
      buffered := |data| % config.obs == 0;
      writes := writes + [observation];
      outs := outs + [io.stdout()];
      oc := oc + [|data|];
      submitted := |data|;
    }
    ghost var output := Render(config, data);
    assert Spec.CopyRelation(config, streams, preIn, io.stdin(), preOut, io.stdout(),
                             data, output, records, ins, dc, writes, outs, oc, readErr, writeErr);
    assert Spec.Transformed(config, data, output);
    var readText: Bytes := [];
    if readErr != 0 {
      var reason := io.GetCLocaleErrnoText(readErr);
      readText := "dd: error reading 'standard input': " + Utf8.Encode(reason) + "\n";
    }
    assert readText == Spec.ReadErrorText(readErr);
    var writeText: Bytes := [];
    if writeErr != 0 {
      var reason := io.GetCLocaleErrnoText(writeErr);
      writeText := (if buffered then "dd: writing to 'standard output': " else "dd: error writing 'standard output': ") +
      Utf8.Encode(reason) + "\n";
    }
    assert writeText == Spec.WriteErrorOf(writeErr, Spec.BufferedFailure(config, writes));
    var diagnostics := warnings + readText + writeText + closing;
    var committed: nat, stderrErr := 0, 0;
    if diagnostics != [] {
      var result := io.WriteStderr(diagnostics);
      committed, stderrErr := C.WriteResultCommitted(result), C.ResultErrno(result);
    }
    exit := if readErr == 0 && writeErr == 0 && closing == [] && stderrErr == 0 then 0 else 1;
    assert StderrWritten(old(io.stderr()), streams, io.stderr(), diagnostics, committed, stderrErr);
  }

  method {:isolate_assertions} Copy(config: Spec.Config, warnings: Bytes, closing: Bytes, io: BenchIO.IO)
    returns (exit: int)
    modifies io.stdinRegion, io.stdoutRegion, io.stderrRegion
    ensures Spec.Copied(config, io.trustedStreams(), closing, warnings, old(io.stdin()), io.stdin(),
                        old(io.stdout()), io.stdout(), old(io.stderr()), io.stderr(), exit)
  {
    reveal LoopProgress();
    ghost var preIn := io.stdin();
    ghost var preOut := io.stdout();
    ghost var streams := io.trustedStreams();
    var data: Bytes := [];
    var submitted: nat := 0;
    var readErr, writeErr := 0, 0;
    var buffered := false;
    var done := false;
    ghost var records: seq<Spec.Block> := [];
    ghost var ins := [preIn];
    ghost var dc: seq<nat> := [0];
    ghost var writes: seq<Spec.Write> := [];
    ghost var outs := [preOut];
    ghost var oc: seq<nat> := [0];
    var ordinal: nat := 0;
    while !done && Spec.CountAllows(config, ordinal)
      modifies io.stdinRegion, io.stdoutRegion
      invariant Spec.InputPartition(config, streams, preIn, io.stdin(), records, ins, data, dc)
      invariant Spec.OutputPartition(config, streams, preOut, io.stdout(), records, dc, Render(config, data),
                                     writes, outs, oc)
      invariant LoopProgress(config, data, ordinal, submitted, records, dc, writes, oc,
                             readErr, writeErr, buffered, done)
      decreases !done, |io.stdin().bytes|
    {
      var block, padded, err := ReadAndAppend(config, io, data, ordinal,
                                              preIn, preOut, records, ins, dc, writes, outs, oc);
      data := data + padded;
      records := records + [Spec.Block(block, err)];
      ins := ins + [io.stdin()];
      dc := dc + [|data|];
      ordinal := ordinal + 1;
      readErr := err;
      done := Spec.Ends(config, Spec.Block(block, err), ordinal - 1);
      if Spec.Direct(config) {
        if padded != [] {
          var error, observation := EmitSlice(config, io, data, submitted, |data|, false, preOut, records, dc,
                                              writes, outs, oc);
          writeErr := error;
          buffered := false;
          writes := writes + [observation];
          outs := outs + [io.stdout()];
          oc := oc + [|data|];
          submitted := |data|;
        }
      } else {
        var next, error, nextWrites, nextOuts, nextCuts := FlushFull(config, io, data, submitted, preOut, records, dc,
                                                                     writes, outs, oc);
        submitted, writeErr := next, error;
        writes, outs, oc := nextWrites, nextOuts, nextCuts;
        buffered := writeErr != 0;
      }
      if writeErr != 0 {
        done := true;
      }
    }
    assert writeErr == 0 ==> Spec.InputEnded(config, records);
    exit := FinishCopy(config, io, data, submitted, readErr, writeErr, buffered, warnings, closing,
                       ordinal, done, preIn, preOut, records, ins, dc, writes, outs, oc);
  }

  // What GNU prints when it closes a standard stream that was closed already.
  method ClosingText(io: BenchIO.IO) returns (closing: Bytes)
    ensures closing == Spec.ClosingText(
                         C.ObservedStandardFileResultFields(
                           io.stdin(), io.stdout(), io.stderr(), io.trustedStreams(), StandardInput),
                         C.ObservedStandardFileResultFields(
                           io.stdin(), io.stdout(), io.stderr(), io.trustedStreams(), StandardOutput))
  {
    var stdinFile := io.GetStandardFile(StandardInput);
    var stdoutFile := io.GetStandardFile(StandardOutput);
    var reason := io.GetCLocaleErrnoText(Errnos.EBADF);
    closing := [];
    if stdinFile.Err? && C.IOErrorErrno(stdinFile.e) == Errnos.EBADF {
      closing := "dd: closing input file 'standard input': " + Utf8.Encode(reason) + "\n";
    } else if stdoutFile.Err? && C.IOErrorErrno(stdoutFile.e) == Errnos.EBADF {
      closing := "dd: closing output file 'standard output': " + Utf8.Encode(reason) + "\n";
    }
  }

  // Prints a report of the runs that do not copy.
  method Print(report: Report, io: BenchIO.IO) returns (exit: int)
    modifies io.stdoutRegion, io.stderrRegion
    ensures Emitted(io, report, Spec.OnWriteError, exit)
  {
    var output := Output(report.parts);
    var committed: nat, outErr := 0, 0;
    var reason := "";
    if output != [] {
      var result := io.WriteStdout(output);
      committed, outErr := C.WriteResultCommitted(result), C.ResultErrno(result);
      reason := io.GetCLocaleErrnoText(outErr);
    }
    var errors := ErrorOutput(report.parts, Spec.OnWriteError, committed, outErr, reason);
    var errCommitted: nat, errErr := 0, 0;
    if errors != [] {
      var result := io.WriteStderr(errors);
      errCommitted, errErr := C.WriteResultCommitted(result), C.ResultErrno(result);
    }
    exit := if outErr != 0 || errErr != 0 then Spec.OnWriteError.exit else report.exit;
    assert StdoutWritten(old(io.stdout()), io.trustedStreams(), io.stdout(), output, committed, outErr);
    assert StderrWritten(old(io.stderr()), io.trustedStreams(), io.stderr(),
                         ErrorOutput(report.parts, Spec.OnWriteError, committed, outErr,
                                     C.CLocaleErrnoTextResult(outErr)),
                         errCommitted, errErr);
  }

  method RunCore(raw: DdCmdRaw, io: BenchIO.IO) returns (exit: int)
    modifies io.stdinRegion, io.stdoutRegion, io.stderrRegion
    ensures Spec.Spec(raw, io, exit)
  {
    hide Spec.Scanned, Spec.Refusal, Spec.Configured, Spec.Copied, Spec.ClosingText, Spec.HelpText, Spec.VersionText;
    if !raw.mode.Copy? {
      exit := Print(Printed(Utf8.Encode(if raw.mode.Help? then Spec.HelpText else Spec.VersionText), 0), io);
      return;
    }
    var warnings, fault := Scan(raw.operands, io);
    if fault != [] {
      exit := Print(Rejected(warnings + fault, 1), io);
      assert Spec.Scanned(raw.operands, warnings, fault);
      return;
    }
    ghost var counts := Proof.ScannedClean(raw.operands, warnings);
    var refusal := FindRefusal(raw.operands, io);
    if refusal != [] {
      exit := Print(Rejected(warnings + refusal, 1), io);
      assert Spec.Scanned(raw.operands, warnings, fault) && Spec.Refusal(raw.operands, refusal);
      return;
    }
    var config := Configure(raw.operands, counts);
    var closing := ClosingText(io);
    exit := Copy(config, warnings, closing, io);
    assert Spec.Scanned(raw.operands, warnings, fault) && Spec.Refusal(raw.operands, refusal);
    assert Spec.Configured(raw.operands, config);
  }
}
