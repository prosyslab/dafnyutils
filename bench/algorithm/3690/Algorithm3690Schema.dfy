include "../../core/CliTypes.dfy"

module Algorithm3690Schema {
  import CliTypes

  datatype Algorithm3690CmdRaw = Algorithm3690CmdRaw(parsed: bool, h: int, m: int, s: int, t1: int, t2: int)

  method Schema() returns (schema: CliTypes.CliSchema)
  {
    schema := CliTypes.CliSchema([]);
  }

  predicate Whitespace(ch: char)
  {
    ch in {' ', '\t', '\r', '\n'} || ch as int == 11 || ch as int == 12
  }

  method Tokens(input: string) returns (tokens: seq<string>)
  {
    tokens := [];
    var i := 0;
    while i < |input|
      invariant 0 <= i <= |input|
      decreases |input| - i
    {
      if Whitespace(input[i]) {
        i := i + 1;
      } else {
        var start := i;
        i := i + 1;
        while i < |input| && !Whitespace(input[i])
          invariant 0 <= start < i <= |input|
          decreases |input| - i
        {
          i := i + 1;
        }
        tokens := tokens + [input[start..i]];
      }
    }
  }

  method Integer(token: string) returns (value: int, ok: bool)
  {
    value := 0;
    ok := false;
    var negative := |token| > 0 && token[0] == '-';
    var start := if |token| > 0 && token[0] in {'-', '+'} then 1 else 0;
    if start == |token| { return; }
    var i := start;
    while i < |token|
      invariant 0 <= i <= |token|
      decreases |token| - i
    {
      if token[i] < '0' || token[i] > '9' { return; }
      value := value * 10 + (token[i] as int) - ('0' as int);
      i := i + 1;
    }
    if negative { value := -value; }
    ok := true;
  }

  method Integers(tokens: seq<string>) returns (values: seq<int>, ok: bool)
  {
    values := [];
    ok := true;
    var i := 0;
    while i < |tokens|
      invariant 0 <= i <= |tokens|
      decreases |tokens| - i
    {
      var value, valid := Integer(tokens[i]);
      values := values + [value];
      ok := ok && valid;
      i := i + 1;
    }
  }

  method FromInput(input: string) returns (raw: Algorithm3690CmdRaw)
  {
    raw := Algorithm3690CmdRaw(false, 0, 0, 0, 0, 0);
    var tokens := Tokens(input);
    if |tokens| != 5 { return; }
    var h, ok0 := Integer(tokens[0]);
    var m, ok1 := Integer(tokens[1]);
    var s, ok2 := Integer(tokens[2]);
    var t1, ok3 := Integer(tokens[3]);
    var t2, ok4 := Integer(tokens[4]);
    raw := Algorithm3690CmdRaw(ok0 && ok1 && ok2 && ok3 && ok4, h, m, s, t1, t2);
  }
}
