include "../../core/AlgorithmIO.dfy"
include "../../core/CliTypes.dfy"

module Algorithm63Schema {
  import CliTypes
  import opened AlgorithmIO

  datatype Algorithm63CmdRaw = Algorithm63CmdRaw(parsed: bool, n: int, k: int, a: seq<int>)

  method Schema() returns (schema: CliTypes.CliSchema)
  {
    schema := CliTypes.CliSchema([]);
  }

  method FromInput(input: string) returns (raw: Algorithm63CmdRaw)
  {
    raw := Algorithm63CmdRaw(false, 0, 0, []);
    var tokens := Tokens(input);
    if |tokens| < 2 { return; }
    var n, ok0 := Integer(tokens[0]);
    var k, ok1 := Integer(tokens[1]);
    if n < 0 || |tokens| != 2 + n { return; }
    var a, ok2 := Integers(tokens[2..]);
    raw := Algorithm63CmdRaw(ok0 && ok1 && ok2, n, k, a);
  }
}
