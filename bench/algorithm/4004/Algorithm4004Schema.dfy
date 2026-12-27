include "../../core/AlgorithmIO.dfy"
include "../../core/CliTypes.dfy"

module Algorithm4004Schema {
  import CliTypes
  import opened AlgorithmIO

  datatype Algorithm4004CmdRaw = Algorithm4004CmdRaw(parsed: bool, n: int, a: seq<int>)

  method Schema() returns (schema: CliTypes.CliSchema)
  {
    schema := CliTypes.CliSchema([]);
  }

  method FromInput(input: string) returns (raw: Algorithm4004CmdRaw)
  {
    raw := Algorithm4004CmdRaw(false, 0, []);
    var tokens := Tokens(input);
    if |tokens| < 1 { return; }
    var n, ok0 := Integer(tokens[0]);
    if n < 0 || |tokens| != 1 + n { return; }
    var a, ok1 := Integers(tokens[1..]);
    raw := Algorithm4004CmdRaw(ok0 && ok1, n, a);
  }
}
