include "../../core/AlgorithmIO.dfy"
include "../../core/CliTypes.dfy"

module Algorithm59Schema {
  import CliTypes
  import opened AlgorithmIO

  datatype Algorithm59CmdRaw = Algorithm59CmdRaw(parsed: bool, n: int, a: seq<int>, s: string)

  method Schema() returns (schema: CliTypes.CliSchema)
  {
    schema := CliTypes.CliSchema([]);
  }

  method FromInput(input: string) returns (raw: Algorithm59CmdRaw)
  {
    raw := Algorithm59CmdRaw(false, 0, [], "");
    var tokens := Tokens(input);
    if |tokens| < 1 { return; }
    var n, ok0 := Integer(tokens[0]);
    if n < 1 || |tokens| != n + 2 { return; }
    var a, ok1 := Integers(tokens[1..n+1]);
    raw := Algorithm59CmdRaw(ok0 && ok1, n, a, tokens[n+1]);
  }
}
