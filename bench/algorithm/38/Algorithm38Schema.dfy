include "../../core/AlgorithmIO.dfy"
include "../../core/CliTypes.dfy"

module Algorithm38Schema {
  import CliTypes
  import opened AlgorithmIO

  datatype Algorithm38CmdRaw = Algorithm38CmdRaw(parsed: bool, n: int, L: int, kefa: seq<int>, sasha: seq<int>)

  method Schema() returns (schema: CliTypes.CliSchema)
  {
    schema := CliTypes.CliSchema([]);
  }

  method FromInput(input: string) returns (raw: Algorithm38CmdRaw)
  {
    raw := Algorithm38CmdRaw(false, 0, 0, [], []);
    var tokens := Tokens(input);
    if |tokens| < 2 { return; }
    var n, ok0 := Integer(tokens[0]);
    var L, ok1 := Integer(tokens[1]);
    if n < 0 || |tokens| != 2 + 2 * n { return; }
    var kefa, ok2 := Integers(tokens[2..2+n]);
    var sasha, ok3 := Integers(tokens[2+n..]);
    raw := Algorithm38CmdRaw(ok0 && ok1 && ok2 && ok3, n, L, kefa, sasha);
  }
}
