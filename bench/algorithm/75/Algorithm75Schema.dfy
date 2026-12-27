include "../../core/AlgorithmIO.dfy"
include "../../core/CliTypes.dfy"

module Algorithm75Schema {
  import CliTypes
  import opened AlgorithmIO

  datatype Algorithm75CmdRaw = Algorithm75CmdRaw(parsed: bool, n: int, m: int, grid: seq<string>)

  method Schema() returns (schema: CliTypes.CliSchema)
  {
    schema := CliTypes.CliSchema([]);
  }

  method FromInput(input: string) returns (raw: Algorithm75CmdRaw)
  {
    raw := Algorithm75CmdRaw(false, 0, 0, []);
    var tokens := Tokens(input);
    if |tokens| < 2 { return; }
    var n, ok0 := Integer(tokens[0]);
    var m, ok1 := Integer(tokens[1]);
    if n < 0 || |tokens| != 2 + n { return; }
    var grid := tokens[2..];
    raw := Algorithm75CmdRaw(ok0 && ok1, n, m, grid);
  }
}
