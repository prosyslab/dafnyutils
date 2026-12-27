include "../../core/AlgorithmIO.dfy"
include "../../core/CliTypes.dfy"

module Algorithm1Schema {
  import CliTypes
  import opened AlgorithmIO

  datatype Algorithm1CmdRaw = Algorithm1CmdRaw(parsed: bool, x: int)

  method Schema() returns (schema: CliTypes.CliSchema)
  {
    schema := CliTypes.CliSchema([]);
  }

  method FromInput(input: string) returns (raw: Algorithm1CmdRaw)
  {
    raw := Algorithm1CmdRaw(false, 0);
    var tokens := Tokens(input);
    if |tokens| != 1 { return; }
    var x, ok0 := Integer(tokens[0]);
    raw := Algorithm1CmdRaw(ok0, x);
  }
}
