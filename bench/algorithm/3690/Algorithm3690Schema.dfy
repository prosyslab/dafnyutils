include "../../core/AlgorithmIO.dfy"
include "../../core/CliTypes.dfy"

module Algorithm3690Schema {
  import CliTypes
  import opened AlgorithmIO

  datatype Algorithm3690CmdRaw = Algorithm3690CmdRaw(parsed: bool, h: int, m: int, s: int, t1: int, t2: int)

  method Schema() returns (schema: CliTypes.CliSchema)
  {
    schema := CliTypes.CliSchema([]);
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
