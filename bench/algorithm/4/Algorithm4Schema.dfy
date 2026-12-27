include "../../core/AlgorithmIO.dfy"
include "../../core/CliTypes.dfy"

module Algorithm4Schema {
  import CliTypes
  import opened AlgorithmIO

  datatype Algorithm4CmdRaw = Algorithm4CmdRaw(parsed: bool, x: int, hh: int, mm: int)

  method Schema() returns (schema: CliTypes.CliSchema)
  {
    schema := CliTypes.CliSchema([]);
  }

  predicate TwoDigits(token: string)
  {
    |token| == 2 && '0' <= token[0] <= '9' && '0' <= token[1] <= '9'
  }

  // `hh` and `mm` are two-digit integers.
  method FromInput(input: string) returns (raw: Algorithm4CmdRaw)
  {
    raw := Algorithm4CmdRaw(false, 0, 0, 0);
    var tokens := Tokens(input);
    if |tokens| != 3 || !TwoDigits(tokens[1]) || !TwoDigits(tokens[2]) { return; }
    var x, ok0 := Integer(tokens[0]);
    var hh, ok1 := Integer(tokens[1]);
    var mm, ok2 := Integer(tokens[2]);
    raw := Algorithm4CmdRaw(ok0 && ok1 && ok2, x, hh, mm);
  }
}
