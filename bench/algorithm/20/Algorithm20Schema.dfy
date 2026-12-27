include "../../core/AlgorithmIO.dfy"
include "../../core/CliTypes.dfy"

module Algorithm20Schema {
  import CliTypes
  import opened AlgorithmIO

  datatype Algorithm20CmdRaw = Algorithm20CmdRaw(parsed: bool, time: string)

  method Schema() returns (schema: CliTypes.CliSchema)
  {
    schema := CliTypes.CliSchema([]);
  }

  method FromInput(input: string) returns (raw: Algorithm20CmdRaw)
  {
    raw := Algorithm20CmdRaw(false, "");
    var tokens := Tokens(input);
    if |tokens| != 1 { return; }
    raw := Algorithm20CmdRaw(true, tokens[0]);
  }
}
