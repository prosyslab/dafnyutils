include "../../../core/CliTypes.dfy"

module FalseSchema {
  import opened CliTypes

  // GNU false does not call getopt_long, so its arguments are kept as they are.
  datatype FalseCmdRaw = FalseCmdRaw(arguments: seq<string>)

  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([]);
  }

  method Decode(parsed: ParsedArgs) returns (raw: FalseCmdRaw)
  {
    raw := FalseCmdRaw(parsed.positionals);
  }
}
