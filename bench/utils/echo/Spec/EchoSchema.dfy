include "../../../core/CliTypes.dfy"

module EchoSchema {
  import opened CliTypes

  // GNU echo does not call getopt_long, so its arguments are kept as they are.
  datatype EchoCmdRaw = EchoCmdRaw(arguments: seq<string>)

  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([]);
  }

  method Decode(parsed: ParsedArgs) returns (raw: EchoCmdRaw)
  {
    raw := EchoCmdRaw(parsed.positionals);
  }
}
