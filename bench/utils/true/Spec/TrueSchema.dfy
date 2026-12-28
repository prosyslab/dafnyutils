include "../../../core/CliTypes.dfy"

module TrueSchema {
  import opened CliTypes

  // GNU true does not call getopt_long, so its arguments are kept as they are.
  datatype TrueCmdRaw = TrueCmdRaw(arguments: seq<string>)

  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([]);
  }

  method Decode(parsed: ParsedArgs) returns (raw: TrueCmdRaw)
  {
    raw := TrueCmdRaw(parsed.positionals);
  }
}
