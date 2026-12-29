include "../../../core/CliTypes.dfy"

module PrintfSchema {
  import opened CliTypes

  // GNU printf does not call getopt_long, so its arguments are kept as they are.
  datatype PrintfCmdRaw = PrintfCmdRaw(arguments: seq<string>)

  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([]);
  }

  method Decode(parsed: ParsedArgs) returns (raw: PrintfCmdRaw)
  {
    raw := PrintfCmdRaw(parsed.positionals);
  }
}
