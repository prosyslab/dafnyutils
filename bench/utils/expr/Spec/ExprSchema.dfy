include "../../../core/CliTypes.dfy"

module ExprSchema {
  import opened CliTypes

  // GNU expr reads its expression itself, so its arguments are kept as they are.
  datatype ExprCmdRaw = ExprCmdRaw(arguments: seq<string>)

  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([]);
  }

  method Decode(parsed: ParsedArgs) returns (raw: ExprCmdRaw)
  {
    raw := ExprCmdRaw(parsed.positionals);
  }
}
