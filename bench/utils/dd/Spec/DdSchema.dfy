include "../../../core/CliTypes.dfy"

module DdSchema {
  import opened CliTypes

  datatype Mode = Copy | Help | Version

  // `operands` are the OPERAND arguments as they were given, in command-line order.
  datatype DdCmdRaw = DdCmdRaw(mode: Mode, operands: seq<string>)

  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([
                          OptionDecl("dd.help", [], ["help"], NoArg, Exits),
                          OptionDecl("dd.version", [], ["version"], NoArg, Exits)
                        ]);
  }

  // The reader stops at the first --help or --version.
  method Decode(parsed: ParsedArgs) returns (raw: DdCmdRaw)
  {
    var mode := Copy;
    if parsed.options != [] {
      mode := if parsed.options[0].key == "dd.help" then Help else Version;
    }
    raw := DdCmdRaw(mode, parsed.positionals);
  }
}
