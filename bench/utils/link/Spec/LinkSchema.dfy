include "../../../core/CliTypes.dfy"

module LinkSchema {
  import opened CliTypes

  datatype LinkMode = ModeRun | ModeHelp | ModeVersion
  datatype LinkCmdRaw = LinkCmdRaw(mode: LinkMode, operands: seq<string>)

  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([
                          OptionDecl("link.help", [], ["help"], NoArg, Exits),
                          OptionDecl("link.version", [], ["version"], NoArg, Exits)
                        ]);
  }

  // The reader stops at the first --help or --version.
  method Decode(parsed: ParsedArgs) returns (raw: LinkCmdRaw)
  {
    var mode := if parsed.options == [] then ModeRun
    else if parsed.options[0].key == "link.help" then ModeHelp
    else ModeVersion;
    raw := LinkCmdRaw(mode, parsed.positionals);
  }
}
