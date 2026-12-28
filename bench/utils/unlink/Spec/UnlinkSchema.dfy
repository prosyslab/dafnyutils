include "../../../core/CliTypes.dfy"

module UnlinkSchema {
  import opened CliTypes

  datatype UnlinkMode = ModeRun | ModeHelp | ModeVersion
  datatype UnlinkCmdRaw = UnlinkCmdRaw(mode: UnlinkMode, operands: seq<string>)

  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([
                          OptionDecl("unlink.help", [], ["help"], NoArg, Exits),
                          OptionDecl("unlink.version", [], ["version"], NoArg, Exits)
                        ]);
  }

  // The reader stops at the first --help or --version.
  method Decode(parsed: ParsedArgs) returns (raw: UnlinkCmdRaw)
  {
    var mode := if parsed.options == [] then ModeRun
    else if parsed.options[0].key == "unlink.help" then ModeHelp
    else ModeVersion;
    raw := UnlinkCmdRaw(mode, parsed.positionals);
  }
}
