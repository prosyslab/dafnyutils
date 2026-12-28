include "../../../core/CliTypes.dfy"

module LognameSchema {
  import opened CliTypes

  datatype LognameMode = ModeRun | ModeHelp | ModeVersion

  datatype LognameCmdRaw = LognameCmdRaw(mode: LognameMode, operands: seq<string>)

  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([
                          OptionDecl("logname.help", [], ["help"], NoArg, Exits),
                          OptionDecl("logname.version", [], ["version"], NoArg, Exits)
                        ]);
  }

  // The reader stops at the first --help or --version, so at most one option arrives.
  method Decode(parsed: ParsedArgs) returns (raw: LognameCmdRaw)
  {
    var mode :=
      if parsed.options == [] then ModeRun
      else if parsed.options[0].key == "logname.help" then ModeHelp
      else ModeVersion;
    raw := LognameCmdRaw(mode, parsed.positionals);
  }
}
