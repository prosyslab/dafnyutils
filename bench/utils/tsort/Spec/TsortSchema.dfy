include "../../../core/CliTypes.dfy"

module TsortSchema {
  import opened CliTypes

  datatype TsortMode = ModeRun | ModeHelp | ModeVersion

  datatype TsortCmdRaw = TsortCmdRaw(mode: TsortMode, operands: seq<string>)

  // -w is taken and does nothing.
  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([
                          OptionDecl("tsort.help", [], ["help"], NoArg, Exits),
                          OptionDecl("tsort.version", [], ["version"], NoArg, Exits),
                          OptionDecl("tsort.w", ['w'], [], NoArg)
                        ]);
  }

  // The reader stops at the first --help or --version.
  method Decode(parsed: ParsedArgs) returns (raw: TsortCmdRaw)
  {
    raw := TsortCmdRaw(ModeRun, parsed.positionals);
    for i := 0 to |parsed.options|
    {
      match parsed.options[i].key
      case "tsort.help" => return raw.(mode := ModeHelp);
      case "tsort.version" => return raw.(mode := ModeVersion);
      case _ =>
    }
  }
}
