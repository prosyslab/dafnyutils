include "../../../core/CliTypes.dfy"

module DirnameSchema {
  import opened CliTypes

  datatype DirnameMode = ModeRun | ModeHelp | ModeVersion

  datatype DirnameCmdRaw = DirnameCmdRaw(mode: DirnameMode, zeroTerminated: bool, operands: seq<string>)

  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([
                          OptionDecl("dirname.zero", ['z'], ["zero"], NoArg),
                          OptionDecl("dirname.help", [], ["help"], NoArg, Exits),
                          OptionDecl("dirname.version", [], ["version"], NoArg, Exits)
                        ]);
  }

  // The reader stops at the first --help or --version.
  method Decode(parsed: ParsedArgs) returns (raw: DirnameCmdRaw)
  {
    raw := DirnameCmdRaw(ModeRun, false, parsed.positionals);
    for i := 0 to |parsed.options|
    {
      match parsed.options[i].key
      case "dirname.help" => return raw.(mode := ModeHelp);
      case "dirname.version" => return raw.(mode := ModeVersion);
      case _ => raw := raw.(zeroTerminated := true);
    }
  }
}
