include "../../../core/CliTypes.dfy"

module TrSchema {
  import opened CliTypes

  datatype TrMode = ModeRun | ModeHelp | ModeVersion

  datatype TrCmdRaw = TrCmdRaw(mode: TrMode, delete: bool, squeeze: bool, operands: seq<string>)

  // The long options in the order of GNU's `longopts`, then the short option -A.
  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([
                          UnsupportedOption(['c', 'C'], ["complement"], NoArg),
                          OptionDecl("tr.delete", ['d'], ["delete"], NoArg),
                          OptionDecl("tr.squeeze", ['s'], ["squeeze-repeats"], NoArg),
                          UnsupportedOption(['t'], ["truncate-set1"], NoArg),
                          OptionDecl("tr.help", [], ["help"], NoArg, Exits),
                          OptionDecl("tr.version", [], ["version"], NoArg, Exits),
                          UnsupportedOption(['A'], [], NoArg)
                        ]);
  }

  // The reader stops at the first --help or --version.
  method Decode(parsed: ParsedArgs) returns (raw: TrCmdRaw)
  {
    raw := TrCmdRaw(ModeRun, false, false, parsed.positionals);
    for i := 0 to |parsed.options|
    {
      match parsed.options[i].key
      case "tr.help" => return raw.(mode := ModeHelp);
      case "tr.version" => return raw.(mode := ModeVersion);
      case "tr.delete" => raw := raw.(delete := true);
      case _ => raw := raw.(squeeze := true);
    }
  }
}
