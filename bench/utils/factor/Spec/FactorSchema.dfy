include "../../../core/CliTypes.dfy"

module FactorSchema {
  import opened CliTypes

  datatype FactorMode = ModeRun | ModeHelp | ModeVersion

  datatype FactorCmdRaw = FactorCmdRaw(mode: FactorMode, exponents: bool, operands: seq<string>)

  // The long options in the order of GNU's `longopts`. "---debug" is the long name "-debug".
  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([
                          OptionDecl("factor.exponents", ['h'], ["exponents"], NoArg),
                          UnsupportedOption([], ["-debug"], NoArg),
                          OptionDecl("factor.help", [], ["help"], NoArg, Exits),
                          OptionDecl("factor.version", [], ["version"], NoArg, Exits)
                        ]);
  }

  // The reader stops at the first --help or --version.
  method Decode(parsed: ParsedArgs) returns (raw: FactorCmdRaw)
  {
    raw := FactorCmdRaw(ModeRun, false, parsed.positionals);
    for i := 0 to |parsed.options|
    {
      match parsed.options[i].key
      case "factor.help" => return raw.(mode := ModeHelp);
      case "factor.version" => return raw.(mode := ModeVersion);
      case _ => raw := raw.(exponents := true);
    }
  }
}
