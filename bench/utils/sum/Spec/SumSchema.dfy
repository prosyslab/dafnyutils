include "../../../core/CliTypes.dfy"

module SumSchema {
  import opened CliTypes

  datatype SumMode = ModeRun | ModeHelp | ModeVersion
  datatype Algorithm = Bsd | Sysv

  datatype SumCmdRaw = SumCmdRaw(mode: SumMode, algorithm: Algorithm, operands: seq<string>)

  // The long options in the order of GNU's `longopts`, then the option that only has a letter.
  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([
                          OptionDecl("sum.sysv", ['s'], ["sysv"], NoArg),
                          OptionDecl("sum.help", [], ["help"], NoArg, Exits),
                          OptionDecl("sum.version", [], ["version"], NoArg, Exits),
                          OptionDecl("sum.bsd", ['r'], [], NoArg)
                        ]);
  }

  // The reader stops at the first --help or --version. The later of -r and -s wins.
  method Decode(parsed: ParsedArgs) returns (raw: SumCmdRaw)
  {
    raw := SumCmdRaw(ModeRun, Bsd, parsed.positionals);
    for i := 0 to |parsed.options|
    {
      match parsed.options[i].key
      case "sum.help" => return raw.(mode := ModeHelp);
      case "sum.version" => return raw.(mode := ModeVersion);
      case "sum.sysv" => raw := raw.(algorithm := Sysv);
      case "sum.bsd" => raw := raw.(algorithm := Bsd);
      case _ =>
    }
  }
}
