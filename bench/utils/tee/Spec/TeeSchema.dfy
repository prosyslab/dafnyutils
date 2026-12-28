include "../../../core/CliTypes.dfy"

module TeeSchema {
  import opened CliTypes

  datatype TeeMode = ModeRun | ModeHelp | ModeVersion

  datatype TeeCmdRaw = TeeCmdRaw(mode: TeeMode, append: bool, operands: seq<string>)

  // The long options in the order of GNU's `longopts`, then the option that only has a letter.
  // -i is accepted and does nothing: the model has no signals.
  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([
                          OptionDecl("tee.append", ['a'], ["append"], NoArg),
                          OptionDecl("tee.ignore_interrupts", ['i'], ["ignore-interrupts"], NoArg),
                          UnsupportedOption([], ["output-error"], OptArg),
                          OptionDecl("tee.help", [], ["help"], NoArg, Exits),
                          OptionDecl("tee.version", [], ["version"], NoArg, Exits),
                          UnsupportedOption(['p'], [], NoArg)
                        ]);
  }

  // The reader stops at the first --help or --version.
  method Decode(parsed: ParsedArgs) returns (raw: TeeCmdRaw)
  {
    raw := TeeCmdRaw(ModeRun, false, parsed.positionals);
    for i := 0 to |parsed.options|
    {
      match parsed.options[i].key
      case "tee.help" => return raw.(mode := ModeHelp);
      case "tee.version" => return raw.(mode := ModeVersion);
      case "tee.append" => raw := raw.(append := true);
      case _ =>
    }
  }
}
