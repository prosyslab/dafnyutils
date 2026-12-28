include "../../../core/CliTypes.dfy"

module MkfifoSchema {
  import opened CliTypes

  datatype MkfifoMode = ModeRun | ModeHelp | ModeVersion

  // `permissions` is the MODE of the last -m.
  datatype MkfifoCmdRaw = MkfifoCmdRaw(mode: MkfifoMode, permissions: OptionalString, operands: seq<string>)

  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([
                          UnsupportedOption(['Z'], [], NoArg),
                          UnsupportedOption([], ["context"], OptArg),
                          OptionDecl("mkfifo.mode", ['m'], ["mode"], ReqArg),
                          OptionDecl("mkfifo.help", [], ["help"], NoArg, Exits),
                          OptionDecl("mkfifo.version", [], ["version"], NoArg, Exits)
                        ]);
  }

  // The reader stops at the first --help or --version. The last -m decides.
  method Decode(parsed: ParsedArgs) returns (raw: MkfifoCmdRaw)
  {
    raw := MkfifoCmdRaw(ModeRun, None, parsed.positionals);
    for i := 0 to |parsed.options|
    {
      var option := parsed.options[i];
      match option.key
      case "mkfifo.help" => return raw.(mode := ModeHelp);
      case "mkfifo.version" => return raw.(mode := ModeVersion);
      case _ => raw := raw.(permissions := option.value);
    }
  }
}
