include "../../../core/CliTypes.dfy"

module MkdirSchema {
  import opened CliTypes

  datatype MkdirMode = ModeRun | ModeHelp | ModeVersion
  datatype MkdirCmdRaw = MkdirCmdRaw(mode: MkdirMode, verbose: bool, operands: seq<string>)

  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([
                          UnsupportedOption(['Z'], [], NoArg),
                          UnsupportedOption([], ["context"], OptArg),
                          UnsupportedOption(['m'], ["mode"], ReqArg),
                          UnsupportedOption(['p'], ["parents"], NoArg),
                          OptionDecl("mkdir.verbose", ['v'], ["verbose"], NoArg),
                          OptionDecl("mkdir.help", [], ["help"], NoArg, Exits),
                          OptionDecl("mkdir.version", [], ["version"], NoArg, Exits)
                        ]);
  }

  // The reader stops at the first --help or --version.
  method Decode(parsed: ParsedArgs) returns (raw: MkdirCmdRaw)
  {
    var keys := set option | option in parsed.options :: option.key;
    var mode := if "mkdir.help" in keys then ModeHelp
    else if "mkdir.version" in keys then ModeVersion
    else ModeRun;
    raw := MkdirCmdRaw(mode, "mkdir.verbose" in keys, parsed.positionals);
  }
}
