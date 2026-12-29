include "../../../core/CliTypes.dfy"

module LnSchema {
  import opened CliTypes

  datatype LnMode = ModeRun | ModeHelp | ModeVersion
  datatype LnCmdRaw = LnCmdRaw(mode: LnMode, symbolic: bool, operands: seq<string>)

  method Schema() returns (schema: CliSchema)
  {
    // -b takes no argument and --backup takes an optional one, so GNU's one option needs two rows.
    schema := CliSchema([
                          UnsupportedOption(['b'], [], NoArg),
                          UnsupportedOption([], ["backup"], OptArg),
                          UnsupportedOption(['d', 'F'], ["directory"], NoArg),
                          UnsupportedOption(['n'], ["no-dereference"], NoArg),
                          UnsupportedOption(['T'], ["no-target-directory"], NoArg),
                          UnsupportedOption(['f'], ["force"], NoArg),
                          UnsupportedOption(['i'], ["interactive"], NoArg),
                          UnsupportedOption(['S'], ["suffix"], ReqArg),
                          UnsupportedOption(['t'], ["target-directory"], ReqArg),
                          UnsupportedOption(['L'], ["logical"], NoArg),
                          UnsupportedOption(['P'], ["physical"], NoArg),
                          UnsupportedOption(['r'], ["relative"], NoArg),
                          OptionDecl("ln.symbolic", ['s'], ["symbolic"], NoArg),
                          UnsupportedOption(['v'], ["verbose"], NoArg),
                          OptionDecl("ln.help", [], ["help"], NoArg, Exits),
                          OptionDecl("ln.version", [], ["version"], NoArg, Exits)
                        ]);
  }

  // The reader stops at the first --help or --version.
  method Decode(parsed: ParsedArgs) returns (raw: LnCmdRaw)
  {
    var keys := set option | option in parsed.options :: option.key;
    var mode := if "ln.help" in keys then ModeHelp
    else if "ln.version" in keys then ModeVersion
    else ModeRun;
    raw := LnCmdRaw(mode, "ln.symbolic" in keys, parsed.positionals);
  }
}
