include "../../../core/CliTypes.dfy"

module StatSchema {
  import opened CliTypes

  datatype StatMode = ModeRun | ModeHelp | ModeVersion

  // `format` is the text of the last -c. Without one GNU prints a default format.
  datatype StatCmdRaw = StatCmdRaw(
    mode: StatMode,
    followSymlink: bool,
    format: OptionalString,
    operands: seq<string>
  )

  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([
                          OptionDecl("stat.dereference", ['L'], ["dereference"], NoArg),
                          UnsupportedOption(['f'], ["file-system"], NoArg),
                          OptionDecl("stat.format", ['c'], ["format"], ReqArg),
                          UnsupportedOption([], ["printf"], ReqArg),
                          UnsupportedOption(['t'], ["terse"], NoArg),
                          UnsupportedOption([], ["cached"], ReqArg),
                          OptionDecl("stat.help", [], ["help"], NoArg, Exits),
                          OptionDecl("stat.version", [], ["version"], NoArg, Exits)
                        ]);
  }

  // The reader stops at the first --help or --version.
  method Decode(parsed: ParsedArgs) returns (raw: StatCmdRaw)
  {
    raw := StatCmdRaw(ModeRun, false, None, parsed.positionals);
    for i := 0 to |parsed.options|
    {
      var option := parsed.options[i];
      match option.key
      case "stat.help" => return raw.(mode := ModeHelp);
      case "stat.version" => return raw.(mode := ModeVersion);
      case "stat.dereference" => raw := raw.(followSymlink := true);
      case _ => raw := raw.(format := option.value);
    }
  }
}
