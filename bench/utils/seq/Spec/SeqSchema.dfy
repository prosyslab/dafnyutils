include "../../../core/CliTypes.dfy"

module SeqSchema {
  import opened CliTypes

  datatype SeqMode = ModeRun | ModeHelp | ModeVersion

  // `separator` is the value of the last -s.
  datatype SeqCmdRaw = SeqCmdRaw(mode: SeqMode, equalWidth: bool, separator: OptionalString, operands: seq<string>)

  // The long options in the order of GNU's `longopts`.
  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([
                          OptionDecl("seq.equal_width", ['w'], ["equal-width"], NoArg),
                          UnsupportedOption(['f'], ["format"], ReqArg),
                          OptionDecl("seq.separator", ['s'], ["separator"], ReqArg),
                          OptionDecl("seq.help", [], ["help"], NoArg, Exits),
                          OptionDecl("seq.version", [], ["version"], NoArg, Exits)
                        ]);
  }

  // The reader stops at the first --help or --version.
  method Decode(parsed: ParsedArgs) returns (raw: SeqCmdRaw)
  {
    raw := SeqCmdRaw(ModeRun, false, None, parsed.positionals);
    for i := 0 to |parsed.options|
    {
      var option := parsed.options[i];
      match option.key
      case "seq.help" => return raw.(mode := ModeHelp);
      case "seq.version" => return raw.(mode := ModeVersion);
      case "seq.equal_width" => raw := raw.(equalWidth := true);
      case _ => raw := raw.(separator := option.value);
    }
  }
}
