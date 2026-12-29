include "../../../core/CliTypes.dfy"

module Base64Schema {
  import opened CliTypes

  datatype Base64Mode = ModeRun | ModeHelp | ModeVersion

  // `wraps` are the texts of -w, in the order in which they were read.
  datatype Base64CmdRaw = Base64CmdRaw(
    mode: Base64Mode, decode: bool, ignoreGarbage: bool, wraps: seq<string>, operands: seq<string>
  )

  // The long options in the order of GNU's `longopts`.
  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([
                          OptionDecl("base64.decode", ['d'], ["decode"], NoArg),
                          OptionDecl("base64.wrap", ['w'], ["wrap"], ReqArg),
                          OptionDecl("base64.ignore_garbage", ['i'], ["ignore-garbage"], NoArg),
                          OptionDecl("base64.help", [], ["help"], NoArg, Exits),
                          OptionDecl("base64.version", [], ["version"], NoArg, Exits)
                        ]);
  }

  // The reader stops at the first --help or --version.
  method Decode(parsed: ParsedArgs) returns (raw: Base64CmdRaw)
  {
    raw := Base64CmdRaw(ModeRun, false, false, [], parsed.positionals);
    for i := 0 to |parsed.options|
    {
      var option := parsed.options[i];
      match option.key
      case "base64.help" => return raw.(mode := ModeHelp);
      case "base64.version" => return raw.(mode := ModeVersion);
      case "base64.decode" => raw := raw.(decode := true);
      case "base64.ignore_garbage" => raw := raw.(ignoreGarbage := true);
      case _ => raw := raw.(wraps := raw.wraps + [if option.value.Some? then option.value.value else ""]);
    }
  }
}
