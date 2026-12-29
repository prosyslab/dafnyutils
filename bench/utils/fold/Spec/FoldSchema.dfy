include "../../../core/CliTypes.dfy"

module FoldSchema {
  import opened CliTypes

  datatype FoldMode = ModeRun | ModeHelp | ModeVersion

  // `widths` are the texts of -w and of the historical form, in the order in which they were read.
  datatype FoldCmdRaw = FoldCmdRaw(mode: FoldMode, bytes: bool, spaces: bool, widths: seq<string>, operands: seq<string>)

  // The long options in the order of GNU's `longopts`, then the historical form such as -72.
  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([
                          OptionDecl("fold.bytes", ['b'], ["bytes"], NoArg),
                          UnsupportedOption(['c'], ["characters"], NoArg),
                          OptionDecl("fold.spaces", ['s'], ["spaces"], NoArg),
                          OptionDecl("fold.width", ['w'], ["width"], ReqArg),
                          OptionDecl("fold.help", [], ["help"], NoArg, Exits),
                          OptionDecl("fold.version", [], ["version"], NoArg, Exits),
                          OptionDecl("fold.digits", "0123456789", [], OptArg)
                        ]);
  }

  // The text that names the width: the value of -w, or the digit of the historical form with what follows it.
  function WidthText(option: OptOccurrence): string
  {
    var value := if option.value.Some? then option.value.value else "";
    if option.key == "fold.digits" && option.src.Short? then [option.src.ch] + value else value
  }

  // The reader stops at the first --help or --version.
  method Decode(parsed: ParsedArgs) returns (raw: FoldCmdRaw)
  {
    raw := FoldCmdRaw(ModeRun, false, false, [], parsed.positionals);
    for i := 0 to |parsed.options|
    {
      var option := parsed.options[i];
      match option.key
      case "fold.help" => return raw.(mode := ModeHelp);
      case "fold.version" => return raw.(mode := ModeVersion);
      case "fold.bytes" => raw := raw.(bytes := true);
      case "fold.spaces" => raw := raw.(spaces := true);
      case _ => raw := raw.(widths := raw.widths + [WidthText(option)]);
    }
  }
}
