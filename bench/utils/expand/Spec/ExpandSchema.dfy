include "../../../core/CliTypes.dfy"

module ExpandSchema {
  import opened CliTypes

  datatype ExpandMode = ModeRun | ModeHelp | ModeVersion

  // `tabLists` are the texts of -t and of the historical form, in the order in which they were read.
  datatype ExpandCmdRaw = ExpandCmdRaw(
    mode: ExpandMode, initialOnly: bool, tabLists: seq<string>, operands: seq<string>
  )

  // The long options in the order of GNU's `longopts`, then the historical form such as -4 or -3,7.
  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([
                          OptionDecl("expand.tabs", ['t'], ["tabs"], ReqArg),
                          OptionDecl("expand.initial", ['i'], ["initial"], NoArg),
                          OptionDecl("expand.help", [], ["help"], NoArg, Exits),
                          OptionDecl("expand.version", [], ["version"], NoArg, Exits),
                          OptionDecl("expand.digits", "0123456789", [], OptArg)
                        ]);
  }

  // The tab list of an option: the value of -t, or the digit of the historical form with what follows it.
  function TabText(option: OptOccurrence): string
  {
    var value := if option.value.Some? then option.value.value else "";
    if option.key == "expand.digits" && option.src.Short? then [option.src.ch] + value else value
  }

  // The reader stops at the first --help or --version.
  method Decode(parsed: ParsedArgs) returns (raw: ExpandCmdRaw)
  {
    raw := ExpandCmdRaw(ModeRun, false, [], parsed.positionals);
    for i := 0 to |parsed.options|
    {
      var option := parsed.options[i];
      match option.key
      case "expand.help" => return raw.(mode := ModeHelp);
      case "expand.version" => return raw.(mode := ModeVersion);
      case "expand.initial" => raw := raw.(initialOnly := true);
      case _ => raw := raw.(tabLists := raw.tabLists + [TabText(option)]);
    }
  }
}
