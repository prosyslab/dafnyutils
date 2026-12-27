include "../../../core/CliTypes.dfy"

module CatSchema {
  import opened CliTypes

  datatype CatMode = ModeRun | ModeHelp | ModeVersion
  datatype NumberMode = NoNumber | NumberAll | NumberNonBlank

  datatype CatCmdRaw = CatCmdRaw(
    mode: CatMode,
    number: NumberMode,
    squeezeBlank: bool,
    showEnds: bool,
    showTabs: bool,
    showNonPrinting: bool,
    operands: seq<string>
  )

  // The long options in the order of GNU's `longopts`, then the options that only have a letter.
  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([
                          OptionDecl("cat.number_nonblank", ['b'], ["number-nonblank"], NoArg),
                          OptionDecl("cat.number_all", ['n'], ["number"], NoArg),
                          OptionDecl("cat.squeeze_blank", ['s'], ["squeeze-blank"], NoArg),
                          OptionDecl("cat.show_nonprinting", ['v'], ["show-nonprinting"], NoArg),
                          OptionDecl("cat.show_ends", ['E'], ["show-ends"], NoArg),
                          OptionDecl("cat.show_tabs", ['T'], ["show-tabs"], NoArg),
                          OptionDecl("cat.show_all", ['A'], ["show-all"], NoArg),
                          OptionDecl("cat.help", [], ["help"], NoArg, Exits),
                          OptionDecl("cat.version", [], ["version"], NoArg, Exits),
                          OptionDecl("cat.show_nonprinting_ends", ['e'], [], NoArg),
                          OptionDecl("cat.show_nonprinting_tabs", ['t'], [], NoArg),
                          OptionDecl("cat.unbuffered", ['u'], [], NoArg)
                        ]);
  }

  // The reader stops at the first --help or --version. -b wins over -n in any order.
  method Decode(parsed: ParsedArgs) returns (raw: CatCmdRaw)
  {
    raw := CatCmdRaw(ModeRun, NoNumber, false, false, false, false, parsed.positionals);
    for i := 0 to |parsed.options|
    {
      match parsed.options[i].key
      case "cat.help" => return raw.(mode := ModeHelp);
      case "cat.version" => return raw.(mode := ModeVersion);
      case "cat.show_all" => raw := raw.(showNonPrinting := true, showEnds := true, showTabs := true);
      case "cat.show_nonprinting_ends" => raw := raw.(showNonPrinting := true, showEnds := true);
      case "cat.show_nonprinting_tabs" => raw := raw.(showNonPrinting := true, showTabs := true);
      case "cat.show_nonprinting" => raw := raw.(showNonPrinting := true);
      case "cat.show_ends" => raw := raw.(showEnds := true);
      case "cat.show_tabs" => raw := raw.(showTabs := true);
      case "cat.squeeze_blank" => raw := raw.(squeezeBlank := true);
      case "cat.number_nonblank" => raw := raw.(number := NumberNonBlank);
      case "cat.number_all" => raw := raw.(number := if raw.number.NumberNonBlank? then NumberNonBlank else NumberAll);
      case _ =>
    }
  }
}
