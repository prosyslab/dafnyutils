include "../../../core/CliTypes.dfy"

module CsplitSchema {
  import opened CliTypes

  datatype CsplitMode = ModeRun | ModeHelp | ModeVersion

  // One -n: the name under which it was given ("-n" or "--digits") and its text.
  datatype DigitsGiven = DigitsGiven(option: string, text: string)

  // `digits` holds all -n options in command-line order, up to the first --help or --version.
  datatype CsplitCmdRaw = CsplitCmdRaw(mode: CsplitMode, digits: seq<DigitsGiven>, operands: seq<string>)

  // The long options in the order of GNU's `longopts`. GNU checks the value of -n while it reads the options, so
  // -n has its own key although the benchmark leaves it out.
  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([
                          OptionDecl("csplit.digits", ['n'], ["digits"], ReqArg),
                          UnsupportedOption(['q', 's'], ["quiet", "silent"], NoArg),
                          UnsupportedOption(['k'], ["keep-files"], NoArg),
                          UnsupportedOption(['z'], ["elide-empty-files"], NoArg),
                          UnsupportedOption(['f'], ["prefix"], ReqArg),
                          UnsupportedOption(['b'], ["suffix-format"], ReqArg),
                          UnsupportedOption([], ["suppress-matched"], NoArg),
                          OptionDecl("csplit.help", [], ["help"], NoArg, Exits),
                          OptionDecl("csplit.version", [], ["version"], NoArg, Exits)
                        ]);
  }

  // The reader stops at the first --help or --version.
  method Decode(parsed: ParsedArgs) returns (raw: CsplitCmdRaw)
  {
    raw := CsplitCmdRaw(ModeRun, [], parsed.positionals);
    for i := 0 to |parsed.options|
    {
      var option := parsed.options[i];
      match option.key
      case "csplit.help" => return raw.(mode := ModeHelp);
      case "csplit.version" => return raw.(mode := ModeVersion);
      case "csplit.digits" =>
        if option.value.Some? {
          var name := match option.src case Short(ch) => ['-', ch] case Long(long) => "--" + long;
          raw := raw.(digits := raw.digits + [DigitsGiven(name, option.value.value)]);
        }
      case _ =>
    }
  }
}
