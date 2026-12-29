include "../../../core/CliTypes.dfy"

module CutSchema {
  import opened CliTypes

  datatype CutMode = ModeRun | ModeHelp | ModeVersion

  // `lists` holds the values of -b and -c in command-line order, at most two: GNU ends at the second one.
  datatype CutCmdRaw = CutCmdRaw(
    mode: CutMode, lists: seq<string>, complement: bool, zero: bool, outputDelimiter: OptionalString,
    operands: seq<string>
  )

  // The long options in the order of GNU's `longopts`.
  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([
                          OptionDecl("cut.bytes", ['b'], ["bytes"], ReqArg),
                          OptionDecl("cut.characters", ['c'], ["characters"], ReqArg),
                          UnsupportedOption(['f'], ["fields"], ReqArg),
                          UnsupportedOption(['d'], ["delimiter"], ReqArg),
                          UnsupportedOption(['s'], ["only-delimited"], NoArg),
                          OptionDecl("cut.output_delimiter", [], ["output-delimiter"], ReqArg),
                          OptionDecl("cut.complement", [], ["complement"], NoArg),
                          OptionDecl("cut.zero_terminated", ['z'], ["zero-terminated"], NoArg),
                          OptionDecl("cut.help", [], ["help"], NoArg, Exits),
                          OptionDecl("cut.version", [], ["version"], NoArg, Exits),
                          OptionDecl("cut.no_split", ['n'], [], NoArg)
                        ]);
  }

  // The reader stops at the first --help or --version and at the second list.
  method Decode(parsed: ParsedArgs) returns (raw: CutCmdRaw)
  {
    raw := CutCmdRaw(ModeRun, [], false, false, None, parsed.positionals);
    for i := 0 to |parsed.options|
    {
      var value := parsed.options[i].value;
      match parsed.options[i].key
      case "cut.help" => return raw.(mode := ModeHelp);
      case "cut.version" => return raw.(mode := ModeVersion);
      case "cut.bytes" | "cut.characters" =>
        if value.Some? {
          raw := raw.(lists := raw.lists + [value.value]);
          if |raw.lists| > 1 {
            return;
          }
        }
      case "cut.complement" => raw := raw.(complement := true);
      case "cut.zero_terminated" => raw := raw.(zero := true);
      case "cut.output_delimiter" => raw := raw.(outputDelimiter := value);
      case _ =>
    }
  }
}
