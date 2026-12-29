include "../../../core/CliTypes.dfy"

module CommSchema {
  import opened CliTypes

  // ModeConflict: a second --output-delimiter has another value.
  datatype CommMode = ModeRun | ModeHelp | ModeVersion | ModeConflict

  // `hide1`, `hide2` and `hide3` are -1, -2 and -3. `delimiter` is the value of --output-delimiter.
  datatype CommCmdRaw = CommCmdRaw(
    mode: CommMode,
    hide1: bool,
    hide2: bool,
    hide3: bool,
    total: bool,
    zeroTerminated: bool,
    delimiter: OptionalString,
    operands: seq<string>
  )

  // The long options in the order of GNU's `longopts`.
  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([
                          OptionDecl("comm.suppress1", ['1'], [], NoArg),
                          OptionDecl("comm.suppress2", ['2'], [], NoArg),
                          OptionDecl("comm.suppress3", ['3'], [], NoArg),
                          UnsupportedOption([], ["check-order"], NoArg),
                          UnsupportedOption([], ["nocheck-order"], NoArg),
                          OptionDecl("comm.output_delimiter", [], ["output-delimiter"], ReqArg),
                          OptionDecl("comm.total", [], ["total"], NoArg),
                          OptionDecl("comm.zero_terminated", ['z'], ["zero-terminated"], NoArg),
                          OptionDecl("comm.help", [], ["help"], NoArg, Exits),
                          OptionDecl("comm.version", [], ["version"], NoArg, Exits)
                        ]);
  }

  // The reader stops at the first --help or --version. GNU stops at the first --output-delimiter whose value differs
  // from an earlier one, before it reads any option that follows.
  method Decode(parsed: ParsedArgs) returns (raw: CommCmdRaw)
  {
    raw := CommCmdRaw(ModeRun, false, false, false, false, false, None, parsed.positionals);
    for i := 0 to |parsed.options|
    {
      var value := parsed.options[i].value;
      match parsed.options[i].key
      case "comm.help" => return raw.(mode := ModeHelp);
      case "comm.version" => return raw.(mode := ModeVersion);
      case "comm.suppress1" => raw := raw.(hide1 := true);
      case "comm.suppress2" => raw := raw.(hide2 := true);
      case "comm.suppress3" => raw := raw.(hide3 := true);
      case "comm.total" => raw := raw.(total := true);
      case "comm.zero_terminated" => raw := raw.(zeroTerminated := true);
      case "comm.output_delimiter" =>
        if value.Some? {
          if raw.delimiter.Some? && raw.delimiter.value != value.value {
            return raw.(mode := ModeConflict);
          }
          raw := raw.(delimiter := value);
        }
      case _ =>
    }
  }
}
