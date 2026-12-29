include "../../../core/CliTypes.dfy"

module CommSchema {
  import opened CliTypes

  datatype CommMode = ModeRun | ModeHelp | ModeVersion

  // `hide1`, `hide2` and `hide3` are -1, -2 and -3. `delimiters` holds the values of --output-delimiter in
  // command-line order, up to the first one that differs from the first value.
  datatype CommCmdRaw = CommCmdRaw(
    mode: CommMode,
    hide1: bool,
    hide2: bool,
    hide3: bool,
    total: bool,
    zeroTerminated: bool,
    delimiters: seq<string>,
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

  // The reader stops at the first --help or --version, and at the first --output-delimiter whose value differs from
  // an earlier one.
  method Decode(parsed: ParsedArgs) returns (raw: CommCmdRaw)
  {
    raw := CommCmdRaw(ModeRun, false, false, false, false, false, [], parsed.positionals);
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
          raw := raw.(delimiters := raw.delimiters + [value.value]);
          if value.value != raw.delimiters[0] {
            return;
          }
        }
      case _ =>
    }
  }
}
