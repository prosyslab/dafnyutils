include "../../../core/CliTypes.dfy"

module PasteSchema {
  import opened CliTypes

  datatype PasteMode = ModeRun | ModeHelp | ModeVersion

  // `delimiters` is the text of the last -d.
  datatype PasteCmdRaw = PasteCmdRaw(
    mode: PasteMode,
    delimiters: OptionalString,
    serial: bool,
    zeroTerminated: bool,
    operands: seq<string>
  )

  // The long options in the order of GNU's `longopts`.
  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([
                          OptionDecl("paste.serial", ['s'], ["serial"], NoArg),
                          OptionDecl("paste.delimiters", ['d'], ["delimiters"], ReqArg),
                          OptionDecl("paste.zero_terminated", ['z'], ["zero-terminated"], NoArg),
                          OptionDecl("paste.help", [], ["help"], NoArg, Exits),
                          OptionDecl("paste.version", [], ["version"], NoArg, Exits)
                        ]);
  }

  // The reader stops at the first --help or --version. A later -d replaces an earlier one.
  method Decode(parsed: ParsedArgs) returns (raw: PasteCmdRaw)
  {
    raw := PasteCmdRaw(ModeRun, None, false, false, parsed.positionals);
    for i := 0 to |parsed.options|
    {
      match parsed.options[i].key
      case "paste.help" => return raw.(mode := ModeHelp);
      case "paste.version" => return raw.(mode := ModeVersion);
      case "paste.serial" => raw := raw.(serial := true);
      case "paste.zero_terminated" => raw := raw.(zeroTerminated := true);
      case "paste.delimiters" => raw := raw.(delimiters := parsed.options[i].value);
      case _ =>
    }
  }
}
