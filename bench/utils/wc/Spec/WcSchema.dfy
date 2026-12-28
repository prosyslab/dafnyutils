include "../../../core/CliTypes.dfy"

module WcSchema {
  import opened CliTypes

  datatype WcMode = ModeRun | ModeHelp | ModeVersion

  datatype WcCmdRaw = WcCmdRaw(
    mode: WcMode,
    lines: bool,
    words: bool,
    chars: bool,
    bytes: bool,
    maxLine: bool,
    operands: seq<string>
  )

  // The long options in the order of GNU's `longopts`.
  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([
                          OptionDecl("wc.bytes", ['c'], ["bytes"], NoArg),
                          OptionDecl("wc.chars", ['m'], ["chars"], NoArg),
                          OptionDecl("wc.lines", ['l'], ["lines"], NoArg),
                          OptionDecl("wc.words", ['w'], ["words"], NoArg),
                          UnsupportedOption([], ["debug"], NoArg),
                          UnsupportedOption([], ["files0-from"], ReqArg),
                          OptionDecl("wc.max_line_length", ['L'], ["max-line-length"], NoArg),
                          UnsupportedOption([], ["total"], ReqArg),
                          OptionDecl("wc.help", [], ["help"], NoArg, Exits),
                          OptionDecl("wc.version", [], ["version"], NoArg, Exits)
                        ]);
  }

  // The reader stops at the first --help or --version. Without a selected count, wc shows lines, words and bytes.
  method Decode(parsed: ParsedArgs) returns (raw: WcCmdRaw)
  {
    raw := WcCmdRaw(ModeRun, false, false, false, false, false, parsed.positionals);
    for i := 0 to |parsed.options|
    {
      match parsed.options[i].key
      case "wc.help" => return raw.(mode := ModeHelp);
      case "wc.version" => return raw.(mode := ModeVersion);
      case "wc.lines" => raw := raw.(lines := true);
      case "wc.words" => raw := raw.(words := true);
      case "wc.chars" => raw := raw.(chars := true);
      case "wc.bytes" => raw := raw.(bytes := true);
      case "wc.max_line_length" => raw := raw.(maxLine := true);
      case _ =>
    }
    if !(raw.lines || raw.words || raw.chars || raw.bytes || raw.maxLine) {
      raw := raw.(lines := true, words := true, bytes := true);
    }
  }
}
