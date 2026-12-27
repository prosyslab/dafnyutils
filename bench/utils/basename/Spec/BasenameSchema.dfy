include "../../../core/CliTypes.dfy"

module BasenameSchema {
  import opened CliTypes

  datatype BasenameMode = ModeRun | ModeHelp | ModeVersion

  // `multiple`: every operand is a name, because of -a or -s.
  datatype BasenameCmdRaw = BasenameCmdRaw(
    mode: BasenameMode,
    multiple: bool,
    suffix: string,
    zeroTerminated: bool,
    operands: seq<string>
  )

  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([
                          OptionDecl("basename.multiple", ['a'], ["multiple"], NoArg),
                          OptionDecl("basename.suffix", ['s'], ["suffix"], ReqArg),
                          OptionDecl("basename.zero", ['z'], ["zero"], NoArg),
                          OptionDecl("basename.help", [], ["help"], NoArg, Exits),
                          OptionDecl("basename.version", [], ["version"], NoArg, Exits)
                        ]);
  }

  // The reader stops at the first --help or --version. The last -s decides.
  method Decode(parsed: ParsedArgs) returns (raw: BasenameCmdRaw)
  {
    raw := BasenameCmdRaw(ModeRun, false, "", false, parsed.positionals);
    for i := 0 to |parsed.options|
    {
      var option := parsed.options[i];
      match option.key
      case "basename.help" => return raw.(mode := ModeHelp);
      case "basename.version" => return raw.(mode := ModeVersion);
      case "basename.zero" => raw := raw.(zeroTerminated := true);
      case "basename.multiple" => raw := raw.(multiple := true);
      case _ =>
        raw := raw.(multiple := true, suffix := if option.value.Some? then option.value.value else "");
    }
  }
}
