include "../../../core/CliTypes.dfy"

module PrintenvSchema {
  import CliTypes

  // ModeUsage: GNU accepts `-i` and `-u NAME` only to answer them with the usage line.
  datatype PrintenvMode = ModeRun | ModeHelp | ModeVersion | ModeUsage

  datatype PrintenvCmdRaw = PrintenvCmdRaw(
    mode: PrintenvMode,
    nullTerminated: bool,
    operands: seq<string>
  )

  method Schema() returns (s: CliTypes.CliSchema)
  {
    s := CliTypes.CliSchema(
      [
        CliTypes.OptionDecl("printenv.null", ['0'], ["null"], CliTypes.NoArg),
        CliTypes.OptionDecl("printenv.usage", ['i'], [], CliTypes.NoArg, CliTypes.Exits),
        CliTypes.OptionDecl("printenv.usage", ['u'], [], CliTypes.ReqArg, CliTypes.Exits),
        CliTypes.OptionDecl("printenv.help", [], ["help"], CliTypes.NoArg, CliTypes.Exits),
        CliTypes.OptionDecl("printenv.version", [], ["version"], CliTypes.NoArg, CliTypes.Exits)
      ]
    );
  }

  method Decode(p: CliTypes.ParsedArgs) returns (raw: PrintenvCmdRaw)
  {
    var mode := ModeRun;
    var nullTerminated := false;
    for i := 0 to |p.options| {
      match p.options[i].key {
        case "printenv.null" => nullTerminated := true;
        case "printenv.usage" => mode := ModeUsage;
        case "printenv.help" => mode := ModeHelp;
        case "printenv.version" => mode := ModeVersion;
        case _ =>
      }
    }
    raw := PrintenvCmdRaw(mode, nullTerminated, p.positionals);
  }
}
