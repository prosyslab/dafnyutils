include "../../../core/CliTypes.dfy"

module PathchkSchema {
  import opened CliTypes

  datatype PathchkMode = ModeRun | ModeHelp | ModeVersion

  // `basic` is -p and `extra` is -P. --portability sets both.
  datatype PathchkCmdRaw = PathchkCmdRaw(mode: PathchkMode, basic: bool, extra: bool, operands: seq<string>)

  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([
                          OptionDecl("pathchk.portability", [], ["portability"], NoArg),
                          OptionDecl("pathchk.help", [], ["help"], NoArg, Exits),
                          OptionDecl("pathchk.version", [], ["version"], NoArg, Exits),
                          OptionDecl("pathchk.basic", ['p'], [], NoArg),
                          OptionDecl("pathchk.extra", ['P'], [], NoArg)
                        ]);
  }

  // The reader stops at the first --help, --version or operand.
  method Decode(parsed: ParsedArgs) returns (raw: PathchkCmdRaw)
  {
    var keys := set option | option in parsed.options :: option.key;
    var mode := if "pathchk.help" in keys then ModeHelp
    else if "pathchk.version" in keys then ModeVersion
    else ModeRun;
    var both := "pathchk.portability" in keys;
    raw := PathchkCmdRaw(
      mode, both || "pathchk.basic" in keys, both || "pathchk.extra" in keys, parsed.positionals);
  }
}
