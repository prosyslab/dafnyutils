include "../../../core/CliTypes.dfy"

module RmdirSchema {
  import opened CliTypes

  datatype RmdirMode = ModeRun | ModeHelp | ModeVersion
  datatype RmdirCmdRaw = RmdirCmdRaw(
    mode: RmdirMode, parents: bool, ignoreNonempty: bool, verbose: bool, operands: seq<string>)

  method Schema() returns (schema: CliSchema)
  {
    // --path is the deprecated name of --parents.
    schema := CliSchema([
                          OptionDecl("rmdir.ignore", [], ["ignore-fail-on-non-empty"], NoArg),
                          OptionDecl("rmdir.parents", ['p'], ["path", "parents"], NoArg),
                          OptionDecl("rmdir.verbose", ['v'], ["verbose"], NoArg),
                          OptionDecl("rmdir.help", [], ["help"], NoArg, Exits),
                          OptionDecl("rmdir.version", [], ["version"], NoArg, Exits)
                        ]);
  }

  // The reader stops at the first --help or --version.
  method Decode(parsed: ParsedArgs) returns (raw: RmdirCmdRaw)
  {
    var keys := set option | option in parsed.options :: option.key;
    var mode := if "rmdir.help" in keys then ModeHelp
    else if "rmdir.version" in keys then ModeVersion
    else ModeRun;
    raw := RmdirCmdRaw(
      mode, "rmdir.parents" in keys, "rmdir.ignore" in keys, "rmdir.verbose" in keys, parsed.positionals);
  }
}
