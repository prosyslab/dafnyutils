include "../../../core/CliTypes.dfy"

module PwdSchema {
  import opened CliTypes

  datatype PwdMode = ModeRun | ModeHelp | ModeVersion

  // Which of -L and -P came last.
  datatype PathChoice = NoChoice | ChoseLogical | ChosePhysical

  datatype PwdCmdRaw = PwdCmdRaw(mode: PwdMode, paths: PathChoice, operands: seq<string>)

  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([
                          OptionDecl("pwd.logical", ['L'], ["logical"], NoArg),
                          OptionDecl("pwd.physical", ['P'], ["physical"], NoArg),
                          OptionDecl("pwd.help", [], ["help"], NoArg, Exits),
                          OptionDecl("pwd.version", [], ["version"], NoArg, Exits)
                        ]);
  }

  // The reader stops at the first --help or --version.
  method Decode(parsed: ParsedArgs) returns (raw: PwdCmdRaw)
  {
    raw := PwdCmdRaw(ModeRun, NoChoice, parsed.positionals);
    for i := 0 to |parsed.options|
    {
      match parsed.options[i].key
      case "pwd.help" => return raw.(mode := ModeHelp);
      case "pwd.version" => return raw.(mode := ModeVersion);
      case "pwd.logical" => raw := raw.(paths := ChoseLogical);
      case _ => raw := raw.(paths := ChosePhysical);
    }
  }
}
