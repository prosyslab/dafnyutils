include "../../../core/CliTypes.dfy"

module TruncateSchema {
  import opened CliTypes

  datatype TruncateMode = ModeRun | ModeHelp | ModeVersion

  // `sizes` are the texts of -s, in the order in which they were read. `reference` is the file of the last -r.
  datatype TruncateCmdRaw = TruncateCmdRaw(
    mode: TruncateMode,
    noCreate: bool,
    blocks: bool,
    reference: OptionalString,
    sizes: seq<string>,
    files: seq<string>
  )

  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([
                          OptionDecl("truncate.no-create", ['c'], ["no-create"], NoArg),
                          OptionDecl("truncate.io-blocks", ['o'], ["io-blocks"], NoArg),
                          OptionDecl("truncate.reference", ['r'], ["reference"], ReqArg),
                          OptionDecl("truncate.size", ['s'], ["size"], ReqArg),
                          OptionDecl("truncate.help", [], ["help"], NoArg, Exits),
                          OptionDecl("truncate.version", [], ["version"], NoArg, Exits)
                        ]);
  }

  // The reader stops at the first --help or --version.
  method Decode(parsed: ParsedArgs) returns (raw: TruncateCmdRaw)
  {
    raw := TruncateCmdRaw(ModeRun, false, false, None, [], parsed.positionals);
    for i := 0 to |parsed.options|
    {
      var option := parsed.options[i];
      match option.key
      case "truncate.help" => return raw.(mode := ModeHelp);
      case "truncate.version" => return raw.(mode := ModeVersion);
      case "truncate.no-create" => raw := raw.(noCreate := true);
      case "truncate.io-blocks" => raw := raw.(blocks := true);
      case "truncate.reference" => raw := raw.(reference := option.value);
      case _ =>
        if option.value.Some? {
          raw := raw.(sizes := raw.sizes + [option.value.value]);
        }
    }
  }
}
