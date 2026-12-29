include "../../../core/CliTypes.dfy"

module TouchSchema {
  import opened CliTypes

  // What GNU judges while it reads the options: the text of one -t or the word of one --time.
  datatype Check = Stamp(text: string) | TimeWord(text: string)

  // How reading the command line ended. BadCommandLine is an error of the option reader; a refused -t or --time
  // that stands before it is still reported first.
  datatype Ending = Complete | Help | Version | BadCommandLine(error: ParseError)

  // `checks` holds the -t texts and --time words in the order in which they were read. `date` and `reference`
  // belong to the last -d and -r.
  datatype TouchCmdRaw = TouchCmdRaw(
    ending: Ending,
    checks: seq<Check>,
    noCreate: bool,
    noDereference: bool,
    access: bool,
    modification: bool,
    date: OptionalString,
    reference: OptionalString,
    files: seq<string>
  )

  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([
                          OptionDecl("touch.time", [], ["time"], ReqArg),
                          OptionDecl("touch.no-create", ['c'], ["no-create"], NoArg),
                          OptionDecl("touch.date", ['d'], ["date"], ReqArg),
                          OptionDecl("touch.reference", ['r'], ["reference"], ReqArg),
                          OptionDecl("touch.no-dereference", ['h'], ["no-dereference"], NoArg),
                          OptionDecl("touch.access", ['a'], [], NoArg),
                          OptionDecl("touch.ignored", ['f'], [], NoArg),
                          OptionDecl("touch.modification", ['m'], [], NoArg),
                          OptionDecl("touch.stamp", ['t'], [], ReqArg),
                          OptionDecl("touch.help", [], ["help"], NoArg, Exits),
                          OptionDecl("touch.version", [], ["version"], NoArg, Exits)
                        ]);
  }

  // The reader stops at the first --help or --version.
  method Decode(parsed: ParsedArgs) returns (raw: TouchCmdRaw)
  {
    raw := TouchCmdRaw(Complete, [], false, false, false, false, None, None, parsed.positionals);
    for i := 0 to |parsed.options|
    {
      var option := parsed.options[i];
      match option.key
      case "touch.help" => return raw.(ending := Help);
      case "touch.version" => return raw.(ending := Version);
      case "touch.no-create" => raw := raw.(noCreate := true);
      case "touch.no-dereference" => raw := raw.(noDereference := true);
      case "touch.access" => raw := raw.(access := true);
      case "touch.modification" => raw := raw.(modification := true);
      case "touch.date" => raw := raw.(date := option.value);
      case "touch.reference" => raw := raw.(reference := option.value);
      case "touch.stamp" =>
        if option.value.Some? {
          raw := raw.(checks := raw.checks + [Stamp(option.value.value)]);
        }
      case "touch.time" =>
        if option.value.Some? {
          raw := raw.(checks := raw.checks + [TimeWord(option.value.value)]);
        }
      case _ => // -f does nothing
    }
  }
}
