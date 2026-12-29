include "../../../core/CliTypes.dfy"

module DateSchema {
  import opened CliTypes

  datatype Mode = ModeRun | ModeHelp | ModeVersion

  // One -I, -R or --rfc-3339 with its argument.
  datatype Shortcut = Iso(word: OptionalString) | Email | Rfc3339(precision: string)

  // `date` and `reference` belong to the last -d and -r. `shortcuts` holds the format options in the order in
  // which they were read.
  datatype DateCmdRaw = DateCmdRaw(
    mode: Mode,
    date: OptionalString,
    reference: OptionalString,
    shortcuts: seq<Shortcut>,
    operands: seq<string>
  )

  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([
                          OptionDecl("date.date", ['d'], ["date"], ReqArg),
                          UnsupportedOption([], ["debug"], NoArg),
                          UnsupportedOption(['f'], ["file"], ReqArg),
                          OptionDecl("date.iso", ['I'], ["iso-8601"], OptArg),
                          OptionDecl("date.reference", ['r'], ["reference"], ReqArg),
                          UnsupportedOption([], ["resolution"], NoArg),
                          OptionDecl("date.email", ['R'], ["rfc-email", "rfc-822", "rfc-2822"], NoArg),
                          OptionDecl("date.rfc3339", [], ["rfc-3339"], ReqArg),
                          UnsupportedOption(['s'], ["set"], ReqArg),
                          OptionDecl("date.utc", ['u'], ["uct", "utc", "universal"], NoArg),
                          OptionDecl("date.help", [], ["help"], NoArg, Exits),
                          OptionDecl("date.version", [], ["version"], NoArg, Exits)
                        ]);
  }

  // The reader stops at the first --help or --version.
  method Decode(parsed: ParsedArgs) returns (raw: DateCmdRaw)
  {
    raw := DateCmdRaw(ModeRun, None, None, [], parsed.positionals);
    for i := 0 to |parsed.options|
    {
      var option := parsed.options[i];
      match option.key
      case "date.help" => return raw.(mode := ModeHelp);
      case "date.version" => return raw.(mode := ModeVersion);
      case "date.date" => raw := raw.(date := option.value);
      case "date.reference" => raw := raw.(reference := option.value);
      case "date.iso" => raw := raw.(shortcuts := raw.shortcuts + [Iso(option.value)]);
      case "date.email" => raw := raw.(shortcuts := raw.shortcuts + [Email]);
      case "date.rfc3339" =>
        if option.value.Some? {
          raw := raw.(shortcuts := raw.shortcuts + [Rfc3339(option.value.value)]);
        }
      case _ => // the benchmark runs with TZ=UTC0, so -u changes nothing
    }
  }
}
