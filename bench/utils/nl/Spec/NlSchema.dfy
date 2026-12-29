include "../../../core/CliTypes.dfy"

module NlSchema {
  import opened CliTypes

  datatype NlMode = ModeRun | ModeHelp | ModeVersion

  // What GNU nl can complain about while it reads the command line: an option value or a command-line error.
  datatype Given = BodyStyleGiven(value: string) | NumberFormatGiven(value: string) | BadOption(error: ParseError)

  // `bodyStyle`, `numberFormat` and `separator` are the values of the last -b, -n and -s. `given` holds the
  // values of all -b and -n and all command-line errors, in command-line order.
  datatype NlCmdRaw = NlCmdRaw(
    mode: NlMode,
    bodyStyle: OptionalString,
    numberFormat: OptionalString,
    separator: OptionalString,
    given: seq<Given>,
    operands: seq<string>
  )

  // The long options in the order of GNU's `longopts`.
  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([
                          UnsupportedOption(['h'], ["header-numbering"], ReqArg),
                          OptionDecl("nl.body_numbering", ['b'], ["body-numbering"], ReqArg),
                          UnsupportedOption(['f'], ["footer-numbering"], ReqArg),
                          UnsupportedOption(['v'], ["starting-line-number"], ReqArg),
                          UnsupportedOption(['i'], ["line-increment"], ReqArg),
                          UnsupportedOption(['p'], ["no-renumber"], NoArg),
                          UnsupportedOption(['l'], ["join-blank-lines"], ReqArg),
                          OptionDecl("nl.number_separator", ['s'], ["number-separator"], ReqArg),
                          UnsupportedOption(['w'], ["number-width"], ReqArg),
                          OptionDecl("nl.number_format", ['n'], ["number-format"], ReqArg),
                          UnsupportedOption(['d'], ["section-delimiter"], ReqArg),
                          OptionDecl("nl.help", [], ["help"], NoArg, Exits),
                          OptionDecl("nl.version", [], ["version"], NoArg, Exits)
                        ]);
  }

  // GNU reports a bad value or option and reads on. The reader stops at the first --help or --version.
  method Decode(parsed: ParsedArgs, errors: seq<LocatedError>) returns (raw: NlCmdRaw)
  {
    raw := NlCmdRaw(ModeRun, None, None, None, [], parsed.positionals);
    var reported := 0;
    for i := 0 to |parsed.options|
      invariant 0 <= reported <= |errors|
    {
      while reported < |errors| && errors[reported].optionsBefore <= i
        invariant 0 <= reported <= |errors|
      {
        raw := raw.(given := raw.given + [BadOption(errors[reported].error)]);
        reported := reported + 1;
      }
      var value := parsed.options[i].value;
      match parsed.options[i].key
      case "nl.help" => return raw.(mode := ModeHelp);
      case "nl.version" => return raw.(mode := ModeVersion);
      case "nl.body_numbering" =>
        if value.Some? {
          raw := raw.(bodyStyle := value, given := raw.given + [BodyStyleGiven(value.value)]);
        }
      case "nl.number_format" =>
        if value.Some? {
          raw := raw.(numberFormat := value, given := raw.given + [NumberFormatGiven(value.value)]);
        }
      case "nl.number_separator" => raw := raw.(separator := value);
      case _ =>
    }
    while reported < |errors|
      invariant 0 <= reported <= |errors|
    {
      raw := raw.(given := raw.given + [BadOption(errors[reported].error)]);
      reported := reported + 1;
    }
  }
}
