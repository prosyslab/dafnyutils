include "../../../core/CliTypes.dfy"

module HeadSchema {
  import opened CliTypes

  datatype HeadMode = ModeRun | ModeHelp | ModeVersion | ModeDigit(digit: char)
  datatype CountUnit = CountLines | CountBytes

  // Which operands get a header: all of several (the default), none (-q) or all (-v).
  datatype Headers = ByNumber | Never | Always

  // The value of a -c or -n as it was given.
  datatype CountArg = CountArg(unit: CountUnit, text: string)

  // `counts` are the values of -c and -n in the order in which they were read. `oldForm` is an old argument such
  // as -5q without its "-", or "".
  datatype HeadCmdRaw = HeadCmdRaw(
    mode: HeadMode, counts: seq<CountArg>, headers: Headers, zeroTerminated: bool, oldForm: string,
    operands: seq<string>)

  // The long options in the order of GNU's `longopts`, then the digits, which GNU knows only to refuse them.
  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([
                          OptionDecl("head.bytes", ['c'], ["bytes"], ReqArg),
                          OptionDecl("head.lines", ['n'], ["lines"], ReqArg),
                          UnsupportedOption([], ["-presume-input-pipe"], NoArg),
                          OptionDecl("head.quiet", ['q'], ["quiet", "silent"], NoArg),
                          OptionDecl("head.verbose", ['v'], ["verbose"], NoArg),
                          OptionDecl("head.zero_terminated", ['z'], ["zero-terminated"], NoArg),
                          OptionDecl("head.help", [], ["help"], NoArg, Exits),
                          OptionDecl("head.version", [], ["version"], NoArg, Exits),
                          OptionDecl("head.digit", "0123456789", [], NoArg, Exits)
                        ]);
  }

  // GNU takes a first argument of this shape out of the command line before getopt_long reads it.
  predicate IsOldForm(argument: string)
  {
    |argument| >= 2 && argument[0] == '-' && '0' <= argument[1] <= '9'
  }

  // The reader stops at the first --help, --version or digit.
  method Decode(parsed: ParsedArgs) returns (raw: HeadCmdRaw)
  {
    raw := HeadCmdRaw(ModeRun, [], ByNumber, false, "", parsed.positionals);
    for i := 0 to |parsed.options|
    {
      var option := parsed.options[i];
      match option.key
      case "head.help" => return raw.(mode := ModeHelp);
      case "head.version" => return raw.(mode := ModeVersion);
      case "head.digit" => if option.src.Short? { return raw.(mode := ModeDigit(option.src.ch)); }
      case "head.quiet" => raw := raw.(headers := Never);
      case "head.verbose" => raw := raw.(headers := Always);
      case "head.zero_terminated" => raw := raw.(zeroTerminated := true);
      case _ =>
        if option.value.Some? {
          var unit := if option.key == "head.bytes" then CountBytes else CountLines;
          raw := raw.(counts := raw.counts + [CountArg(unit, option.value.value)]);
        }
    }
  }
}
