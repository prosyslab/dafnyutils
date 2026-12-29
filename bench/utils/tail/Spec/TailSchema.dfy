include "../../../core/CliTypes.dfy"

module TailSchema {
  import opened CliTypes

  datatype TailMode = ModeRun | ModeHelp | ModeVersion | ModeDigit(digit: char)
  datatype CountUnit = CountLines | CountBytes

  // Which operands get a header: all of several (the default), none (-q) or all (-v).
  datatype Headers = ByNumber | Never | Always

  // The value of a -c or -n as it was given.
  datatype CountArg = CountArg(unit: CountUnit, text: string)

  // `counts` are the values of -c and -n in the order in which they were read. `oldForm` is a first argument
  // such as -5 or +3c that GNU takes as a count, or "".
  datatype TailCmdRaw = TailCmdRaw(
    mode: TailMode, counts: seq<CountArg>, headers: Headers, zeroTerminated: bool, oldForm: string,
    operands: seq<string>)

  // The long options in the order of GNU's `longopts`, then -f and -F, which have no long name of their own, and
  // the digits, which GNU knows only to refuse them.
  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([
                          OptionDecl("tail.bytes", ['c'], ["bytes"], ReqArg),
                          UnsupportedOption([], ["debug"], NoArg),
                          UnsupportedOption([], ["follow"], OptArg),
                          OptionDecl("tail.lines", ['n'], ["lines"], ReqArg),
                          UnsupportedOption([], ["max-unchanged-stats"], ReqArg),
                          UnsupportedOption([], ["-disable-inotify"], NoArg),
                          UnsupportedOption([], ["pid"], ReqArg),
                          UnsupportedOption([], ["-presume-input-pipe"], NoArg),
                          OptionDecl("tail.quiet", ['q'], ["quiet"], NoArg),
                          UnsupportedOption([], ["retry"], NoArg),
                          OptionDecl("tail.quiet", [], ["silent"], NoArg),
                          UnsupportedOption(['s'], ["sleep-interval"], ReqArg),
                          OptionDecl("tail.verbose", ['v'], ["verbose"], NoArg),
                          OptionDecl("tail.zero_terminated", ['z'], ["zero-terminated"], NoArg),
                          UnsupportedOption(['f'], [], NoArg),
                          UnsupportedOption(['F'], [], NoArg),
                          OptionDecl("tail.help", [], ["help"], NoArg, Exits),
                          OptionDecl("tail.version", [], ["version"], NoArg, Exits),
                          OptionDecl("tail.digit", "0123456789", [], NoArg, Exits)
                        ]);
  }

  // An old form is "+" or "-", digits, then b, c or l, then f, each part optional; but "-" and "-c" are not one.
  predicate IsOldForm(argument: string)
  {
    |argument| > 0 && argument[0] in "+-" &&
    (argument[0] == '-' ==> argument != "-" && argument != "-c") &&
    exists end | end in ["", "b", "c", "l", "f", "bf", "cf", "lf"] ::
      |end| < |argument| && argument[|argument| - |end|..] == end &&
      forall i | 1 <= i < |argument| - |end| :: '0' <= argument[i] <= '9'
  }

  // GNU reads an old form only as the first argument, before at most one file or before "--" and at most one.
  predicate TakesOldForm(argv: seq<string>)
  {
    (|argv| == 2 ||
     (|argv| == 3 && !(|argv[2]| >= 2 && argv[2][0] == '-')) ||
     (3 <= |argv| <= 4 && argv[2] == "--")) &&
    IsOldForm(argv[1])
  }

  // The reader stops at the first --help, --version or digit.
  method Decode(parsed: ParsedArgs) returns (raw: TailCmdRaw)
  {
    raw := TailCmdRaw(ModeRun, [], ByNumber, false, "", parsed.positionals);
    for i := 0 to |parsed.options|
    {
      var option := parsed.options[i];
      match option.key
      case "tail.help" => return raw.(mode := ModeHelp);
      case "tail.version" => return raw.(mode := ModeVersion);
      case "tail.digit" => if option.src.Short? { return raw.(mode := ModeDigit(option.src.ch)); }
      case "tail.quiet" => raw := raw.(headers := Never);
      case "tail.verbose" => raw := raw.(headers := Always);
      case "tail.zero_terminated" => raw := raw.(zeroTerminated := true);
      case _ =>
        if option.value.Some? {
          var unit := if option.key == "tail.bytes" then CountBytes else CountLines;
          raw := raw.(counts := raw.counts + [CountArg(unit, option.value.value)]);
        }
    }
  }
}
