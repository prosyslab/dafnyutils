include "../../../core/CliTypes.dfy"

module JoinSchema {
  import opened CliTypes

  datatype JoinMode = ModeRun | ModeHelp | ModeVersion

  // The later of --check-order and --nocheck-order wins.
  datatype Order = DefaultOrder | CheckOrder | NoCheckOrder

  // One argument. join reads options and operands in the order of the command line.
  datatype Arg =
    | Operand(text: string, literal: bool)       // literal: it stands after "--"
    | Flag                                        // -i, -z, --header and the order options
    | Unpairable(text: string, suppress: bool)    // -a, and -v with suppress
    | Filler(text: string)                        // -e
    | Tab(text: string)                           // -t
    | JoinField(side: nat, text: string)          // -1 and -2, and -j with side 0
    | ShortJoin(side: nat)                        // -j1 and -j2 written as one argument
    | Format(text: string)                        // -o

  // `args` are the arguments in their order. `last` is the last argument of the command line, and `errors` holds
  // the error of getopt_long that ended the reading, if there was one.
  datatype JoinCmdRaw = JoinCmdRaw(
    mode: JoinMode, ignoreCase: bool, zero: bool, header: bool, order: Order, args: seq<Arg>, last: string,
    errors: seq<ParseError>
  )

  // The long options in the order of GNU's `longopts`, then the options that only have a letter.
  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([
                          OptionDecl("join.ignore_case", ['i'], ["ignore-case"], NoArg),
                          OptionDecl("join.check_order", [], ["check-order"], NoArg),
                          OptionDecl("join.nocheck_order", [], ["nocheck-order"], NoArg),
                          OptionDecl("join.zero", ['z'], ["zero-terminated"], NoArg),
                          OptionDecl("join.header", [], ["header"], NoArg),
                          OptionDecl("join.help", [], ["help"], NoArg, Exits),
                          OptionDecl("join.version", [], ["version"], NoArg, Exits),
                          OptionDecl("join.a", ['a'], [], ReqArg),
                          OptionDecl("join.e", ['e'], [], ReqArg),
                          OptionDecl("join.1", ['1'], [], ReqArg),
                          OptionDecl("join.2", ['2'], [], ReqArg),
                          OptionDecl("join.j", ['j'], [], ReqArg),
                          OptionDecl("join.o", ['o'], [], ReqArg),
                          OptionDecl("join.t", ['t'], [], ReqArg),
                          OptionDecl("join.v", ['v'], [], ReqArg)
                        ]);
  }

  // What one occurrence adds to the arguments.
  function ArgOf(option: OptOccurrence): Arg
  {
    var value := if option.value.Some? then option.value.value else "";
    match option.key
    case "join.a" => Unpairable(value, false)
    case "join.v" => Unpairable(value, true)
    case "join.e" => Filler(value)
    case "join.t" => Tab(value)
    case "join.1" => JoinField(1, value)
    case "join.2" => JoinField(2, value)
    case "join.j" =>
      if option.rawToken == "-j1" then ShortJoin(1)
      else if option.rawToken == "-j2" then ShortJoin(2)
      else JoinField(0, value)
    case "join.o" => Format(value)
    case _ => Flag
  }

  // Only sorts the occurrences. The reader stops at the first --help or --version.
  method Decode(parsed: ParsedArgs) returns (raw: JoinCmdRaw)
  {
    raw := JoinCmdRaw(ModeRun, false, false, false, DefaultOrder, [], "", []);
    var operands: nat := 0;
    for i := 0 to |parsed.options|
      invariant operands <= |parsed.positionals|
    {
      var option := parsed.options[i];
      while operands < option.operandsBefore && operands < |parsed.positionals|
        invariant operands <= |parsed.positionals|
      {
        raw := raw.(args := raw.args + [Operand(parsed.positionals[operands], operands >= parsed.operandsAmongOptions)]);
        operands := operands + 1;
      }
      match option.key {
        case "join.help" => return raw.(mode := ModeHelp);
        case "join.version" => return raw.(mode := ModeVersion);
        case "join.ignore_case" => raw := raw.(ignoreCase := true);
        case "join.zero" => raw := raw.(zero := true);
        case "join.header" => raw := raw.(header := true);
        case "join.check_order" => raw := raw.(order := CheckOrder);
        case "join.nocheck_order" => raw := raw.(order := NoCheckOrder);
        case _ =>
      }
      raw := raw.(args := raw.args + [ArgOf(option)]);
    }
    while operands < |parsed.positionals|
      invariant operands <= |parsed.positionals|
    {
      raw := raw.(args := raw.args + [Operand(parsed.positionals[operands], operands >= parsed.operandsAmongOptions)]);
      operands := operands + 1;
    }
  }
}
