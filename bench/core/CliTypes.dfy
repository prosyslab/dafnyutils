include "World.dfy"

// Option tables, parse results and command plans shared by schemas, specifications and the runner.
module CliTypes {
  import BW = BenchWorld

  datatype OptionArity = NoArg | ReqArg | OptArg

  // How getopt_long treats operands that come before options.
  // GNU_Permute: operands may be mixed with options, unless POSIXLY_CORRECT is set.
  // POSIX_StopAtFirst: the first operand ends the options (optstring starts with '+').
  // GNU_InOrder: like GNU_Permute, but POSIXLY_CORRECT has no effect (optstring starts with '-').
  datatype ArgOrderPolicy = GNU_Permute | POSIX_StopAtFirst | GNU_InOrder

  // What happens when the program meets the option.
  // Continues: the option is recorded and the next one is read.
  // Exits: GNU ends the run at this option, as for --help and --version. Nothing after it is read.
  // Unsupported: a valid GNU option that this benchmark leaves out. The reader remembers it and reads on.
  datatype OptionEffect = Continues | Exits | Unsupported

  // One row of an option table. The rows follow the order of the utility's `longopts` in GNU, because
  // the ambiguity diagnostic lists names in that order. Rows with the same key and arity are one option;
  // use a second row when another option stands between two of its names.
  datatype OptionDecl = OptionDecl(
    key: string,
    shorts: seq<char>,
    longs: seq<string>,
    arity: OptionArity,
    effect: OptionEffect := Continues
  )

  // The row of a GNU option that the benchmark leaves out. Its key cannot equal the key of another option.
  function UnsupportedOption(shorts: seq<char>, longs: seq<string>, arity: OptionArity): OptionDecl
    requires shorts != [] || longs != []
  {
    var name := if longs == [] then [shorts[0]] else longs[0];
    OptionDecl("unsupported:" + name, shorts, longs, arity, Unsupported)
  }

  datatype CliSchema = CliSchema(options: seq<OptionDecl>)

  // `continuesAfterError`: GNU reports the error and reads on (nl and du); every other utility ends there.
  // `numbersEndOptions`: an argument such as "-5" or "-.5" is an operand and ends the options (seq).
  datatype ParseConfig = ParseConfig(
    order: ArgOrderPolicy := GNU_Permute,
    continuesAfterError: bool := false,
    numbersEndOptions: bool := false
  )

  // A long name is the full name from the table, even if the command line has an abbreviation.
  datatype OptionSource = Short(ch: char) | Long(name: string)
  datatype OptionalString = None | Some(value: string)

  // `tokenIndex` and `rawToken` name the argument that holds the option.
  // `operandsBefore` operands stand before it on the command line.
  datatype OptOccurrence = OptOccurrence(
    key: string,
    src: OptionSource,
    value: OptionalString,
    tokenIndex: int,
    rawToken: string,
    operandsBefore: nat
  )

  // The options and operands that were read, each in command-line order. The first `operandsAmongOptions`
  // operands were met while options were still accepted. The others follow "--" or the operand that
  // ended the options.
  datatype ParsedArgs = ParsedArgs(
    options: seq<OptOccurrence>,
    positionals: seq<string>,
    operandsAmongOptions: nat
  )

  datatype ParseError =
    | UnknownShort(byte: BW.RawByte)                                // the first byte of the character
    | UnknownLong(argument: string)                                 // the whole argument, with any "=value"
    | AmbiguousLong(argument: string, possibilities: seq<string>)   // full names without "--"
    | UnexpectedValue(name: string)                                 // full name without "--"
    | MissingLongValue(name: string)                                // full name without "--"
    | MissingShortValue(ch: char)

  // `optionsBefore` options were read before the error.
  datatype LocatedError = LocatedError(optionsBefore: nat, error: ParseError)

  // Without errors, `parsed` is the whole command line up to the first option that exits.
  // Otherwise it is what was read before the first error, or everything if the utility reads on.
  // Left-out options are not in `parsed`. `unsupported` is the first one that was read, as "-c" or
  // "--full-name". It is None if an option that exits was read, because that option wins.
  datatype ParseResult = ParseResult(parsed: ParsedArgs, errors: seq<LocatedError>, unsupported: OptionalString)

  datatype CliPlan<CmdRaw> =
    | CliRun(raw: CmdRaw)
    | CliEarlyExit(exit: int, stdout: BW.RawBytes, stderr: BW.RawBytes)
}
