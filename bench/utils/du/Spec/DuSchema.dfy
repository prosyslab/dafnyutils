include "../../../core/CliTypes.dfy"

module DuSchema {
  import opened CliTypes

  datatype DuMode = ModeRun | ModeHelp | ModeVersion

  // What the command line says about the unit of the sizes, and its errors. `option` is the name by which
  // GNU reports a refused SIZE: "-B" or "--block-size".
  datatype Given = BytesGiven | SizeGiven(option: string, size: string) | BadOption(error: ParseError)

  // `apparentSize`: --apparent-size or --bytes was read. `given` holds every --bytes, every SIZE of
  // --block-size and every command-line error, in command-line order.
  datatype DuCmdRaw = DuCmdRaw(mode: DuMode, apparentSize: bool, given: seq<Given>, operands: seq<string>)

  // The options of GNU du in the order of its `longopts`; -k and -m have no long name.
  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([
                          UnsupportedOption(['a'], ["all"], NoArg),
                          OptionDecl("du.apparent_size", ['A'], ["apparent-size"], NoArg),
                          OptionDecl("du.block_size", ['B'], ["block-size"], ReqArg),
                          OptionDecl("du.bytes", ['b'], ["bytes"], NoArg),
                          UnsupportedOption(['l'], ["count-links"], NoArg),
                          UnsupportedOption(['L'], ["dereference"], NoArg),
                          UnsupportedOption(['D', 'H'], ["dereference-args"], NoArg),
                          UnsupportedOption([], ["exclude"], ReqArg),
                          UnsupportedOption(['X'], ["exclude-from"], ReqArg),
                          UnsupportedOption([], ["files0-from"], ReqArg),
                          UnsupportedOption(['h'], ["human-readable"], NoArg),
                          UnsupportedOption([], ["inodes"], NoArg),
                          UnsupportedOption([], ["si"], NoArg),
                          UnsupportedOption(['d'], ["max-depth"], ReqArg),
                          UnsupportedOption(['0'], ["null"], NoArg),
                          UnsupportedOption(['P'], ["no-dereference"], NoArg),
                          UnsupportedOption(['x'], ["one-file-system"], NoArg),
                          UnsupportedOption(['S'], ["separate-dirs"], NoArg),
                          OptionDecl("du.summarize", ['s'], ["summarize"], NoArg),
                          UnsupportedOption(['c'], ["total"], NoArg),
                          UnsupportedOption(['t'], ["threshold"], ReqArg),
                          UnsupportedOption([], ["time"], OptArg),
                          UnsupportedOption([], ["time-style"], ReqArg),
                          OptionDecl("du.help", [], ["help"], NoArg, Exits),
                          OptionDecl("du.version", [], ["version"], NoArg, Exits),
                          UnsupportedOption(['k'], [], NoArg),
                          UnsupportedOption(['m'], [], NoArg)
                        ]);
  }

  // GNU reports a command-line error and reads on. The reader stops at the first --help or --version.
  // --summarize changes nothing for a FILE that is not a directory.
  method Decode(parsed: ParsedArgs, errors: seq<LocatedError>) returns (raw: DuCmdRaw)
  {
    raw := DuCmdRaw(ModeRun, false, [], parsed.positionals);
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
      var option := parsed.options[i];
      match option.key
      case "du.help" => return raw.(mode := ModeHelp);
      case "du.version" => return raw.(mode := ModeVersion);
      case "du.apparent_size" => raw := raw.(apparentSize := true);
      case "du.bytes" => raw := raw.(apparentSize := true, given := raw.given + [BytesGiven]);
      case "du.block_size" =>
        if option.value.Some? {
          var name := match option.src case Short(_) => "-B" case Long(long) => "--" + long;
          raw := raw.(given := raw.given + [SizeGiven(name, option.value.value)]);
        }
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
