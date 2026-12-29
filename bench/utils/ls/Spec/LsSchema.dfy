include "../../../core/CliTypes.dfy"

module LsSchema {
  import opened CliTypes

  datatype LsMode = ModeRun | ModeHelp | ModeVersion | ModeUsageError(error: ParseError)
  datatype Hidden = HideDotFiles | AlmostAll | ShowAll
  datatype SortChoice = NoSortOption | BySize | ByTime
  datatype Dereference = NoDereferenceOption | FollowOperandLinks | FollowAllLinks
  datatype TimeField = Modified | Accessed | Changed | Born

  // What GNU judges while it reads the options: a SIZE of --block-size, a WORD of --time, and the field
  // that -u or -c chooses.
  datatype Given = SizeGiven(size: string) | WordGiven(word: string) | LetterGiven(field: TimeField)

  // `directories`: -d. `long`: -n. `blocks`: -s. `sort`: the last of -S and -t. `given` holds every SIZE,
  // every WORD of --time and every -u and -c, in command-line order. `style` is the last --time-style.
  datatype LsCmdRaw = LsCmdRaw(
    mode: LsMode, hidden: Hidden, directories: bool, long: bool, blocks: bool, sort: SortChoice,
    reverse: bool, dereference: Dereference, recursive: bool, given: seq<Given>, style: OptionalString,
    operands: seq<string>)

  // The options of GNU ls in the order of its `longopts`; the rows without a long name come last.
  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([
                          OptionDecl("ls.all", ['a'], ["all"], NoArg),
                          UnsupportedOption(['b'], ["escape"], NoArg),
                          OptionDecl("ls.directory", ['d'], ["directory"], NoArg),
                          UnsupportedOption(['D'], ["dired"], NoArg),
                          UnsupportedOption([], ["full-time"], NoArg),
                          UnsupportedOption([], ["group-directories-first"], NoArg),
                          UnsupportedOption(['h'], ["human-readable"], NoArg),
                          UnsupportedOption(['i'], ["inode"], NoArg),
                          UnsupportedOption(['k'], ["kibibytes"], NoArg),
                          OptionDecl("ls.numeric_long", ['n'], ["numeric-uid-gid"], NoArg),
                          UnsupportedOption(['G'], ["no-group"], NoArg),
                          UnsupportedOption(['q'], ["hide-control-chars"], NoArg),
                          OptionDecl("ls.reverse", ['r'], ["reverse"], NoArg),
                          OptionDecl("ls.blocks", ['s'], ["size"], NoArg),
                          UnsupportedOption(['w'], ["width"], ReqArg),
                          OptionDecl("ls.almost_all", ['A'], ["almost-all"], NoArg),
                          UnsupportedOption(['B'], ["ignore-backups"], NoArg),
                          UnsupportedOption(['F'], [], NoArg),
                          UnsupportedOption([], ["classify"], OptArg),
                          UnsupportedOption([], ["file-type"], NoArg),
                          UnsupportedOption([], ["si"], NoArg),
                          OptionDecl("ls.follow_operands", ['H'], ["dereference-command-line"], NoArg),
                          UnsupportedOption([], ["dereference-command-line-symlink-to-dir"], NoArg),
                          UnsupportedOption([], ["hide"], ReqArg),
                          UnsupportedOption(['I'], ["ignore"], ReqArg),
                          UnsupportedOption([], ["indicator-style"], ReqArg),
                          OptionDecl("ls.follow_all", ['L'], ["dereference"], NoArg),
                          UnsupportedOption(['N'], ["literal"], NoArg),
                          UnsupportedOption(['Q'], ["quote-name"], NoArg),
                          UnsupportedOption([], ["quoting-style"], ReqArg),
                          OptionDecl("ls.recursive", ['R'], ["recursive"], NoArg),
                          UnsupportedOption([], ["format"], ReqArg),
                          UnsupportedOption([], ["show-control-chars"], NoArg),
                          UnsupportedOption([], ["sort"], ReqArg),
                          UnsupportedOption(['T'], ["tabsize"], ReqArg),
                          OptionDecl("ls.time", [], ["time"], ReqArg),
                          OptionDecl("ls.time_style", [], ["time-style"], ReqArg),
                          UnsupportedOption([], ["zero"], NoArg),
                          UnsupportedOption([], ["color"], OptArg),
                          UnsupportedOption([], ["hyperlink"], OptArg),
                          OptionDecl("ls.block_size", [], ["block-size"], ReqArg),
                          UnsupportedOption(['Z'], ["context"], NoArg),
                          UnsupportedOption([], ["author"], NoArg),
                          OptionDecl("ls.help", [], ["help"], NoArg, Exits),
                          OptionDecl("ls.version", [], ["version"], NoArg, Exits),
                          OptionDecl("ls.change_time", ['c'], [], NoArg),
                          UnsupportedOption(['f'], [], NoArg),
                          UnsupportedOption(['g'], [], NoArg),
                          UnsupportedOption(['l'], [], NoArg),
                          UnsupportedOption(['m'], [], NoArg),
                          UnsupportedOption(['o'], [], NoArg),
                          UnsupportedOption(['p'], [], NoArg),
                          OptionDecl("ls.sort_time", ['t'], [], NoArg),
                          OptionDecl("ls.access_time", ['u'], [], NoArg),
                          UnsupportedOption(['v'], [], NoArg),
                          UnsupportedOption(['x'], [], NoArg),
                          UnsupportedOption(['C'], [], NoArg),
                          OptionDecl("ls.sort_size", ['S'], [], NoArg),
                          UnsupportedOption(['U'], [], NoArg),
                          UnsupportedOption(['X'], [], NoArg),
                          OptionDecl("ls.one_per_line", ['1'], [], NoArg)
                        ]);
  }

  // GNU ends the run at the first --help or --version. -1 changes nothing, because the output of this
  // benchmark is not a terminal.
  method Decode(parsed: ParsedArgs) returns (raw: LsCmdRaw)
  {
    raw := LsCmdRaw(ModeRun, HideDotFiles, false, false, false, NoSortOption, false, NoDereferenceOption, false, [],
                    None, parsed.positionals);
    for i := 0 to |parsed.options|
    {
      var option := parsed.options[i];
      match option.key
      case "ls.help" => return raw.(mode := ModeHelp);
      case "ls.version" => return raw.(mode := ModeVersion);
      case "ls.all" => raw := raw.(hidden := ShowAll);
      case "ls.almost_all" => raw := raw.(hidden := AlmostAll);
      case "ls.directory" => raw := raw.(directories := true);
      case "ls.numeric_long" => raw := raw.(long := true);
      case "ls.blocks" => raw := raw.(blocks := true);
      case "ls.reverse" => raw := raw.(reverse := true);
      case "ls.recursive" => raw := raw.(recursive := true);
      case "ls.sort_size" => raw := raw.(sort := BySize);
      case "ls.sort_time" => raw := raw.(sort := ByTime);
      case "ls.follow_operands" => raw := raw.(dereference := FollowOperandLinks);
      case "ls.follow_all" => raw := raw.(dereference := FollowAllLinks);
      case "ls.access_time" => raw := raw.(given := raw.given + [LetterGiven(Accessed)]);
      case "ls.change_time" => raw := raw.(given := raw.given + [LetterGiven(Changed)]);
      case "ls.time" =>
        if option.value.Some? {
          raw := raw.(given := raw.given + [WordGiven(option.value.value)]);
        }
      case "ls.block_size" =>
        if option.value.Some? {
          raw := raw.(given := raw.given + [SizeGiven(option.value.value)]);
        }
      case "ls.time_style" => raw := raw.(style := option.value);
      case _ =>
    }
  }
}
