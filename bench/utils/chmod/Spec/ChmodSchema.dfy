include "../../../core/CliTypes.dfy"

// The command line of GNU chmod (src/chmod.c). The options are sorted by what they say; the Spec gives
// them their meaning.
module ChmodSchema {
  import opened CliTypes

  datatype ChmodMode = ModeRun | ModeHelp | ModeVersion

  // -c and -v; the later one wins.
  datatype Verbosity = Quiet | ChangesOnly | Everything

  // -H, -L and -P; the later one wins.
  datatype Traversal = Unchosen | FollowOperands | FollowAll | FollowNone

  // --dereference and -h; the later one wins.
  datatype Dereference = Unstated | Referent | Link

  datatype ChmodCmdRaw = ChmodCmdRaw(
    mode: ChmodMode,
    recursive: bool,
    verbosity: Verbosity,
    silent: bool,
    preserveRoot: bool,
    dereference: Dereference,
    traversal: Traversal,
    reference: OptionalString,
    // The arguments that hold mode options such as -w, in command-line order.
    modeOptions: seq<string>,
    operands: seq<string>)

  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([
                          OptionDecl("chmod.changes", ['c'], ["changes"], NoArg),
                          OptionDecl("chmod.dereference", [], ["dereference"], NoArg),
                          OptionDecl("chmod.recursive", ['R'], ["recursive"], NoArg),
                          OptionDecl("chmod.no_dereference", ['h'], ["no-dereference"], NoArg),
                          OptionDecl("chmod.no_preserve_root", [], ["no-preserve-root"], NoArg),
                          OptionDecl("chmod.preserve_root", [], ["preserve-root"], NoArg),
                          OptionDecl("chmod.silent", [], ["quiet"], NoArg),
                          OptionDecl("chmod.reference", [], ["reference"], ReqArg),
                          OptionDecl("chmod.silent", ['f'], ["silent"], NoArg),
                          OptionDecl("chmod.verbose", ['v'], ["verbose"], NoArg),
                          OptionDecl("chmod.help", [], ["help"], NoArg, Exits),
                          OptionDecl("chmod.version", [], ["version"], NoArg, Exits),
                          OptionDecl("chmod.traverse_H", ['H'], [], NoArg),
                          OptionDecl("chmod.traverse_L", ['L'], [], NoArg),
                          OptionDecl("chmod.traverse_P", ['P'], [], NoArg),
                          // Options that are parts of a MODE, as in -rwx.
                          OptionDecl("chmod.mode",
                                     ['r', 'w', 'x', 'X', 's', 't', 'u', 'g', 'o', 'a', ',', '+', '=',
                                      '0', '1', '2', '3', '4', '5', '6', '7'], [], OptArg)
                        ]);
  }

  // The options are read in order. --help and --version end the reading; they are the last recorded options.
  method Decode(parsed: ParsedArgs) returns (raw: ChmodCmdRaw)
  {
    raw := ChmodCmdRaw(ModeRun, false, Quiet, false, false, Unstated, Unchosen, None, [], parsed.positionals);
    for i := 0 to |parsed.options|
    {
      var option := parsed.options[i];
      if option.key == "chmod.help" { raw := raw.(mode := ModeHelp); return; }
      if option.key == "chmod.version" { raw := raw.(mode := ModeVersion); return; }
      if option.key == "chmod.changes" { raw := raw.(verbosity := ChangesOnly); }
      if option.key == "chmod.verbose" { raw := raw.(verbosity := Everything); }
      if option.key == "chmod.silent" { raw := raw.(silent := true); }
      if option.key == "chmod.recursive" { raw := raw.(recursive := true); }
      if option.key == "chmod.dereference" { raw := raw.(dereference := Referent); }
      if option.key == "chmod.no_dereference" { raw := raw.(dereference := Link); }
      if option.key == "chmod.preserve_root" { raw := raw.(preserveRoot := true); }
      if option.key == "chmod.no_preserve_root" { raw := raw.(preserveRoot := false); }
      if option.key == "chmod.reference" && option.value.Some? { raw := raw.(reference := option.value); }
      if option.key == "chmod.traverse_H" { raw := raw.(traversal := FollowOperands); }
      if option.key == "chmod.traverse_L" { raw := raw.(traversal := FollowAll); }
      if option.key == "chmod.traverse_P" { raw := raw.(traversal := FollowNone); }
      if option.key == "chmod.mode" { raw := raw.(modeOptions := raw.modeOptions + [option.rawToken]); }
    }
  }
}
