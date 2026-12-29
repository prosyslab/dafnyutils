include "../../../core/CliTypes.dfy"
include "../../../core/CliText.dfy"

module RmSchema {
  import opened CliTypes
  import CliText

  datatype RmMode =
    | ModeRun
    | ModeHelp
    | ModeVersion
      // The options ask for a prompt, which the benchmark leaves out.
    | ModeInteractive
    | ModeInvalidInteractive(value: string)
    | ModeInvalidPreserve(value: string)
    | ModeAbbreviatedNoPreserve
      // A command-line error. `arguments` are the arguments after the program name: GNU looks among them
      // for a file whose name was read as an option.
    | ModeUsageError(error: ParseError, arguments: seq<string>)

  datatype RmCmdRaw = RmCmdRaw(mode: RmMode, operands: seq<string>,
                               force: bool, verbose: bool, recursive: bool, directory: bool,
                               oneFileSystem: bool, preserveRoot: bool, preserveAll: bool)

  // When to prompt, as the words of --interactive=WHEN say.
  datatype When = Never | Once | Always

  function WhenWords(): seq<(string, When)>
  {
    [("never", Never), ("no", Never), ("none", Never), ("once", Once), ("always", Always), ("yes", Always)]
  }

  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([
                          OptionDecl("rm.force", ['f'], ["force"], NoArg),
                          OptionDecl("rm.always", ['i'], [], NoArg),
                          OptionDecl("rm.once", ['I'], [], NoArg),
                          OptionDecl("rm.interactive", [], ["interactive"], OptArg),
                          OptionDecl("rm.one_file_system", [], ["one-file-system"], NoArg),
                          OptionDecl("rm.no_preserve_root", [], ["no-preserve-root"], NoArg),
                          OptionDecl("rm.preserve_root", [], ["preserve-root"], OptArg),
                          OptionDecl("rm.tty", [], ["-presume-input-tty"], NoArg),
                          OptionDecl("rm.recursive", ['r', 'R'], ["recursive"], NoArg),
                          OptionDecl("rm.directory", ['d'], ["dir"], NoArg),
                          OptionDecl("rm.verbose", ['v'], ["verbose"], NoArg),
                          OptionDecl("rm.help", [], ["help"], NoArg, Exits),
                          OptionDecl("rm.version", [], ["version"], NoArg, Exits)
                        ]);
  }

  // The options are read in order. A value that GNU rejects ends the reading; so do --help and --version,
  // which are the last recorded options. -f, -i, -I and --interactive override each other.
  method Decode(parsed: ParsedArgs) returns (raw: RmCmdRaw)
  {
    raw := RmCmdRaw(ModeRun, parsed.positionals, false, false, false, false, false, true, false);
    var interactive := Never;
    var asked := false;
    var presumedTty := false;
    for i := 0 to |parsed.options|
    {
      var option := parsed.options[i];
      if option.key == "rm.help" { raw := raw.(mode := ModeHelp); return; }
      if option.key == "rm.version" { raw := raw.(mode := ModeVersion); return; }
      if option.key == "rm.force" { raw := raw.(force := true); interactive, asked := Never, true; }
      if option.key == "rm.always" { raw := raw.(force := false); interactive, asked := Always, true; }
      if option.key == "rm.once" { raw := raw.(force := false); interactive, asked := Once, true; }
      if option.key == "rm.tty" { presumedTty := true; }
      if option.key == "rm.interactive" {
        var value := if option.value.Some? then option.value.value else "always";
        var word := CliText.MatchWord(value, WhenWords());
        if !word.WordMatched? { raw := raw.(mode := ModeInvalidInteractive(value)); return; }
        interactive, asked := word.meaning, true;
        if interactive != Never { raw := raw.(force := false); }
      }
      if option.key == "rm.recursive" { raw := raw.(recursive := true); }
      if option.key == "rm.directory" { raw := raw.(directory := true); }
      if option.key == "rm.verbose" { raw := raw.(verbose := true); }
      if option.key == "rm.one_file_system" { raw := raw.(oneFileSystem := true); }
      if option.key == "rm.preserve_root" {
        raw := raw.(preserveRoot := true);
        if option.value.Some? {
          if option.value.value != "all" { raw := raw.(mode := ModeInvalidPreserve(option.value.value)); return; }
          raw := raw.(preserveAll := true);
        }
      }
      if option.key == "rm.no_preserve_root" {
        if option.rawToken != "--no-preserve-root" { raw := raw.(mode := ModeAbbreviatedNoPreserve); return; }
        raw := raw.(preserveRoot := false);
      }
    }
    // Without -f, -i, -I or --interactive, GNU prompts only if standard input is a terminal.
    if |raw.operands| > 0 &&
       (interactive == Always || (interactive == Once && (raw.recursive || |raw.operands| > 3)) ||
        (presumedTty && !(asked && interactive == Never))) {
      raw := raw.(mode := ModeInteractive);
    }
  }
}
