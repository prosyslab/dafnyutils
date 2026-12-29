include "../../../core/CliTypes.dfy"

// The command line of readlink. Rows follow the order of `longopts` in GNU. The canonicalize modes are left out.
module ReadlinkSchema {
  import CliTypes

  datatype ReadlinkMode = ModeRun | ModeHelp | ModeVersion
  // `verbose` is whether the last of -q, -s and -v is -v.
  datatype ReadlinkCmdRaw = ReadlinkCmdRaw(
    mode: ReadlinkMode, noNewline: bool, zero: bool, verbose: bool, operands: seq<string>)

  method Schema() returns (schema: CliTypes.CliSchema)
  {
    schema := CliTypes.CliSchema([
                                   CliTypes.UnsupportedOption(['f'], ["canonicalize"], CliTypes.NoArg),
                                   CliTypes.UnsupportedOption(['e'], ["canonicalize-existing"], CliTypes.NoArg),
                                   CliTypes.UnsupportedOption(['m'], ["canonicalize-missing"], CliTypes.NoArg),
                                   CliTypes.OptionDecl("noNewline", ['n'], ["no-newline"], CliTypes.NoArg),
                                   CliTypes.OptionDecl("quiet", ['q', 's'], ["quiet", "silent"], CliTypes.NoArg),
                                   CliTypes.OptionDecl("verbose", ['v'], ["verbose"], CliTypes.NoArg),
                                   CliTypes.OptionDecl("zero", ['z'], ["zero"], CliTypes.NoArg),
                                   CliTypes.OptionDecl("help", [], ["help"], CliTypes.NoArg, CliTypes.Exits),
                                   CliTypes.OptionDecl("version", [], ["version"], CliTypes.NoArg, CliTypes.Exits)
                                 ]);
  }

  method Decode(parsed: CliTypes.ParsedArgs) returns (raw: ReadlinkCmdRaw)
  {
    raw := ReadlinkCmdRaw(ModeRun, false, false, false, parsed.positionals);
    var i := 0;
    while i < |parsed.options|
      invariant 0 <= i <= |parsed.options|
      decreases |parsed.options| - i
    {
      var key := parsed.options[i].key;
      if key == "help" || key == "version" {
        return raw.(mode := if key == "help" then ModeHelp else ModeVersion);
      }
      if key == "noNewline" {
        raw := raw.(noNewline := true);
      } else if key == "zero" {
        raw := raw.(zero := true);
      } else if key == "quiet" {
        raw := raw.(verbose := false);
      } else if key == "verbose" {
        raw := raw.(verbose := true);
      }
      i := i + 1;
    }
  }
}
