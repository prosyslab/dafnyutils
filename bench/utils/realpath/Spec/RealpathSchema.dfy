include "../../../core/CliTypes.dfy"

// The command line of realpath. Rows follow the order of `longopts` in GNU.
module RealpathSchema {
  import CliTypes

  datatype Existence = AllButLast | Existing | Missing
  datatype Links = Physical | Logical | Strip
  // Unset if no option of the group is given; otherwise the value of the last one.
  datatype Choice<T> = Unset | Chosen(value: T)
  datatype RealpathMode = ModeRun | ModeHelp | ModeVersion
  datatype RealpathCmdRaw = RealpathCmdRaw(
    mode: RealpathMode, existence: Choice<Existence>, links: Choice<Links>, quiet: bool, zero: bool,
    relativeTo: CliTypes.OptionalString, relativeBase: CliTypes.OptionalString, operands: seq<string>)

  method Schema() returns (schema: CliTypes.CliSchema)
  {
    schema := CliTypes.CliSchema([
                                   CliTypes.OptionDecl("all", ['E'], ["canonicalize"], CliTypes.NoArg),
                                   CliTypes.OptionDecl("existing", ['e'], ["canonicalize-existing"], CliTypes.NoArg),
                                   CliTypes.OptionDecl("missing", ['m'], ["canonicalize-missing"], CliTypes.NoArg),
                                   CliTypes.OptionDecl("relativeTo", [], ["relative-to"], CliTypes.ReqArg),
                                   CliTypes.OptionDecl("relativeBase", [], ["relative-base"], CliTypes.ReqArg),
                                   CliTypes.OptionDecl("quiet", ['q'], ["quiet"], CliTypes.NoArg),
                                   CliTypes.OptionDecl("strip", ['s'], ["strip", "no-symlinks"], CliTypes.NoArg),
                                   CliTypes.OptionDecl("zero", ['z'], ["zero"], CliTypes.NoArg),
                                   CliTypes.OptionDecl("logical", ['L'], ["logical"], CliTypes.NoArg),
                                   CliTypes.OptionDecl("physical", ['P'], ["physical"], CliTypes.NoArg),
                                   CliTypes.OptionDecl("help", [], ["help"], CliTypes.NoArg, CliTypes.Exits),
                                   CliTypes.OptionDecl("version", [], ["version"], CliTypes.NoArg, CliTypes.Exits)
                                 ]);
  }

  method Decode(parsed: CliTypes.ParsedArgs) returns (raw: RealpathCmdRaw)
  {
    raw := RealpathCmdRaw(ModeRun, Unset, Unset, false, false, CliTypes.None, CliTypes.None, parsed.positionals);
    var i := 0;
    while i < |parsed.options|
      invariant 0 <= i <= |parsed.options|
      decreases |parsed.options| - i
    {
      var option := parsed.options[i];
      if option.key == "help" || option.key == "version" {
        return raw.(mode := if option.key == "help" then ModeHelp else ModeVersion);
      }
      if option.key == "all" {
        raw := raw.(existence := Chosen(AllButLast));
      } else if option.key == "existing" {
        raw := raw.(existence := Chosen(Existing));
      } else if option.key == "missing" {
        raw := raw.(existence := Chosen(Missing));
      } else if option.key == "logical" {
        raw := raw.(links := Chosen(Logical));
      } else if option.key == "physical" {
        raw := raw.(links := Chosen(Physical));
      } else if option.key == "strip" {
        raw := raw.(links := Chosen(Strip));
      } else if option.key == "quiet" {
        raw := raw.(quiet := true);
      } else if option.key == "zero" {
        raw := raw.(zero := true);
      } else if option.key == "relativeTo" {
        raw := raw.(relativeTo := option.value);
      } else if option.key == "relativeBase" {
        raw := raw.(relativeBase := option.value);
      }
      i := i + 1;
    }
  }
}
