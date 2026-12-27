include "../../../core/CliText.dfy"
include "../../../core/CliTypes.dfy"
include "../../../core/World.dfy"

module MvSchema {
  import BenchWorld
  import CliText
  import CliTypes

  // ModeRejected: the command line is refused with this diagnostic and exit status 1.
  datatype MvMode = ModeRun | ModeRejected(diagnostic: BenchWorld.Bytes) | ModeHelp | ModeVersion
  datatype OverwriteMode = OverwriteDefault | OverwriteSkip
  datatype BackupMode = BackupOff | BackupSimple | BackupNumbered | BackupExisting
  datatype UpdateMode = UpdateAll | UpdateOlder | UpdateNone | UpdateNoneFail

  // `mode` is what the options decide while they are read. The value of --backup is checked later.
  datatype MvCmdRaw = MvCmdRaw(
    mode: MvMode,
    noTargetDirectory: bool,
    overwriteMode: OverwriteMode,
    verbose: bool,
    debug: bool,
    stripTrailingSlashes: bool,
    targetDirectory: string,
    makeBackups: bool,
    backupControl: string,
    backupSuffix: string,
    updateMode: UpdateMode,
    operands: seq<string>
  )

  datatype MvCmd = MvCmd(
    mode: MvMode,
    noTargetDirectory: bool,
    overwriteMode: OverwriteMode,
    verbose: bool,
    debug: bool,
    stripTrailingSlashes: bool,
    targetDirectory: string,
    backupMode: BackupMode,
    backupSuffix: string,
    updateMode: UpdateMode,
    operands: seq<string>
  )

  function BackupWords(): seq<(string, BackupMode)>
  {
    [
      ("none", BackupOff), ("off", BackupOff),
      ("simple", BackupSimple), ("never", BackupSimple),
      ("existing", BackupExisting), ("nil", BackupExisting),
      ("numbered", BackupNumbered), ("t", BackupNumbered)
    ]
  }

  function UpdateWords(): seq<(string, UpdateMode)>
  {
    [("all", UpdateAll), ("none", UpdateNone), ("none-fail", UpdateNoneFail), ("older", UpdateOlder)]
  }

  // GNU reports a wrong number of operands before it looks at the value of --backup.
  predicate OperandCountAccepted(raw: MvCmdRaw)
  {
    if raw.targetDirectory != "" then |raw.operands| >= 1 && !raw.noTargetDirectory
    else |raw.operands| >= 2 && (raw.noTargetDirectory ==> |raw.operands| == 2)
  }

  function Command(raw: MvCmdRaw): MvCmd
  {
    var control := if raw.backupControl == "" then CliText.WordMatched(BackupExisting)
                   else CliText.MatchWord(raw.backupControl, BackupWords());
    var mode :=
      if raw.mode == ModeRun && raw.makeBackups && !control.WordMatched? && OperandCountAccepted(raw) then
        ModeRejected(CliText.InvalidWordText("mv", "backup type", raw.backupControl, BackupWords()))
      else
        raw.mode;
    MvCmd(
      mode,
      raw.noTargetDirectory,
      raw.overwriteMode,
      raw.verbose || raw.debug,
      raw.debug,
      raw.stripTrailingSlashes,
      raw.targetDirectory,
      if raw.makeBackups && control.WordMatched? then control.meaning else BackupOff,
      if raw.backupSuffix == "" then "~" else raw.backupSuffix,
      raw.updateMode,
      raw.operands
    )
  }

  method Schema() returns (s: CliTypes.CliSchema)
  {
    s := CliTypes.CliSchema(
      [
        CliTypes.OptionDecl("mv.backup", ['b'], [], CliTypes.NoArg),
        CliTypes.OptionDecl("mv.backup", [], ["backup"], CliTypes.OptArg),
        CliTypes.UnsupportedOption(['Z'], ["context"], CliTypes.NoArg),
        CliTypes.OptionDecl("mv.debug", [], ["debug"], CliTypes.NoArg),
        CliTypes.UnsupportedOption([], ["exchange"], CliTypes.NoArg),
        CliTypes.OptionDecl("mv.force", ['f'], ["force"], CliTypes.NoArg),
        CliTypes.UnsupportedOption(['i'], ["interactive"], CliTypes.NoArg),
        CliTypes.OptionDecl("mv.no_clobber", ['n'], ["no-clobber"], CliTypes.NoArg),
        CliTypes.OptionDecl("mv.no_copy", [], ["no-copy"], CliTypes.NoArg),
        CliTypes.OptionDecl("mv.no_target_directory", ['T'], ["no-target-directory"], CliTypes.NoArg),
        CliTypes.OptionDecl("mv.strip_trailing_slashes", [], ["strip-trailing-slashes"], CliTypes.NoArg),
        CliTypes.OptionDecl("mv.suffix", ['S'], ["suffix"], CliTypes.ReqArg),
        CliTypes.OptionDecl("mv.target_directory", ['t'], ["target-directory"], CliTypes.ReqArg),
        CliTypes.OptionDecl("mv.update", ['u'], [], CliTypes.NoArg),
        CliTypes.OptionDecl("mv.update", [], ["update"], CliTypes.OptArg),
        CliTypes.OptionDecl("mv.verbose", ['v'], ["verbose"], CliTypes.NoArg),
        CliTypes.OptionDecl("mv.help", [], ["help"], CliTypes.NoArg, CliTypes.Exits),
        CliTypes.OptionDecl("mv.version", [], ["version"], CliTypes.NoArg, CliTypes.Exits)
      ]
    );
  }

  method Decode(p: CliTypes.ParsedArgs) returns (raw: MvCmdRaw)
  {
    raw := MvCmdRaw(
      ModeRun, false, OverwriteDefault, false, false, false, "", false, "", "", UpdateAll, p.positionals
    );
    var hasTarget := false;
    var i := 0;
    while i < |p.options| && raw.mode == ModeRun
    {
      var occ := p.options[i];
      var value := match occ.value case Some(text) => text case None => "";
      match occ.key {
        case "mv.backup" =>
          raw := raw.(makeBackups := true, backupControl := if occ.value.Some? then value else raw.backupControl);
        case "mv.debug" => raw := raw.(debug := true);
        case "mv.force" => raw := raw.(overwriteMode := OverwriteDefault);
        case "mv.no_clobber" => raw := raw.(overwriteMode := OverwriteSkip);
        case "mv.no_target_directory" => raw := raw.(noTargetDirectory := true);
        case "mv.strip_trailing_slashes" => raw := raw.(stripTrailingSlashes := true);
        case "mv.suffix" => raw := raw.(makeBackups := true, backupSuffix := value);
        case "mv.target_directory" =>
          if hasTarget {
            raw := raw.(mode := ModeRejected("mv: multiple target directories specified\n"));
          }
          hasTarget := true;
          raw := raw.(targetDirectory := value);
        case "mv.update" =>
          raw := raw.(updateMode := UpdateOlder);
          if occ.value.Some? {
            match CliText.MatchWord(value, UpdateWords()) {
              case WordMatched(mode) => raw := raw.(updateMode := mode);
              case _ =>
                raw := raw.(mode := ModeRejected(CliText.InvalidWordText("mv", "--update", value, UpdateWords())));
            }
          }
        case "mv.verbose" => raw := raw.(verbose := true);
        case "mv.help" => raw := raw.(mode := ModeHelp);
        case "mv.version" => raw := raw.(mode := ModeVersion);
        case _ =>
      }
      i := i + 1;
    }
  }
}
