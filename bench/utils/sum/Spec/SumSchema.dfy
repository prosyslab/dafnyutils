include "../../../core/World.dfy"
include "../../../core/CliTypes.dfy"
include "../Impl/CliSupport.dfy"

module SumSchema {
  import BenchWorld
  import CliTypes
  import CliModel

  datatype SumMode = ModeRunBSD | ModeRunSysv | ModeHelp | ModeVersion

  datatype SumCmdRaw = SumCmdRaw(
    seenHelp: bool,
    seenVersion: bool,
    seenR: bool,
    seenS: bool,
    helpTokenIndex: int,
    versionTokenIndex: int,
    rTokenIndex: int,
    sTokenIndex: int,
    operands: seq<string>)

  datatype Input = Stdin | File(path: BenchWorld.Path)

  datatype SumCmd = SumCmd(
    mode: SumMode,
    printNames: bool,
    inputs: seq<Input>
  )

  function HelpOrVersion(token: string): CliTypes.PriorRequest
  {
    if |token| > 2 && CliModel.HasPrefix(token, "--") && CliModel.HasPrefix("help", token[2..]) then
      CliTypes.RequestHelp
    else if |token| > 2 && CliModel.HasPrefix(token, "--") && CliModel.HasPrefix("version", token[2..]) then
      CliTypes.RequestVersion
    else
      CliTypes.RequestNone
  }

  function PriorRequest(argv: seq<string>, i: nat, limit: int): CliTypes.PriorRequest
    decreases |argv| - i
  {
    if i >= |argv| || i >= limit then
      CliTypes.RequestNone
    else if HelpOrVersion(argv[i]) != CliTypes.RequestNone then
      HelpOrVersion(argv[i])
    else
      PriorRequest(argv, i + 1, limit)
  }

  method Schema() returns (schema: CliTypes.CliSchema)
  {
    schema := CliTypes.CliSchema(
      [
        CliTypes.OptionDecl("sum.help", [], ["help"], CliTypes.NoArg),
        CliTypes.OptionDecl("sum.version", [], ["version"], CliTypes.NoArg),
        CliTypes.OptionDecl("sum.r", ['r'], [], CliTypes.NoArg),
        CliTypes.OptionDecl("sum.s", ['s'], ["sysv"], CliTypes.NoArg)
      ], true);
  }

  method ParserConfig() returns (cfg: CliTypes.ParseConfig)
  {
    cfg := CliTypes.ParseConfig(CliTypes.GNU_Permute, true, true, true);
  }

  method Decode(p: CliTypes.ParsedArgs) returns (raw: SumCmdRaw)
  {
    var seenHelp := false;
    var seenVersion := false;
    var seenR := false;
    var seenS := false;
    var helpTokenIndex := -1;
    var versionTokenIndex := -1;
    var rTokenIndex := -1;
    var sTokenIndex := -1;
    var i := 0;
    while i < |p.options|
      invariant 0 <= i <= |p.options|
      decreases |p.options| - i
    {
      var occurrence := p.options[i];
      if occurrence.key == "sum.r" {
        seenR := true;
        rTokenIndex := i;
      }
      if occurrence.key == "sum.s" {
        seenS := true;
        sTokenIndex := i;
      }
      if occurrence.key == "sum.help" {
        seenHelp := true;
        if helpTokenIndex == -1  {
          helpTokenIndex := i;
        }
      }
      if occurrence.key == "sum.version" {
        seenVersion := true;
        if versionTokenIndex == -1 {
          versionTokenIndex := i;
        }
      }
      i := i + 1;
    }

    raw := SumCmdRaw(
      seenHelp,
      seenVersion,
      seenR,
      seenS,
      helpTokenIndex,
      versionTokenIndex,
      rTokenIndex,
      sTokenIndex,
      p.positionals
    );
  }
}
