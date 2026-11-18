include "../../../core/CliTypes.dfy"
include "../../../core/Utf8.dfy"
include "../../../core/World.dfy"
include "../Impl/CliSupport.dfy"

module TsortSchema {
  import BenchWorld
  import CliTypes
  import CliModel
  import opened CliExtern
  import Utf8 = Utf8Semantics

  datatype TsortMode = ModeRun | ModeHelp | ModeVersion | ModeExtraOperand(operand: string)

  datatype TsortCmdRaw = TsortCmdRaw(
    mode: TsortMode,
    operands: seq<string>
  )

  method Schema() returns (schema: CliTypes.CliSchema)
  {
    schema := CliTypes.CliSchema(
      [
        CliTypes.OptionDecl("tsort.help", [], ["help"], CliTypes.NoArg),
        CliTypes.OptionDecl("tsort.version", [], ["version"], CliTypes.NoArg),
        CliTypes.OptionDecl("tsort.w", ['w'], [], CliTypes.NoArg)
      ], true
    );
  }

  method ParserConfig() returns (cfg: CliTypes.ParseConfig)
  {
    cfg := CliTypes.ParseConfig(CliTypes.GNU_Permute, true, true, true);
  }

  method Decode(parsed: CliTypes.ParsedArgs) returns (raw: TsortCmdRaw)
  {
    var seenHelp := false;
    var seenVersion := false;
    var helpTokenIndex := -1;
    var versionTokenIndex := -1;
    var i := 0;
    while i < |parsed.options|
      decreases |parsed.options| - i
    {
      var option := parsed.options[i];

      if option.key == "tsort.help" {
        seenHelp := true;
        if helpTokenIndex == -1 || option.tokenIndex < helpTokenIndex {
          helpTokenIndex := option.tokenIndex;
        }
      }
      if option.key == "tsort.version" {
        seenVersion := true;
        if versionTokenIndex == -1 || option.tokenIndex < versionTokenIndex {
          versionTokenIndex := option.tokenIndex;
        }
      }

      i := i + 1;
    }
    var mode := if seenHelp && (!seenVersion || helpTokenIndex <= versionTokenIndex) then
      ModeHelp
    else if seenVersion then
      ModeVersion
    else if |parsed.positionals| > 1 then
      ModeExtraOperand(parsed.positionals[1])
    else
      ModeRun;

    raw := TsortCmdRaw(mode, parsed.positionals);
  }

  function TryHelpText(): BenchWorld.Bytes { "Try 'tsort --help' for more information.\n" }

  function InvalidShort(token: string, index: nat): BenchWorld.Bytes
    requires index < |token|
    decreases |token| - index
  {
    if token[index] == 'w' && index + 1 < |token| then InvalidShort(token, index + 1)
    else [Utf8.EncodeChar(token[index])[0]]
  }

  function LongOption(token: string): string {
    var eq := CliModel.FindChar(token, '=');
    var name := if eq >= 0 then token[..eq] else token;
    if |name| > 2 && CliModel.HasPrefix(name, "--") then
      if CliModel.HasPrefix("help", name[2..]) then "--help"
      else if CliModel.HasPrefix("version", name[2..]) then "--version"
      else name
    else name
  }

  function ParseErrorText(err: CliTypes.ParseError): BenchWorld.Bytes {
    if err.kind == CliTypes.UnknownOption then
      if |err.rawToken| > 2 && err.rawToken[..2] == "--" then
        "tsort: unrecognized option '" + Utf8.Encode(err.rawToken) + "'\n" + TryHelpText()
      else if |err.rawToken| > 1 && err.rawToken[0] == '-' then
        "tsort: invalid option -- '" + InvalidShort(err.rawToken, 1) + "'\n" + TryHelpText()
      else "tsort: invalid option\n" + TryHelpText()
    else if err.kind == CliTypes.UnexpectedValue then
      "tsort: option '" + Utf8.Encode(LongOption(err.rawToken)) + "' doesn't allow an argument\n" + TryHelpText()
    else if err.kind == CliTypes.Ambiguous then
      "tsort: option '" + Utf8.Encode(err.rawToken) +
      "' is ambiguous; possibilities: '--help' '--version'\n" + TryHelpText()
    else "tsort: parse error at token '" + Utf8.Encode(err.rawToken) + "'\n"
  }

  method PlanParseFailure(err: CliTypes.ParseError, argv: seq<string>)
    returns (plan: CliTypes.CliPlan<TsortCmdRaw>)
    decreases *
  {
    if 0 < err.tokenIndex < |argv| {
      var schema := Schema();
      var cfg := ParserConfig();
      var result := Cli.Parse(argv[..err.tokenIndex], schema, cfg);
      if result.ParseSuccess? {
        var raw := Decode(result.parsed);
        if raw.mode == ModeHelp || raw.mode == ModeVersion {
          plan := CliTypes.CliRun(raw);
          return;
        }
      }
    }
    plan := CliTypes.CliEarlyExit(1, [], ParseErrorText(err));
  }
}
