include "../../../core/CliTypes.dfy"
include "../../../core/World.dfy"

module UniqSchema {
  import BenchWorld
  import CliTypes

  datatype UniqMode =
    | ModeRun
    | ModeHelp
    | ModeVersion
    | ModeUnsupportedOutput(output: string)
    | ModeUnsupportedSkipChars(operand: string)
    | ModeExtraOperand(operand: string)

  datatype Input = Stdin | File(path: BenchWorld.Path)

  // The first `operandsAmongOptions` operands were met before "--".
  datatype UniqCmdRaw = UniqCmdRaw(
    seenCount: bool,
    seenRepeated: bool,
    seenUnique: bool,
    seenIgnoreCase: bool,
    skipFields: nat,
    seenHelp: bool,
    seenVersion: bool,
    operands: seq<string>,
    operandsAmongOptions: nat
  )

  datatype UniqCmd = UniqCmd(
    mode: UniqMode,
    countOccurrences: bool,
    outputUnique: bool,
    outputRepeated: bool,
    ignoreCase: bool,
    skipFields: nat,
    input: Input
  )

  method Schema() returns (s: CliTypes.CliSchema)
  {
    s := CliTypes.CliSchema(
      [
        CliTypes.OptionDecl("uniq.count", ['c'], ["count"], CliTypes.NoArg),
        CliTypes.OptionDecl("uniq.repeated", ['d'], ["repeated"], CliTypes.NoArg),
        CliTypes.UnsupportedOption(['D'], [], CliTypes.NoArg),
        CliTypes.UnsupportedOption([], ["all-repeated"], CliTypes.OptArg),
        CliTypes.UnsupportedOption([], ["group"], CliTypes.OptArg),
        CliTypes.OptionDecl("uniq.ignore_case", ['i'], ["ignore-case"], CliTypes.NoArg),
        CliTypes.OptionDecl("uniq.unique", ['u'], ["unique"], CliTypes.NoArg),
        CliTypes.UnsupportedOption(['f'], ["skip-fields"], CliTypes.ReqArg),
        CliTypes.UnsupportedOption(['s'], ["skip-chars"], CliTypes.ReqArg),
        CliTypes.UnsupportedOption(['w'], ["check-chars"], CliTypes.ReqArg),
        CliTypes.UnsupportedOption(['z'], ["zero-terminated"], CliTypes.NoArg),
        CliTypes.OptionDecl("uniq.legacy_skip_fields", "0123456789", [], CliTypes.NoArg),
        CliTypes.OptionDecl("uniq.help", [], ["help"], CliTypes.NoArg, CliTypes.Exits),
        CliTypes.OptionDecl("uniq.version", [], ["version"], CliTypes.NoArg, CliTypes.Exits)
      ]
    );
  }

  function AllDigits(text: string): bool
    decreases |text|
  {
    if |text| == 0 then
      true
    else
      '0' <= text[0] <= '9' && AllDigits(text[1..])
  }

  function IsTraditionalSkipCharsOperand(text: string): bool
  {
    |text| > 1 && text[0] == '+' && AllDigits(text[1..])
  }

  // GNU reads the operands in order while it still reads options: "+N" is not a file name there, and a
  // third file name ends the run. After "--", "+N" is a file name. A third file name wins over "+N",
  // which the benchmark only leaves out.
  function OperandMode(operands: seq<string>, amongOptions: nat, files: nat): UniqMode
    decreases |operands|
  {
    if operands == [] then ModeRun
    else if amongOptions > 0 && IsTraditionalSkipCharsOperand(operands[0]) then
      var later := OperandMode(operands[1..], amongOptions - 1, files);
      if later.ModeExtraOperand? then later else ModeUnsupportedSkipChars(operands[0])
    else if files == 2 then ModeExtraOperand(operands[0])
    else OperandMode(operands[1..], if amongOptions > 0 then amongOptions - 1 else 0, files + 1)
  }

  method Decode(p: CliTypes.ParsedArgs) returns (raw: UniqCmdRaw)
  {
    raw := UniqCmdRaw(false, false, false, false, 0, false, false, p.positionals, p.operandsAmongOptions);
    for i := 0 to |p.options| {
      match p.options[i].key {
        case "uniq.count" => raw := raw.(seenCount := true);
        case "uniq.repeated" => raw := raw.(seenRepeated := true);
        case "uniq.unique" => raw := raw.(seenUnique := true);
        case "uniq.ignore_case" => raw := raw.(seenIgnoreCase := true);
        case "uniq.legacy_skip_fields" =>
          match p.options[i].src {
            case Short(ch) =>
              if '0' <= ch <= '9' {
                raw := raw.(skipFields := raw.skipFields * 10 + (ch as int - '0' as int));
              }
            case Long(_) =>
          }
        case "uniq.help" => raw := raw.(seenHelp := true);
        case "uniq.version" => raw := raw.(seenVersion := true);
        case _ =>
      }
    }
  }
}
