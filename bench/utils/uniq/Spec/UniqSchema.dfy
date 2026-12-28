include "../../../core/CliTypes.dfy"

module UniqSchema {
  import opened CliTypes

  datatype UniqMode = ModeRun | ModeHelp | ModeVersion

  // The first `operandsAmongOptions` operands were met before the options ended, at "--" for example.
  datatype UniqCmdRaw = UniqCmdRaw(
    mode: UniqMode,
    seenCount: bool,
    seenRepeated: bool,
    seenUnique: bool,
    seenIgnoreCase: bool,
    skipFields: nat,
    operands: seq<string>,
    operandsAmongOptions: nat
  )

  method Schema() returns (s: CliSchema)
  {
    s := CliSchema(
      [
        OptionDecl("uniq.count", ['c'], ["count"], NoArg),
        OptionDecl("uniq.repeated", ['d'], ["repeated"], NoArg),
        UnsupportedOption(['D'], [], NoArg),
        UnsupportedOption([], ["all-repeated"], OptArg),
        UnsupportedOption([], ["group"], OptArg),
        OptionDecl("uniq.ignore_case", ['i'], ["ignore-case"], NoArg),
        OptionDecl("uniq.unique", ['u'], ["unique"], NoArg),
        UnsupportedOption(['f'], ["skip-fields"], ReqArg),
        UnsupportedOption(['s'], ["skip-chars"], ReqArg),
        UnsupportedOption(['w'], ["check-chars"], ReqArg),
        UnsupportedOption(['z'], ["zero-terminated"], NoArg),
        OptionDecl("uniq.legacy_skip_fields", "0123456789", [], NoArg),
        OptionDecl("uniq.help", [], ["help"], NoArg, Exits),
        OptionDecl("uniq.version", [], ["version"], NoArg, Exits)
      ]
    );
  }

  // While GNU still reads options, an operand "+N" is the old way to skip N characters, not a file name.
  predicate IsSkipCharsOperand(operand: string)
  {
    |operand| > 1 && operand[0] == '+' && forall ch <- operand[1..] :: '0' <= ch <= '9'
  }

  // The "+N" operands if `skips`, else the file operands, in command-line order.
  function Operands(operands: seq<string>, amongOptions: nat, skips: bool): seq<string>
  {
    if operands == [] then []
    else
      var rest := Operands(operands[1..], if amongOptions > 0 then amongOptions - 1 else 0, skips);
      if (amongOptions > 0 && IsSkipCharsOperand(operands[0])) == skips then [operands[0]] + rest else rest
  }

  method Decode(parsed: ParsedArgs) returns (raw: UniqCmdRaw)
  {
    raw := UniqCmdRaw(ModeRun, false, false, false, false, 0, parsed.positionals, parsed.operandsAmongOptions);
    for i := 0 to |parsed.options| {
      var option := parsed.options[i];
      match option.key {
        case "uniq.count" => raw := raw.(seenCount := true);
        case "uniq.repeated" => raw := raw.(seenRepeated := true);
        case "uniq.unique" => raw := raw.(seenUnique := true);
        case "uniq.ignore_case" => raw := raw.(seenIgnoreCase := true);
        case "uniq.legacy_skip_fields" =>
          // The digits of "-N" may be split over several arguments.
          if option.src.Short? && '0' <= option.src.ch <= '9' {
            raw := raw.(skipFields := raw.skipFields * 10 + (option.src.ch as int - '0' as int));
          }
        case "uniq.help" => raw := raw.(mode := ModeHelp);
        case "uniq.version" => raw := raw.(mode := ModeVersion);
        case _ =>
      }
    }
  }
}
