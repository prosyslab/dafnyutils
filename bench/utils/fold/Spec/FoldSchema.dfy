include "../../../core/CliTypes.dfy"

module FoldSchema {
  import opened CliTypes

  datatype FoldMode = ModeRun | ModeHelp | ModeVersion | ModeBadWidth(text: string)

  datatype FoldCmdRaw = FoldCmdRaw(mode: FoldMode, bytes: bool, spaces: bool, width: nat, operands: seq<string>)

  // The value of a width argument.
  datatype Width = Columns(count: nat) | OutOfRange | NotANumber

  // GNU takes white space and then a "+" before the digits.
  function SkipSpace(text: string): string
  {
    if text != "" && (text[0] == ' ' || '\t' <= text[0] <= '\r') then SkipSpace(text[1..]) else text
  }

  function Digits(text: string): string
  {
    var rest := SkipSpace(text);
    if rest != "" && rest[0] == '+' then rest[1..] else rest
  }

  predicate AllDigits(text: string)
  {
    forall i | 0 <= i < |text| :: '0' <= text[i] <= '9'
  }

  function DigitsValue(digits: string): nat
    requires AllDigits(digits)
  {
    if digits == "" then 0
    else DigitsValue(digits[..|digits| - 1]) * 10 + (digits[|digits| - 1] as int - '0' as int)
  }

  // 18446744073709551606 is SIZE_MAX less the tab width and one.
  function WidthValue(text: string): Width
  {
    var digits := Digits(text);
    if digits == "" || !AllDigits(digits) then NotANumber
    else if 1 <= DigitsValue(digits) <= 18446744073709551606 then Columns(DigitsValue(digits))
    else OutOfRange
  }

  // The long options in the order of GNU's `longopts`, then the historical form such as -72.
  method Schema() returns (schema: CliSchema)
  {
    schema := CliSchema([
                          OptionDecl("fold.bytes", ['b'], ["bytes"], NoArg),
                          UnsupportedOption(['c'], ["characters"], NoArg),
                          OptionDecl("fold.spaces", ['s'], ["spaces"], NoArg),
                          OptionDecl("fold.width", ['w'], ["width"], ReqArg),
                          OptionDecl("fold.help", [], ["help"], NoArg, Exits),
                          OptionDecl("fold.version", [], ["version"], NoArg, Exits),
                          OptionDecl("fold.digits", "0123456789", [], OptArg)
                        ]);
  }

  // The text that names the width: the value of -w, or the digit of the historical form with what follows it.
  function WidthText(option: OptOccurrence): string
  {
    var value := if option.value.Some? then option.value.value else "";
    if option.key == "fold.digits" && option.src.Short? then [option.src.ch] + value else value
  }

  // The reader stops at the first width that GNU refuses and at the first --help or --version.
  method Decode(parsed: ParsedArgs) returns (raw: FoldCmdRaw)
  {
    raw := FoldCmdRaw(ModeRun, false, false, 80, parsed.positionals);
    for i := 0 to |parsed.options|
    {
      var option := parsed.options[i];
      match option.key
      case "fold.help" => return raw.(mode := ModeHelp);
      case "fold.version" => return raw.(mode := ModeVersion);
      case "fold.bytes" => raw := raw.(bytes := true);
      case "fold.spaces" => raw := raw.(spaces := true);
      case _ =>
        var text := WidthText(option);
        match WidthValue(text)
        case Columns(count) => raw := raw.(width := count);
        case _ => return raw.(mode := ModeBadWidth(text));
    }
  }
}
