include "CliText.dfy"
include "CliTypes.dfy"
include "IO.dfy"
include "Utf8.dfy"
include "World.dfy"

// The command-line reader and the process entry shared by all tasks. The reader follows GNU getopt_long.
module CliModel {
  import BW = BenchWorld
  import opened CliTypes
  import Utf8 = Utf8Semantics

  datatype LongName = LongName(text: string, row: OptionDecl)
  datatype LongLookup = LongMissing | LongFound(match_: LongName) | LongAmbiguous(possibilities: seq<string>)

  // What has been read. `next` is the first unread argument and `ended` stops the reader.
  datatype State = State(
    next: nat,
    parsed: ParsedArgs,
    errors: seq<LocatedError>,
    unsupported: OptionalString,
    ended: bool
  )

  predicate HasPrefix(text: string, prefix: string)
  {
    |prefix| <= |text| && text[..|prefix|] == prefix
  }

  function FindCharFrom(text: string, target: char, i: nat): int
    requires i <= |text|
    ensures -1 <= FindCharFrom(text, target, i) < |text|
    decreases |text| - i
  {
    if i == |text| then -1
    else if text[i] == target then i
    else FindCharFrom(text, target, i + 1)
  }

  function FindChar(text: string, target: char): int
    ensures -1 <= FindChar(text, target) < |text|
  {
    FindCharFrom(text, target, 0)
  }

  function FindShort(rows: seq<OptionDecl>, ch: char): seq<OptionDecl>
    ensures |FindShort(rows, ch)| <= 1
  {
    if rows == [] then []
    else if ch in rows[0].shorts then [rows[0]]
    else FindShort(rows[1..], ch)
  }

  function RowNames(row: OptionDecl, names: seq<string>): seq<LongName>
    decreases |names|
  {
    if names == [] then [] else [LongName(names[0], row)] + RowNames(row, names[1..])
  }

  // All long names of the table in table order.
  function LongNames(rows: seq<OptionDecl>): seq<LongName>
  {
    if rows == [] then [] else RowNames(rows[0], rows[0].longs) + LongNames(rows[1..])
  }

  function ExactMatches(names: seq<LongName>, typed: string): seq<LongName>
  {
    if names == [] then []
    else (if names[0].text == typed then [names[0]] else []) + ExactMatches(names[1..], typed)
  }

  function PrefixMatches(names: seq<LongName>, typed: string): seq<LongName>
  {
    if names == [] then []
    else (if HasPrefix(names[0].text, typed) then [names[0]] else []) + PrefixMatches(names[1..], typed)
  }

  predicate SameOption(a: OptionDecl, b: OptionDecl)
  {
    a.key == b.key && a.arity == b.arity
  }

  // The names in `names` that stand for another option than `first`.
  function OtherOptions(first: OptionDecl, names: seq<LongName>): seq<string>
  {
    if names == [] then []
    else (if SameOption(first, names[0].row) then [] else [names[0].text]) + OtherOptions(first, names[1..])
  }

  // An exact name wins. An abbreviation is accepted if all names that it matches are one option.
  function FindLong(rows: seq<OptionDecl>, typed: string): LongLookup
  {
    var names := LongNames(rows);
    var exact := ExactMatches(names, typed);
    var matches := PrefixMatches(names, typed);
    if exact != [] then LongFound(exact[0])
    else if matches == [] then LongMissing
    else
      var others := OtherOptions(matches[0].row, matches[1..]);
      if others == [] then LongFound(matches[0]) else LongAmbiguous([matches[0].text] + others)
  }

  // An argument that is read as options: "-" alone is an operand.
  predicate LooksLikeOption(argument: string, cfg: ParseConfig)
  {
    |argument| > 1 && argument[0] == '-' && !(cfg.numbersEndOptions && (argument[1] == '.' || '0' <= argument[1] <= '9'))
  }

  function AddError(state: State, cfg: ParseConfig, error: ParseError): State
    ensures AddError(state, cfg, error).next == state.next
  {
    state.(errors := state.errors + [LocatedError(|state.parsed.options|, error)],
    ended := !cfg.continuesAfterError)
  }

  // An unknown character is reported by its first byte, or byte by byte if the reader goes on.
  function AddUnknownShort(state: State, cfg: ParseConfig, bytes: BW.Bytes): State
    ensures AddUnknownShort(state, cfg, bytes).next == state.next
    decreases |bytes|
  {
    if bytes == [] || state.ended then state
    else AddUnknownShort(AddError(state, cfg, UnknownShort(bytes[0])), cfg, bytes[1..])
  }

  // Records the option, or only its name if the benchmark leaves it out.
  function AddOption(
    state: State, row: OptionDecl, src: OptionSource, value: OptionalString, index: nat, argument: string
  ): State
    ensures AddOption(state, row, src, value, index, argument).next == state.next
  {
    var used := match src case Short(ch) => ['-', ch] case Long(name) => "--" + name;
    var occurrence := OptOccurrence(row.key, src, value, index, argument, |state.parsed.positionals|);
    var recorded := state.parsed.(options := state.parsed.options + [occurrence]);
    match row.effect
    case Unsupported => if state.unsupported.Some? then state else state.(unsupported := Some(used))
    case Continues => state.(parsed := recorded)
    case Exits => state.(parsed := recorded, unsupported := None, ended := true)
  }

  // Reads argv[index] == "--name" or "--name=value".
  function ReadLong(argv: seq<string>, schema: CliSchema, cfg: ParseConfig, index: nat, state: State): State
    requires index < |argv| && |argv[index]| > 2
    requires state.next == index + 1
    ensures index < ReadLong(argv, schema, cfg, index, state).next <= |argv|
  {
    var argument := argv[index];
    var body := argument[2..];
    var equals := FindChar(body, '=');
    var typed := if equals < 0 then body else body[..equals];
    var value := if equals < 0 then None else Some(body[equals + 1..]);
    match FindLong(schema.options, typed)
    case LongMissing => AddError(state, cfg, UnknownLong(argument))
    case LongAmbiguous(possibilities) => AddError(state, cfg, AmbiguousLong(argument, possibilities))
    case LongFound(LongName(name, row)) =>
      if value.Some? && row.arity == NoArg then AddError(state, cfg, UnexpectedValue(name))
      else if value.None? && row.arity == ReqArg then
        if index + 1 == |argv| then AddError(state, cfg, MissingLongValue(name))
        else AddOption(state.(next := index + 2), row, Long(name), Some(argv[index + 1]), index, argument)
      else AddOption(state, row, Long(name), value, index, argument)
  }

  // Reads the short options in argv[index][at..].
  function ReadShorts(
    argv: seq<string>, schema: CliSchema, cfg: ParseConfig, index: nat, at: nat, state: State
  ): State
    requires index < |argv| && at <= |argv[index]|
    requires state.next == index + 1
    ensures index < ReadShorts(argv, schema, cfg, index, at, state).next <= |argv|
    decreases |argv[index]| - at
  {
    var argument := argv[index];
    if at == |argument| || state.ended then state
    else
      var ch := argument[at];
      var found := FindShort(schema.options, ch);
      if found == [] then
        ReadShorts(argv, schema, cfg, index, at + 1, AddUnknownShort(state, cfg, Utf8.EncodeChar(ch)))
      else if found[0].arity == NoArg then
        ReadShorts(argv, schema, cfg, index, at + 1,
                   AddOption(state, found[0], Short(ch), None, index, argument))
      else if at + 1 < |argument| then
        AddOption(state, found[0], Short(ch), Some(argument[at + 1..]), index, argument)
      else if found[0].arity == OptArg then
        AddOption(state, found[0], Short(ch), None, index, argument)
      else if index + 1 == |argv| then
        AddError(state, cfg, MissingShortValue(ch))
      else
        AddOption(state.(next := index + 2), found[0], Short(ch), Some(argv[index + 1]), index, argument)
  }

  function EndOptions(state: State, rest: seq<string>): State
  {
    state.(parsed := state.parsed.(positionals := state.parsed.positionals + rest), ended := true)
  }

  function AddOperand(state: State, argument: string): State
  {
    var operands := state.parsed.positionals + [argument];
    state.(next := state.next + 1,
    parsed := state.parsed.(positionals := operands, operandsAmongOptions := |operands|))
  }

  function ReadFrom(argv: seq<string>, schema: CliSchema, cfg: ParseConfig, state: State): State
    requires state.next <= |argv|
    decreases |argv| - state.next
  {
    var index := state.next;
    if state.ended || index == |argv| then state
    else if argv[index] == "--" then EndOptions(state, argv[index + 1..])
    else if LooksLikeOption(argv[index], cfg) then
      var after := state.(next := index + 1);
      ReadFrom(argv, schema, cfg,
               if argv[index][1] == '-' then ReadLong(argv, schema, cfg, index, after)
               else ReadShorts(argv, schema, cfg, index, 1, after))
    else if cfg.order == POSIX_StopAtFirst then EndOptions(AddOperand(state, argv[index]), argv[index + 1..])
    else ReadFrom(argv, schema, cfg, AddOperand(state, argv[index]))
  }

  // argv[0] is the program name.
  function ParseValue(argv: seq<string>, schema: CliSchema, cfg: ParseConfig): ParseResult
  {
    var start := State(if argv == [] then 0 else 1, ParsedArgs([], [], 0), [], None, false);
    var end := ReadFrom(argv, schema, cfg, start);
    ParseResult(end.parsed, end.errors, end.unsupported)
  }
}

module BenchItem {
  import BenchIO
  import opened CliTypes
  import CliModel
  import CliText
  import C = IOContract
  import Utf8 = Utf8Semantics

  // CLI protocol code is fixed scaffolding. Its codec is not a public helper.
  export
    provides BenchIO, CliTypes
    reveals BenchmarkItemTwostate
    provides BenchmarkItemTwostate.Name, BenchmarkItemTwostate.Schema
    provides BenchmarkItemTwostate.ParseConfig, BenchmarkItemTwostate.Decode
    provides BenchmarkItemTwostate.FailureExit, BenchmarkItemTwostate.EndsEarly
    provides BenchmarkItemTwostate.UsesArgumentText, BenchmarkItemTwostate.VariablesReadLate
    provides BenchmarkItemTwostate.PlanParseFailure, BenchmarkItemTwostate.PlanOptions
    provides BenchmarkItemTwostate.PlanArgv, BenchmarkItemTwostate.RunCore, RunMain

  // The start of a run. The result is false if an argument is not valid UTF-8: the .NET runtime has replaced those
  // bytes, so the argument would name another file. The adapter keeps `name` and `failureExit` for later refusals.
  method {:extern "IOExtern", "StartProgram"} StartProgram(name: string, failureExit: int)
    returns (textArguments: bool)

  // A utility defines Name, Schema, Decode and RunCore. The other methods have the usual GNU behavior.
  trait {:termination false} BenchmarkItemTwostate<CmdRaw> {
    method Name() returns (name: string)

    method Schema() returns (schema: CliSchema)

    method ParseConfig() returns (cfg: ParseConfig)
    {
      cfg := CliTypes.ParseConfig();
    }

    // Reads the options in order and ends at the first one that ends the run, such as an invalid value.
    method Decode(parsed: ParsedArgs) returns (raw: CmdRaw)

    // The exit status of usage errors and of failed output.
    method FailureExit() returns (exit: int)
    {
      exit := 1;
    }

    // Whether what the program does can depend on the text of an argument, as it does except for true and false.
    method UsesArgumentText() returns (uses: bool)
    {
      uses := true;
    }

    // The variables that the program reads only after it may have changed a file. RunMain reads them at its start, so
    // that the adapter refuses a value that is not UTF-8 before there is any effect.
    method VariablesReadLate() returns (names: seq<string>)
    {
      names := [];
    }

    // Whether `raw` already ends the run at an option or operand that GNU checks while it reads options.
    // Then a later command-line error is never reached, and a left-out option does not matter.
    method EndsEarly(raw: CmdRaw) returns (ends: bool)
    {
      ends := false;
    }

    // `result.errors` is not empty and `result.parsed` holds what was read before the first error.
    method PlanParseFailure(result: ParseResult) returns (plan: CliPlan<CmdRaw>)
      requires result.errors != []
      decreases *
    {
      var raw := Decode(result.parsed);
      var ends := EndsEarly(raw);
      if ends {
        plan := CliRun(raw);
      } else {
        var name := Name();
        var exit := FailureExit();
        plan := CliEarlyExit(exit, [], CliText.ParseErrorText(name, result.errors[0].error));
      }
    }

    // The plan for the command line that getopt_long sees. Do not override it.
    method PlanOptions(argv: seq<string>, posixlyCorrect: bool) returns (plan: CliPlan<CmdRaw>)
      decreases *
    {
      var schema := Schema();
      var cfg := ParseConfig();
      if posixlyCorrect && cfg.order == GNU_Permute {
        cfg := cfg.(order := POSIX_StopAtFirst);
      }
      var result := CliModel.ParseValue(argv, schema, cfg);
      if result.errors != [] {
        plan := PlanParseFailure(result);
        return;
      }
      var raw := Decode(result.parsed);
      plan := CliRun(raw);
      // A left-out option is reported only when the options end without an error that GNU would report.
      if result.unsupported.Some? {
        var ends := EndsEarly(raw);
        if !ends {
          var name := Name();
          var exit := FailureExit();
          plan := CliEarlyExit(exit, [], CliText.UnsupportedOptionText(name, result.unsupported.value));
        }
      }
    }

    // Override it only if the utility looks at the arguments before getopt_long, such as `head -5`,
    // or does not use getopt_long, such as `echo`.
    method PlanArgv(argv: seq<string>, posixlyCorrect: bool) returns (plan: CliPlan<CmdRaw>)
      decreases *
    {
      plan := PlanOptions(argv, posixlyCorrect);
    }

    method RunCore(raw: CmdRaw, io: BenchIO.IO) returns (exit: int)
      modifies io.Footprint()
      decreases *
  }

  method RunMain<CmdRaw>(item: BenchmarkItemTwostate<CmdRaw>, argv: seq<string>, io: BenchIO.IO) returns (exit: int)
    modifies io.Footprint()
    decreases *
  {
    var name := item.Name();
    var failureExit := item.FailureExit();
    var textArguments := StartProgram(name, failureExit);
    var usesText := item.UsesArgumentText();
    if !textArguments && usesText {
      var _ := io.WriteStderr(CliText.NotSupportedText(name, "an argument that is not valid UTF-8"));
      return failureExit;
    }
    var late := item.VariablesReadLate();
    for i := 0 to |late| {
      var _ := io.GetEnv(late[i]);
    }
    var posixlyCorrect := io.GetEnv("POSIXLY_CORRECT");
    var plan := item.PlanArgv(argv, posixlyCorrect.Ok?);

    match plan {
      case CliRun(raw) =>
        exit := item.RunCore(raw, io);
      case CliEarlyExit(code, stdout, stderr) =>
        var stdoutResult := io.WriteStdout(stdout);
        var diagnostic := stderr;
        if stdoutResult.Err? {
          var reason := io.GetCLocaleErrnoText(C.ResultErrno(stdoutResult));
          diagnostic := diagnostic + Utf8.Encode(name + ": write error: " + reason + "\n");
        }
        var stderrResult := io.WriteStderr(diagnostic);
        exit := code;
        if stdoutResult.Err? || stderrResult.Err? {
          exit := failureExit;
        }
    }
  }
}
