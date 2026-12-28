include "../Spec/UniqSpec.dfy"
include "../../../core/World.dfy"
include "../../../core/IO.dfy"
include "../../../core/IOContract.dfy"
include "../Spec/UniqSchema.dfy"

module UniqCore {
  import StreamContract = IOContract

  import Result = Results
  import BenchIO
  import BenchWorld
  import IOContract
  import Spec = UniqSpec
  import UniqSchema

  // Deferred GNU behavior: non-"-" OUTPUT operands require file-content
  // write/truncate effects that are not currently exposed by BenchIO.IO.
  function SkipBlanks(line: BenchWorld.Bytes, i: nat): nat
    requires i <= |line|
    ensures i <= SkipBlanks(line, i) <= |line|
    ensures i < |line| && Spec.IsFieldBlank(line[i]) ==> i < SkipBlanks(line, i)
    ensures forall j: nat :: i <= j < SkipBlanks(line, i) ==> Spec.IsFieldBlank(line[j])
    ensures SkipBlanks(line, i) < |line| ==> !Spec.IsFieldBlank(line[SkipBlanks(line, i)])
    decreases |line| - i
  {
    if i < |line| && Spec.IsFieldBlank(line[i]) then SkipBlanks(line, i + 1) else i
  } by method {
    var j := i;
    while j < |line| && Spec.IsFieldBlank(line[j])
      invariant i <= j <= |line|
      invariant SkipBlanks(line, j) == SkipBlanks(line, i)
    {
      j := j + 1;
    }
    return j;
  }

  function SkipNonBlanks(line: BenchWorld.Bytes, i: nat): nat
    requires i <= |line|
    ensures i <= SkipNonBlanks(line, i) <= |line|
    ensures i < |line| && !Spec.IsFieldBlank(line[i]) ==> i < SkipNonBlanks(line, i)
    ensures forall j: nat :: i <= j < SkipNonBlanks(line, i) ==> !Spec.IsFieldBlank(line[j])
    ensures SkipNonBlanks(line, i) < |line| ==> Spec.IsFieldBlank(line[SkipNonBlanks(line, i)])
    decreases |line| - i
  {
    if i < |line| && !Spec.IsFieldBlank(line[i]) then SkipNonBlanks(line, i + 1) else i
  } by method {
    var j := i;
    while j < |line| && !Spec.IsFieldBlank(line[j])
      invariant i <= j <= |line|
      invariant SkipNonBlanks(line, j) == SkipNonBlanks(line, i)
    {
      j := j + 1;
    }
    return j;
  }

  function SkipFieldsIndex(line: BenchWorld.Bytes, start: nat, count: nat): nat
    requires start <= |line|
    ensures start <= SkipFieldsIndex(line, start, count) <= |line|
    decreases count
  {
    if count == 0 || start == |line| then start
    else
      var afterBlanks := SkipBlanks(line, start);
      var afterField := SkipNonBlanks(line, afterBlanks);
      SkipFieldsIndex(line, afterField, count - 1)
  } by method {
    var at, left: nat := start, count;
    while left != 0 && at != |line|
      invariant start <= at <= |line|
      invariant SkipFieldsIndex(line, at, left) == SkipFieldsIndex(line, start, count)
      decreases left
    {
      var afterBlanks := SkipBlanks(line, at);
      at, left := SkipNonBlanks(line, afterBlanks), left - 1;
    }
    return at;
  }

  function EqualFold(a: BenchWorld.Bytes, b: BenchWorld.Bytes): bool
  {
    Spec.EqualFoldAscii(a, b)
  } by method {
    if |a| != |b| {
      return false;
    }
    for i := 0 to |a|
      invariant Spec.EqualFoldAscii(a[i..], b[i..]) == Spec.EqualFoldAscii(a, b)
    {
      assert a[i..][1..] == a[i + 1..] && b[i..][1..] == b[i + 1..];
      if Spec.LowerAscii(a[i]) != Spec.LowerAscii(b[i]) {
        return false;
      }
    }
    return true;
  }

  function LinesEqual(
    cmd: UniqSchema.UniqCmd,
    a: BenchWorld.Bytes,
    b: BenchWorld.Bytes
  ): bool
  {
    var left := a[SkipFieldsIndex(a, 0, cmd.skipFields)..];
    var right := b[SkipFieldsIndex(b, 0, cmd.skipFields)..];
    if cmd.ignoreCase then Spec.EqualFoldAscii(left, right) else left == right
  } by method {
    var left := a[SkipFieldsIndex(a, 0, cmd.skipFields)..];
    var right := b[SkipFieldsIndex(b, 0, cmd.skipFields)..];
    if cmd.ignoreCase {
      return EqualFold(left, right);
    } else {
      return left == right;
    }
  }

  function LinesFrom(
    data: BenchWorld.Bytes,
    current: BenchWorld.Bytes
  ): seq<BenchWorld.Bytes>
    decreases |data|
  {
    if |data| == 0 then
      if |current| == 0 then [] else [current]
    else if data[0] == '\n' then
      [current] + LinesFrom(data[1..], [])
    else
      LinesFrom(data[1..], current + [data[0]])
  } by method {
    var lines: seq<BenchWorld.Bytes> := [];
    var line := current;
    for i := 0 to |data|
      invariant lines + LinesFrom(data[i..], line) == LinesFrom(data, current)
    {
      assert data[i..][1..] == data[i + 1..];
      if data[i] == '\n' {
        lines := lines + [line];
        line := [];
      } else {
        line := line + [data[i]];
      }
    }
    assert data[|data|..] == [];
    return if |line| == 0 then lines else lines + [line];
  }

  function Lines(data: BenchWorld.Bytes): seq<BenchWorld.Bytes>
  {
    LinesFrom(data, [])
  } by method {
    return LinesFrom(data, []);
  }

  function GroupsFrom(
    cmd: UniqSchema.UniqCmd,
    rest: seq<BenchWorld.Bytes>,
    current: BenchWorld.Bytes,
    count: nat
  ): seq<Spec.Group>
    requires 1 <= count
    decreases |rest|
  {
    if |rest| == 0 then
      [Spec.Group(current, count)]
    else if LinesEqual(cmd, current, rest[0]) then
      GroupsFrom(cmd, rest[1..], current, count + 1)
    else
      [Spec.Group(current, count)] +
      GroupsFrom(cmd, rest[1..], rest[0], 1)
  } by method {
    var groups: seq<Spec.Group> := [];
    var line, n: nat := current, count;
    for i := 0 to |rest|
      invariant 1 <= n
      invariant groups + GroupsFrom(cmd, rest[i..], line, n) == GroupsFrom(cmd, rest, current, count)
    {
      assert rest[i..][1..] == rest[i + 1..];
      if LinesEqual(cmd, line, rest[i]) {
        n := n + 1;
      } else {
        groups := groups + [Spec.Group(line, n)];
        line, n := rest[i], 1;
      }
    }
    assert rest[|rest|..] == [];
    return groups + [Spec.Group(line, n)];
  }

  function Groups(
    cmd: UniqSchema.UniqCmd,
    lines: seq<BenchWorld.Bytes>
  ): seq<Spec.Group>
  {
    if |lines| == 0 then
      []
    else
      GroupsFrom(cmd, lines[1..], lines[0], 1)
  } by method {
    if |lines| == 0 {
      return [];
    } else {
      return GroupsFrom(cmd, lines[1..], lines[0], 1);
    }
  }

  function RenderGroup(
    cmd: UniqSchema.UniqCmd,
    group: Spec.Group
  ): BenchWorld.Bytes
  {
    if Spec.ShouldOutputGroup(cmd, group) then
      (if cmd.countOccurrences then Spec.CountPrefix(group.count) else []) +
      group.line + ['\n']
    else
      []
  } by method {
    if Spec.ShouldOutputGroup(cmd, group) {
      var prefix :=
        if cmd.countOccurrences then Spec.CountPrefix(group.count) else [];
      return prefix + group.line + ['\n'];
    } else {
      return [];
    }
  }

  function RenderGroups(
    cmd: UniqSchema.UniqCmd,
    groups: seq<Spec.Group>
  ): BenchWorld.Bytes
    decreases |groups|
  {
    if |groups| == 0 then
      []
    else
      RenderGroup(cmd, groups[0]) +
      RenderGroups(cmd, groups[1..])
  } by method {
    var output: BenchWorld.Bytes := [];
    for i := 0 to |groups|
      invariant output + RenderGroups(cmd, groups[i..]) == RenderGroups(cmd, groups)
    {
      assert groups[i..][1..] == groups[i + 1..];
      var rendered := RenderGroup(cmd, groups[i]);
      assert output + (rendered + RenderGroups(cmd, groups[i + 1..])) ==
             (output + rendered) + RenderGroups(cmd, groups[i + 1..]);
      output := output + rendered;
    }
    assert groups[|groups|..] == [];
    return output;
  }

  function RenderData(
    cmd: UniqSchema.UniqCmd,
    data: BenchWorld.Bytes
  ): BenchWorld.Bytes
  {
    RenderGroups(cmd, Groups(cmd, Lines(data)))
  } by method {
    return RenderGroups(cmd, Groups(cmd, Lines(data)));
  }

  function OutputForRead(
    cmd: UniqSchema.UniqCmd,
    result: BenchWorld.IOResult<BenchWorld.Bytes>
  ): BenchWorld.Bytes
  {
    match result
    case Ok(data) => RenderData(cmd, data)
    case Err(error) => if error.StreamFailure? then RenderData(cmd, error.partial) else []
  } by method {
    match result
    case Ok(data) => return RenderData(cmd, data);
    case Err(error) => return if error.StreamFailure? then RenderData(cmd, error.partial) else [];
  }

  function ErrorForRead(
    input: UniqSchema.Input,
    result: BenchWorld.IOResult<BenchWorld.Bytes>
  ): BenchWorld.Bytes
  {
    match input
    case Stdin => if result.Err? then Spec.StdinReadErrorMessage(result.e) else []
    case File(path) =>
      match result
      case Ok(_) => []
      case Err(err) => Spec.ReadErrorMessageSpec(path, err)
  } by method {
    match input
    case Stdin => return if result.Err? then Spec.StdinReadErrorMessage(result.e) else [];
    case File(path) =>
      match result
      case Ok(_) => return [];
      case Err(err) => return Spec.ReadErrorMessageSpec(path, err);
  }

  function HadInputError(
    input: UniqSchema.Input,
    result: BenchWorld.IOResult<BenchWorld.Bytes>
  ): bool
  {
    match input
    case Stdin => result.Err?
    case File(_) => result.Err?
  } by method {
    match input
    case Stdin => return result.Err?;
    case File(_) => return result.Err?;
  }

  ghost predicate OutputRelation(
    cmd: UniqSchema.UniqCmd,
    data: BenchWorld.Bytes,
    output: BenchWorld.Bytes
  )
  {
    output == RenderData(cmd, data)
  }

  ghost predicate InputTraceRelation(
    cmd: UniqSchema.UniqCmd,
    preFs: BenchWorld.FileSystem,
    preStdin: BenchWorld.InputState,
    preStreams: (BenchWorld.TrustedStreamRequest) -> BenchWorld.TrustedStreamResult,
    readResults: seq<BenchWorld.IOResult<BenchWorld.Bytes>>,
    stdoutPart: BenchWorld.Bytes,
    stderrPart: BenchWorld.Bytes,
    hadError: bool
  )
  {
    |readResults| == 1 &&
    match cmd.input
    case Stdin =>
      readResults[0] == IOContract.ObservedReadStdinResultFields(preStdin, preStreams) &&
      OutputRelation(cmd, IOContract.ReadResultData(readResults[0]), stdoutPart) &&
      stderrPart == (if readResults[0].Err? then Spec.StdinReadErrorMessage(readResults[0].e) else []) &&
      hadError == readResults[0].Err?
    case File(path) =>
      readResults[0] == IOContract.ObservedReadFileResultFields(
        preFs, preStdin, preStreams, path
      ) &&
      match readResults[0]
      case Ok(data) =>
        OutputRelation(cmd, data, stdoutPart) &&
        stderrPart == [] &&
        !hadError
      case Err(err) =>
        stdoutPart == [] &&
        stderrPart == Spec.ReadErrorMessageSpec(path, err) &&
        hadError
  }

  // The output, diagnostic and status computed from one read satisfy the trace relation.
  lemma RunTrace(
    cmd: UniqSchema.UniqCmd,
    preFs: BenchWorld.FileSystem,
    preStdin: BenchWorld.InputState,
    preStreams: (BenchWorld.TrustedStreamRequest) -> BenchWorld.TrustedStreamResult,
    result: BenchWorld.IOResult<BenchWorld.Bytes>
  )
    requires result == match cmd.input
                       case Stdin => IOContract.ObservedReadStdinResultFields(preStdin, preStreams)
                       case File(path) => IOContract.ObservedReadFileResultFields(preFs, preStdin, preStreams, path)
    ensures InputTraceRelation(cmd, preFs, preStdin, preStreams, [result], OutputForRead(cmd, result),
                               ErrorForRead(cmd.input, result), HadInputError(cmd.input, result))
  {
    // A read that fails without data renders nothing.
    assert RenderData(cmd, []) == [];
  }

  twostate predicate PreparedSummary(
    raw: UniqSchema.UniqCmdRaw,
    io: BenchIO.IO,
    exit: int,
    new readResults: seq<BenchWorld.IOResult<BenchWorld.Bytes>>,
    new stdoutPart: BenchWorld.Bytes,
    new stderrPart: BenchWorld.Bytes,
    hadError: bool
  , plannedStdout: BenchWorld.Bytes, plannedStderr: BenchWorld.Bytes)
    reads io.stdinRegion
  {
    var cmd := Spec.Command(raw);
    match cmd.mode
    case ModeHelp =>
      io.stdin() == old(io.stdin()) &&
      plannedStdout == Spec.HelpTextSpec() &&
      plannedStderr == [] &&
      exit == 0
    case ModeVersion =>
      io.stdin() == old(io.stdin()) &&
      plannedStdout == Spec.VersionTextSpec() &&
      plannedStderr == [] &&
      exit == 0
    case ModeUnsupportedOutput(path) =>
      io.stdin() == old(io.stdin()) &&
      plannedStdout == [] &&
      plannedStderr ==
      Spec.UnsupportedOutputMessageSpec(path) &&
      exit == 1
    case ModeUnsupportedSkipChars(operand) =>
      io.stdin() == old(io.stdin()) &&
      plannedStdout == [] &&
      plannedStderr ==
      Spec.UnsupportedSkipCharsMessageSpec(operand) &&
      exit == 1
    case ModeExtraOperand(operand) =>
      io.stdin() == old(io.stdin()) &&
      plannedStdout == [] &&
      plannedStderr ==
      Spec.ExtraOperandMessageSpec(operand) &&
      exit == 1
    case ModeRun =>
      InputTraceRelation(
        cmd,
        old(io.fs()),
        old(io.stdin()),
        old(io.trustedStreams()),
        readResults,
        stdoutPart,
        stderrPart,
        hadError
      ) &&
      io.stdin() ==
      (match cmd.input
       case Stdin => IOContract.ObservedReadStdinRemainingFields(old(io.stdin()), old(io.trustedStreams()))
       case File(_) => IOContract.InputAfterFileRead(old(io.stdin()))) &&
      plannedStdout == stdoutPart &&
      plannedStderr == stderrPart &&
      exit == (if hadError then 1 else 0)
  }

  method GetHelpText() returns (out: BenchWorld.Bytes)
    ensures out == Spec.HelpTextSpec()
  {
    out := Spec.HelpTextSpec();
  }

  method GetVersionText() returns (out: BenchWorld.Bytes)
    ensures out == Spec.VersionTextSpec()
  {
    out := Spec.VersionTextSpec();
  }

  method UnsupportedOutputMessage(
    path: BenchWorld.Path
  ) returns (msg: BenchWorld.Bytes)
    ensures msg == Spec.UnsupportedOutputMessageSpec(path)
  {
    msg := Spec.UnsupportedOutputMessageSpec(path);
  }

  method UnsupportedSkipCharsMessage(
    operand: string
  ) returns (msg: BenchWorld.Bytes)
    ensures msg == Spec.UnsupportedSkipCharsMessageSpec(operand)
  {
    msg := Spec.UnsupportedSkipCharsMessageSpec(operand);
  }

  method ExtraOperandMessage(
    operand: string
  ) returns (msg: BenchWorld.Bytes)
    ensures msg == Spec.ExtraOperandMessageSpec(operand)
  {
    msg := Spec.ExtraOperandMessageSpec(operand);
  }

  method {:isolate_assertions} Prepare(
    raw: UniqSchema.UniqCmdRaw,
    io: BenchIO.IO
  ) returns (
      exit: int,
      ghost witnessResult: BenchWorld.IOResult<BenchWorld.Bytes>,
                                               ghost stdoutPart: BenchWorld.Bytes,
                                               ghost stderrPart: BenchWorld.Bytes,
                                               ghost hadError: bool
                                              , plannedOut: BenchWorld.Bytes, plannedErr: BenchWorld.Bytes)
    modifies io.stdinRegion
    ensures PreparedSummary(
              raw, io, exit, [witnessResult], stdoutPart, stderrPart, hadError
            , plannedOut, plannedErr)
  {
    hide *;
    reveal PreparedSummary();
    plannedOut := [];
    plannedErr := [];

    ghost var preStdin := io.stdin();
    witnessResult := Result.Ok([]);
    stdoutPart := [];
    stderrPart := [];
    hadError := false;
    var cmd := Spec.Command(raw);

    match cmd.mode {
      case ModeHelp =>
        var help := GetHelpText();
        plannedOut := plannedOut + help;
        exit := 0;
        assert io.stdin() == preStdin;
        assert plannedErr == [];
        assert plannedOut == Spec.HelpTextSpec();
        return;

      case ModeVersion =>
        var version := GetVersionText();
        plannedOut := plannedOut + version;
        exit := 0;
        assert io.stdin() == preStdin;
        assert plannedErr == [];
        assert plannedOut == Spec.VersionTextSpec();
        return;

      case ModeUnsupportedOutput(path) =>
        var msg := UnsupportedOutputMessage(path);
        plannedErr := plannedErr + msg;
        exit := 1;
        assert io.stdin() == preStdin;
        assert plannedOut == [];
        assert plannedErr ==
               Spec.UnsupportedOutputMessageSpec(path);
        return;

      case ModeUnsupportedSkipChars(operand) =>
        var msg := UnsupportedSkipCharsMessage(operand);
        plannedErr := plannedErr + msg;
        exit := 1;
        assert io.stdin() == preStdin;
        assert plannedOut == [];
        assert plannedErr ==
               Spec.UnsupportedSkipCharsMessageSpec(operand);
        return;

      case ModeExtraOperand(operand) =>
        var msg := ExtraOperandMessage(operand);
        plannedErr := plannedErr + msg;
        exit := 1;
        assert io.stdin() == preStdin;
        assert plannedOut == [];
        assert plannedErr ==
               Spec.ExtraOperandMessageSpec(operand);
        return;

      case ModeRun =>
        var result: BenchWorld.IOResult<BenchWorld.Bytes>;
        match cmd.input {
          case Stdin =>
            result := io.ReadStdin();
          case File(path) =>
            result := io.ReadFile(path);
        }

        var out := OutputForRead(cmd, result);
        var err := ErrorForRead(cmd.input, result);
        var inputHadError := HadInputError(cmd.input, result);
        witnessResult := result;
        stdoutPart := out;
        stderrPart := err;
        hadError := inputHadError;
        plannedOut := out;
        plannedErr := err;
        exit := if inputHadError then 1 else 0;
        RunTrace(cmd, old(io.fs()), old(io.stdin()), old(io.trustedStreams()), result);
        return;
    }
  }

  twostate predicate CoreSummary(
    raw: UniqSchema.UniqCmdRaw,
    io: BenchIO.IO,
    exit: int,
    new readResults: seq<BenchWorld.IOResult<BenchWorld.Bytes>>,
    new stdoutPart: BenchWorld.Bytes,
    new stderrPart: BenchWorld.Bytes,
    hadError: bool
  )
    reads io.stdinRegion, io.stdoutRegion, io.stderrRegion
  {
    exists out: BenchWorld.Bytes, diagnostics: BenchWorld.Bytes, normalExit: int ::
      PreparedSummary(raw, io, normalExit, readResults, stdoutPart, stderrPart, hadError,
                      out, diagnostics) &&
      Spec.Emission(raw, io, out, diagnostics, normalExit, exit)
  }

  method Flush(io: BenchIO.IO, out: BenchWorld.Bytes,
               diagnostics: BenchWorld.Bytes, normalExit: int) returns (exit: int)
    modifies io.stdoutRegion, io.stderrRegion
    ensures Spec.EmitFields(old(io.trustedStreams()), old(io.stdout()), old(io.stderr()),
                            io.stdout(), io.stderr(), out, diagnostics, normalExit, exit)
  {
    var outErr := 0;
    if out != [] {
      var written := io.WriteStdout(out);
      outErr := StreamContract.ResultErrno(written);
    }
    var errors := diagnostics;
    if outErr != 0 {
      var message := io.GetCLocaleErrnoText(outErr);
      errors := errors + Spec.StreamWriteErrorMessage(message);
    }
    assert errors == diagnostics + (if outErr == 0 then [] else
                                    Spec.StreamWriteErrorMessage(StreamContract.CLocaleErrnoTextResult(outErr)));
    var errErr := 0;
    if errors != [] {
      var diagnosed := io.WriteStderr(errors);
      errErr := StreamContract.ResultErrno(diagnosed);
      assert StreamContract.WriteStderrSpec(old(io.stderr()), io.trustedStreams(), io.stderr(),
                                            errors, StreamContract.WriteResultCommitted(diagnosed), errErr);
    }
    exit := if outErr != 0 || errErr != 0 then 1 else normalExit;
  }

  method RunCore(raw: UniqSchema.UniqCmdRaw, io: BenchIO.IO) returns (
      exit: int,
      ghost witnessResult: BenchWorld.IOResult<BenchWorld.Bytes>,
                                               ghost stdoutPart: BenchWorld.Bytes,
                                               ghost stderrPart: BenchWorld.Bytes,
                                               ghost hadError: bool
    )
    modifies io.stdinRegion, io.stdoutRegion, io.stderrRegion
    ensures CoreSummary(
              raw, io, exit, [witnessResult], stdoutPart, stderrPart, hadError
            )
  {
    var normalExit: int;
    var out: BenchWorld.Bytes;
    var diagnostics: BenchWorld.Bytes;
    normalExit, witnessResult, stdoutPart, stderrPart, hadError, out, diagnostics := Prepare(raw, io);

    assert PreparedSummary(
        raw, io, normalExit, [witnessResult], stdoutPart, stderrPart, hadError
      , out, diagnostics);
    if Spec.Emits(raw) {
      exit := Flush(io, out, diagnostics, normalExit);
    } else {
      exit := normalExit;
    }
    assert PreparedSummary(
        raw, io, normalExit, [witnessResult], stdoutPart, stderrPart, hadError
      , out, diagnostics);
    assert Spec.Emission(raw, io, out, diagnostics, normalExit, exit);
  }
}
