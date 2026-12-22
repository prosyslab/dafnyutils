include "../Spec/ExpandSpec.dfy"
include "../../../core/World.dfy"
include "../../../core/IO.dfy"
include "../../../core/IOContract.dfy"
include "../Spec/ExpandSchema.dfy"

module ExpandCore {
  import Text = ExpandSpec
  import StreamContract = IOContract

  import Result = Results
  import BenchIO
  import BenchWorld
  import IOContract
  import Schema = ExpandSchema
  import Spec = ExpandSpec

  function ParseNatFrom(text: string, i: nat, acc: nat): Schema.NatParse
    requires i <= |text|
    decreases |text| - i
  {
    if i == |text| then
      Schema.NatOk(acc)
    else if !Spec.IsDigit(text[i]) then
      Schema.NatErr
    else if acc > (Spec.MaxColumn() - Spec.DigitValue(text[i])) / 10 then
      Schema.NatErr
    else
      ParseNatFrom(text, i + 1, acc * 10 + Spec.DigitValue(text[i]))
  }

  function ParsePositiveNat(text: string): Schema.NatParse
  {
    if |text| == 0 then Schema.NatErr else ParseNatFrom(text, 0, 0)
  }

  function FindTokenEnd(text: string, start: nat): nat
    requires start <= |text|
    ensures start <= FindTokenEnd(text, start) <= |text|
    decreases |text| - start
  {
    if start == |text| || Spec.IsSeparator(text[start]) then
      start
    else
      FindTokenEnd(text, start + 1)
  }

  function ScanMarkers(part: string, i: nat, marker: Schema.MarkerKind, hasMarker: bool): Schema.MarkerScan
    requires i <= |part|
    ensures i <= ScanMarkers(part, i, marker, hasMarker).index <= |part|
    decreases |part| - i
  {
    if i == |part| || !Spec.IsMarker(part[i]) then
      Schema.MarkerScan(i, marker, hasMarker)
    else
      ScanMarkers(part, i + 1, Spec.MarkerOf(part[i]), true)
  }

  function CommitTabValue(
    acc: Schema.TabAccum,
    marker: Schema.MarkerKind,
    value: nat
  ): Schema.TabAccumParse
  {
    if marker == Schema.MarkerSlash then
      if acc.extendSize != 0 then
        Schema.TabAccumErr(
          Text.RepeatOnlyLastMessage(Schema.MarkerSlash)
        )
      else
        Schema.TabAccumOk(Schema.TabAccum(
                            acc.stops, value, acc.incrementSize, marker
                          ))
    else if marker == Schema.MarkerPlus then
      if acc.incrementSize != 0 then
        Schema.TabAccumErr(
          Text.RepeatOnlyLastMessage(Schema.MarkerPlus)
        )
      else
        Schema.TabAccumOk(Schema.TabAccum(
                            acc.stops, acc.extendSize, value, marker
                          ))
    else
      Schema.TabAccumOk(Schema.TabAccum(
                          acc.stops + [value], acc.extendSize,
                          acc.incrementSize, marker
                        ))
  }

  function ParseTabPart(part: string, acc: Schema.TabAccum): Schema.TabAccumParse
  {
    if |part| == 0 then
      Schema.TabAccumOk(acc)
    else
      var scan := ScanMarkers(part, 0, Schema.MarkerNone, false);
      var marker := if scan.hasMarker then scan.marker else acc.activeMarker;
      if scan.index == |part| then
        Schema.TabAccumOk(Schema.TabAccum(
                            acc.stops, acc.extendSize, acc.incrementSize, marker
                          ))
      else
        var end := Spec.FindDigitsEnd(part, scan.index);
        if end < |part| then
          if Spec.IsMarker(part[end]) then
            Schema.TabAccumErr(Text.MarkerNotAtStartMessage(
                                 Spec.MarkerOf(part[end]), part[end..]
                               ))
          else
            Schema.TabAccumErr(
              Text.InvalidCharacterMessage(part[end..])
            )
        else
          var digits := part[scan.index..end];
          match ParsePositiveNat(digits)
          case NatErr =>
            Schema.TabAccumErr(Text.TooLargeMessage(digits))
          case NatOk(value) =>
            CommitTabValue(acc, marker, value)
  }

  function ParseTabTextFrom(text: string, start: nat, acc: Schema.TabAccum): Schema.TabAccumParse
    requires start <= |text|
    decreases |text| - start
  {
    if start == |text| then
      Schema.TabAccumOk(acc)
    else if Spec.IsSeparator(text[start]) then
      ParseTabTextFrom(text, start + 1, acc)
    else
      var end := FindTokenEnd(text, start);
      match ParseTabPart(text[start..end], acc)
      case TabAccumErr(value) => Schema.TabAccumErr(value)
      case TabAccumOk(next) => ParseTabTextFrom(text, end, next)
  }

  function ParseTabArgsFrom(
    args: seq<Schema.TabArg>, i: nat, limit: int,
    acc: Schema.TabAccum
  ): Schema.TabAccumParse
    requires i <= |args|
    decreases |args| - i
  {
    if i == |args| ||
       (limit >= 0 && args[i].tokenIndex >= limit) then
      Schema.TabAccumOk(acc)
    else
      var arg := args[i];
      var argAcc := Schema.TabAccum(
                      acc.stops,
                      acc.extendSize,
                      acc.incrementSize,
                      Schema.MarkerNone
                    );
      var diagnostics := Spec.SyntaxDiagnostics(arg.text);
      if diagnostics != "" then
        Schema.TabAccumErr(diagnostics)
      else
        match ParseTabTextFrom(arg.text, 0, argAcc)
        case TabAccumErr(value) => Schema.TabAccumErr(value)
        case TabAccumOk(next) =>
          ParseTabArgsFrom(args, i + 1, limit, next)
  }

  function FinalizeTabAccum(acc: Schema.TabAccum): Schema.TabParse
  {
    var validationError := Spec.StopsValidationError(acc.stops, 0, 0);
    if validationError != "" then
      Schema.TabErr(validationError)
    else if acc.incrementSize != 0 && acc.extendSize != 0 then
      Schema.TabErr(Spec.MixedRepeatMessage())
    else if |acc.stops| == 0 then
      Schema.TabOk(Schema.TabStops(
                     [],
                     Schema.RepeatFixed(
                       if acc.extendSize != 0 then acc.extendSize
                       else if acc.incrementSize != 0 then acc.incrementSize
                       else 8
                     )
                   ))
    else if |acc.stops| == 1 &&
            acc.extendSize == 0 && acc.incrementSize == 0 then
      Schema.TabOk(Schema.TabStops(
                     [], Schema.RepeatFixed(acc.stops[0])
                   ))
    else
      Schema.TabOk(Schema.TabStops(
                     acc.stops,
                     if acc.extendSize != 0 then
                       Schema.RepeatFixed(acc.extendSize)
                     else if acc.incrementSize != 0 then
                       Schema.RepeatIncremental(acc.incrementSize)
                     else
                       Schema.RepeatNone
                   ))
  }

  function InputsFromOperands(operands: seq<string>): seq<Schema.Input>
    ensures |InputsFromOperands(operands)| == |operands|
    decreases |operands|
  {
    if |operands| == 0 then
      []
    else
      [(if operands[0] == "-" then Schema.Stdin else Schema.File(operands[0]))] +
      InputsFromOperands(operands[1..])
  }

  function ScanCommandOptions(
    raw: Schema.ExpandCmdRaw
  ): Schema.OptionScan
  {
    match ParseTabArgsFrom(
        raw.tabArgs, 0, Spec.RequestTokenIndex(raw),
        Schema.TabAccum([], 0, 0, Schema.MarkerNone)
      )
    case TabAccumErr(value) => Schema.ScanInvalidTabs(value)
    case TabAccumOk(acc) =>
      if Spec.HelpBeforeOther(raw) then Schema.ScanHelp
      else if Spec.VersionBeforeInvalid(raw) then Schema.ScanVersion
      else Schema.ScanContinue(acc)
  }

  function Command(raw: Schema.ExpandCmdRaw): Schema.ExpandCmd
  {
    match ScanCommandOptions(raw)
    case ScanInvalidTabs(value) =>
      Schema.ExpandCmd(
        Schema.ModeInvalidTabs,
        Schema.TabStops([], Schema.RepeatFixed(8)),
        false, value, []
      )
    case ScanHelp =>
      Schema.ExpandCmd(
        Schema.ModeHelp,
        Schema.TabStops([], Schema.RepeatFixed(8)),
        false, "", []
      )
    case ScanVersion =>
      Schema.ExpandCmd(
        Schema.ModeVersion,
        Schema.TabStops([], Schema.RepeatFixed(8)),
        false, "", []
      )
    case ScanContinue(acc) =>
      match FinalizeTabAccum(acc)
      case TabErr(value) =>
        Schema.ExpandCmd(
          Schema.ModeInvalidTabs,
          Schema.TabStops([], Schema.RepeatFixed(8)),
          false, value, []
        )
      case TabOk(tabs) =>
        var inputs := InputsFromOperands(raw.operands);
        Schema.ExpandCmd(
          Schema.ModeRun, tabs, raw.seenInitial, "",
          if |inputs| == 0 then [Schema.Stdin] else inputs
        )
  }

  function Spaces(count: nat): BenchWorld.Bytes
    decreases count
  {
    if count == 0 then [] else [' '] + Spaces(count - 1)
  }

  function NextFixedSpaces(width: nat, column: nat): nat
  {
    if width == 0 then 1 else
    var rem := column % width;
    if rem == 0 then width else width - rem
  }

  function NextIncrementalSpaces(base: nat, width: nat, column: nat): nat
  {
    if width == 0 then 1 else if column < base then base - column else
    var rem := (column - base) % width;
    if rem == 0 then width else width - rem
  }

  function NextStopSpaces(stops: seq<nat>, column: nat): nat
    decreases |stops|
  {
    if |stops| == 0 then
      1
    else if column < stops[0] then
      stops[0] - column
    else
      NextStopSpaces(stops[1..], column)
  }

  function HasFutureStop(stops: seq<nat>, column: nat): bool
    decreases |stops|
  {
    |stops| > 0 && (column < stops[0] || HasFutureStop(stops[1..], column))
  }

  function TabSpaces(tabs: Schema.TabStops, column: nat): nat
  {
    match tabs
    case TabStops(stops, repeat) =>
      if HasFutureStop(stops, column) then
        NextStopSpaces(stops, column)
      else
        match repeat
        case RepeatNone => 1
        case RepeatFixed(width) => NextFixedSpaces(width, column)
        case RepeatIncremental(width) =>
          if |stops| == 0 then
            NextFixedSpaces(width, column)
          else
            NextIncrementalSpaces(Spec.LastStop(stops), width, column)
  }

  function BackspaceColumn(column: nat): nat
  {
    if column == 0 then 0 else column - 1
  }

  function LeadingAfterByte(b: BenchWorld.RawByte, leading: bool): bool
  {
    if b == '\n' then true else leading && (b == ' ' || b == '\t')
  }

  ghost predicate ByteExpansionSummary(
    tabs: Schema.TabStops,
    initialOnly: bool,
    b: BenchWorld.RawByte,
    column: nat,
    leading: bool,
    piece: BenchWorld.Bytes,
    nextColumn: nat,
    nextLeading: bool
  )
  {
    var spaces := TabSpaces(tabs, column);
    if initialOnly && !leading then
      piece == [b] &&
      (if b == '\n' then
         nextColumn == 0 && nextLeading
       else
         nextColumn == column && !nextLeading)
    else if b == '\t' then
      piece == Spaces(spaces) &&
      nextColumn == column + spaces &&
      nextLeading == LeadingAfterByte(b, leading)
    else if b == '\n' then
      piece == ['\n'] &&
      nextColumn == 0 &&
      nextLeading == LeadingAfterByte(b, leading)
    else if b == (8 as char) then
      piece == [(8 as char)] &&
      nextColumn == BackspaceColumn(column) &&
      nextLeading == LeadingAfterByte(b, leading)
    else
      piece == [b] &&
      nextColumn == column + 1 &&
      nextLeading == LeadingAfterByte(b, leading)
  }

  ghost predicate DataExpansionWitnessSummary(
    tabs: Schema.TabStops,
    initialOnly: bool,
    data: BenchWorld.Bytes,
    column: nat,
    leading: bool,
    output: BenchWorld.Bytes,
    nextColumn: nat,
    nextLeading: bool,
    pieces: seq<BenchWorld.Bytes>,
    columns: seq<nat>,
    leadings: seq<bool>
  )
  {
    |pieces| == |data| &&
    |columns| == |data| + 1 &&
    |leadings| == |data| + 1 &&
    columns[0] == column &&
    leadings[0] == leading &&
    columns[|data|] == nextColumn &&
    leadings[|data|] == nextLeading &&
    (forall i: nat :: i < |data| ==>
                        ByteExpansionSummary(
                          tabs, initialOnly, data[i], columns[i], leadings[i],
                          pieces[i], columns[i + 1], leadings[i + 1]
                        )) &&
    output == Spec.JoinPieces(pieces)
  }

  ghost predicate ReadStepSummary(
    input: Schema.Input,
    preFs: BenchWorld.FileSystem,
    stdinBefore: BenchWorld.Bytes,
    stdinAfter: BenchWorld.Bytes,
    result: BenchWorld.IOResult<BenchWorld.Bytes>,
                                preStreams: (BenchWorld.TrustedStreamRequest) -> BenchWorld.TrustedStreamResult
  )
  {
    match input
    case Stdin =>
      result == IOContract.ObservedReadStdinResultFields(stdinBefore, preStreams) &&
      stdinAfter == IOContract.ObservedReadStdinRemainingFields(stdinBefore, preStreams)
    case File(path) =>
      result == IOContract.ObservedReadFileResultFields(preFs, preStreams, path) &&
      stdinAfter == stdinBefore
  }

  ghost predicate InputPieceSummary(
    cmd: Schema.ExpandCmd,
    result: BenchWorld.IOResult<BenchWorld.Bytes>,
                                column: nat,
                                leading: bool,
                                output: BenchWorld.Bytes,
                                nextColumn: nat,
                                nextLeading: bool
  )
  {
    match result
    case Ok(data) =>
      exists pieces: seq<BenchWorld.Bytes>,
        columns: seq<nat>, leadings: seq<bool> ::
        DataExpansionWitnessSummary(
          cmd.tabs, cmd.initialOnly, data, column, leading,
          output, nextColumn, nextLeading, pieces, columns, leadings
        )
    case Err(error) =>
      if error.StreamFailure? then
        exists pieces: seq<BenchWorld.Bytes>,
          columns: seq<nat>, leadings: seq<bool> ::
          DataExpansionWitnessSummary(
            cmd.tabs, cmd.initialOnly, error.partial, column, leading,
            output, nextColumn, nextLeading, pieces, columns, leadings
          )
      else output == [] && nextColumn == column && nextLeading == leading
  }

  ghost predicate ErrorPieceSummary(
    input: Schema.Input,
    result: BenchWorld.IOResult<BenchWorld.Bytes>,
                                output: BenchWorld.Bytes,
                                hadError: bool
  )
  {
    match input
    case Stdin =>
      output == (if result.Err? then Spec.ErrorMessage("-", result.e) else []) &&
      hadError == result.Err?
    case File(path) =>
      match result
      case Ok(_) => output == [] && !hadError
      case Err(err) => output == Spec.ErrorMessage(path, err) && hadError
  }

  ghost predicate InputTracePrefixSummary(
    cmd: Schema.ExpandCmd,
    preFs: BenchWorld.FileSystem,
    preStdin: BenchWorld.Bytes,
    count: nat,
    currentStdin: BenchWorld.Bytes,
    output: BenchWorld.Bytes,
    errorOutput: BenchWorld.Bytes,
    hadError: bool,
    results: seq<BenchWorld.IOResult<BenchWorld.Bytes>>,
    outputPieces: seq<BenchWorld.Bytes>,
    errorPieces: seq<BenchWorld.Bytes>,
    errorFlags: seq<bool>,
    columns: seq<nat>,
    leadings: seq<bool>,
    stdinStates: seq<BenchWorld.Bytes>,
    preStreams: (BenchWorld.TrustedStreamRequest) -> BenchWorld.TrustedStreamResult
  )
  {
    count <= |cmd.inputs| &&
    |results| == count &&
    |outputPieces| == count &&
    |errorPieces| == count &&
    |errorFlags| == count &&
    |columns| == count + 1 &&
    |leadings| == count + 1 &&
    |stdinStates| == count + 1 &&
    columns[0] == 0 &&
    leadings[0] &&
    stdinStates[0] == preStdin &&
    stdinStates[count] == currentStdin &&
    (forall i: nat :: i < count ==>
                        ReadStepSummary(
                          cmd.inputs[i], preFs, stdinStates[i], stdinStates[i + 1],
                          results[i],
                          preStreams
                        ) &&
                        InputPieceSummary(
                          cmd, results[i], columns[i], leadings[i],
                          outputPieces[i], columns[i + 1], leadings[i + 1]
                        ) &&
                        ErrorPieceSummary(
                          cmd.inputs[i], results[i], errorPieces[i], errorFlags[i]
                        )) &&
    output == Spec.JoinPieces(outputPieces) &&
    errorOutput == Spec.JoinPieces(errorPieces) &&
    hadError == (exists i: nat :: i < |errorFlags| && errorFlags[i])
  }

  ghost predicate InputTraceSummary(
    cmd: Schema.ExpandCmd,
    preFs: BenchWorld.FileSystem,
    preStdin: BenchWorld.Bytes,
    postStdin: BenchWorld.Bytes,
    output: BenchWorld.Bytes,
    errorOutput: BenchWorld.Bytes,
    hadError: bool,
    preStreams: (BenchWorld.TrustedStreamRequest) -> BenchWorld.TrustedStreamResult
  )
  {
    exists
      results: seq<BenchWorld.IOResult<BenchWorld.Bytes>>,
      outputPieces: seq<BenchWorld.Bytes>,
      errorPieces: seq<BenchWorld.Bytes>,
      errorFlags: seq<bool>,
      columns: seq<nat>,
      leadings: seq<bool>,
      stdinStates: seq<BenchWorld.Bytes> ::
      InputTracePrefixSummary(
        cmd, preFs, preStdin, |cmd.inputs|, postStdin,
        output, errorOutput, hadError, results, outputPieces,
        errorPieces, errorFlags, columns, leadings, stdinStates,
        preStreams
      )
  }

  lemma JoinPiecesSnoc(
    pieces: seq<BenchWorld.Bytes>,
    piece: BenchWorld.Bytes
  )
    ensures Spec.JoinPieces(pieces + [piece]) ==
            Spec.JoinPieces(pieces) + piece
    decreases |pieces|
  {
    if |pieces| > 0 {
      JoinPiecesSnoc(pieces[1..], piece);
      assert (pieces + [piece])[1..] == pieces[1..] + [piece];
    }
  }

  lemma AppendInputTraceWitness(
    cmd: Schema.ExpandCmd,
    preFs: BenchWorld.FileSystem,
    preStdin: BenchWorld.Bytes,
    count: nat,
    currentStdin: BenchWorld.Bytes,
    output: BenchWorld.Bytes,
    errorOutput: BenchWorld.Bytes,
    hadError: bool,
    results: seq<BenchWorld.IOResult<BenchWorld.Bytes>>,
    outputPieces: seq<BenchWorld.Bytes>,
    errorPieces: seq<BenchWorld.Bytes>,
    errorFlags: seq<bool>,
    columns: seq<nat>,
    leadings: seq<bool>,
    stdinStates: seq<BenchWorld.Bytes>,
    result: BenchWorld.IOResult<BenchWorld.Bytes>,
                                outputPiece: BenchWorld.Bytes,
                                errorPiece: BenchWorld.Bytes,
                                errorFlag: bool,
                                nextColumn: nat,
                                nextLeading: bool,
                                nextStdin: BenchWorld.Bytes,
                                preStreams: (BenchWorld.TrustedStreamRequest) -> BenchWorld.TrustedStreamResult
  )
    requires InputTracePrefixSummary(
               cmd, preFs, preStdin, count, currentStdin,
               output, errorOutput, hadError, results, outputPieces,
               errorPieces, errorFlags, columns, leadings, stdinStates,
               preStreams
             )
    requires count < |cmd.inputs|
    requires ReadStepSummary(
               cmd.inputs[count], preFs, currentStdin, nextStdin, result,
               preStreams
             )
    requires InputPieceSummary(
               cmd, result, columns[count], leadings[count],
               outputPiece, nextColumn, nextLeading
             )
    requires ErrorPieceSummary(
               cmd.inputs[count], result, errorPiece, errorFlag
             )
    ensures InputTracePrefixSummary(
              cmd, preFs, preStdin, count + 1, nextStdin,
              output + outputPiece, errorOutput + errorPiece,
              hadError || errorFlag, results + [result],
              outputPieces + [outputPiece], errorPieces + [errorPiece],
              errorFlags + [errorFlag], columns + [nextColumn],
              leadings + [nextLeading], stdinStates + [nextStdin],
              preStreams
            )
  {
    reveal InputTracePrefixSummary();
    JoinPiecesSnoc(outputPieces, outputPiece);
    JoinPiecesSnoc(errorPieces, errorPiece);
    assert forall i: nat :: i < count + 1 ==>
                              ReadStepSummary(
                                cmd.inputs[i], preFs,
                                (stdinStates + [nextStdin])[i],
                                (stdinStates + [nextStdin])[i + 1],
                                (results + [result])[i],
                                preStreams
                              ) &&
                              InputPieceSummary(
                                cmd, (results + [result])[i],
                                (columns + [nextColumn])[i],
                                (leadings + [nextLeading])[i],
                                (outputPieces + [outputPiece])[i],
                                (columns + [nextColumn])[i + 1],
                                (leadings + [nextLeading])[i + 1]
                              ) &&
                              ErrorPieceSummary(
                                cmd.inputs[i], (results + [result])[i],
                                (errorPieces + [errorPiece])[i],
                                (errorFlags + [errorFlag])[i]
                              ) by {
      forall i: nat | i < count + 1
        ensures ReadStepSummary(
                  cmd.inputs[i], preFs,
                  (stdinStates + [nextStdin])[i],
                  (stdinStates + [nextStdin])[i + 1],
                  (results + [result])[i],
                  preStreams
                ) &&
                InputPieceSummary(
                  cmd, (results + [result])[i],
                  (columns + [nextColumn])[i],
                  (leadings + [nextLeading])[i],
                  (outputPieces + [outputPiece])[i],
                  (columns + [nextColumn])[i + 1],
                  (leadings + [nextLeading])[i + 1]
                ) &&
                ErrorPieceSummary(
                  cmd.inputs[i], (results + [result])[i],
                  (errorPieces + [errorPiece])[i],
                  (errorFlags + [errorFlag])[i]
                )
      {
        if i == count {
          assert (stdinStates + [nextStdin])[i] == currentStdin;
          assert (columns + [nextColumn])[i] == columns[count];
          assert (leadings + [nextLeading])[i] == leadings[count];
        }
      }
    }
    assert (exists i: nat ::
              i < |errorFlags + [errorFlag]| &&
              (errorFlags + [errorFlag])[i]) ==
           (hadError || errorFlag) by {
      if hadError {
        ghost var i: nat :| i < |errorFlags| && errorFlags[i];
      }
      if exists i: nat ::
          i < |errorFlags + [errorFlag]| &&
          (errorFlags + [errorFlag])[i] {
        ghost var i: nat :|
          i < |errorFlags + [errorFlag]| &&
          (errorFlags + [errorFlag])[i];
        if i < count {
          assert hadError;
        } else {
          assert i == count;
        }
      }
    }
  }

  method ExpandDataFromMethod(
    tabs: Schema.TabStops,
    initialOnly: bool,
    data: BenchWorld.Bytes,
    column: nat,
    leading: bool
  )
    returns (
      out: BenchWorld.Bytes,
      nextColumn: nat,
      nextLeading: bool,
      ghost pieces: seq<BenchWorld.Bytes>,
      ghost columns: seq<nat>,
      ghost leadings: seq<bool>
    )
    ensures DataExpansionWitnessSummary(
              tabs, initialOnly, data, column, leading,
              out, nextColumn, nextLeading, pieces, columns, leadings
            )
  {
    out := [];
    nextColumn := column;
    nextLeading := leading;
    pieces := [];
    columns := [column];
    leadings := [leading];
    var i := 0;
    while i < |data|
      invariant 0 <= i <= |data|
      invariant |pieces| == i
      invariant |columns| == i + 1
      invariant |leadings| == i + 1
      invariant columns[0] == column
      invariant leadings[0] == leading
      invariant columns[i] == nextColumn
      invariant leadings[i] == nextLeading
      invariant forall j: nat :: j < i ==>
                                   ByteExpansionSummary(
                                     tabs, initialOnly, data[j], columns[j], leadings[j],
                                     pieces[j], columns[j + 1], leadings[j + 1]
                                   )
      invariant out == Spec.JoinPieces(pieces)
      decreases |data| - i
    {
      var byte := data[i];
      var piece: BenchWorld.Bytes;
      var stepColumn: nat;
      var stepLeading: bool;
      if initialOnly && !nextLeading {
        piece := [byte];
        if byte == '\n' {
          stepColumn := 0;
          stepLeading := true;
        } else {
          stepColumn := nextColumn;
          stepLeading := false;
        }
      } else if byte == '\t' {
        var spaces := TabSpaces(tabs, nextColumn);
        piece := Spaces(spaces);
        stepColumn := nextColumn + spaces;
        stepLeading := LeadingAfterByte(byte, nextLeading);
      } else if byte == '\n' {
        piece := ['\n'];
        stepColumn := 0;
        stepLeading := LeadingAfterByte(byte, nextLeading);
      } else if byte == (8 as char) {
        piece := [(8 as char)];
        stepColumn := BackspaceColumn(nextColumn);
        stepLeading := LeadingAfterByte(byte, nextLeading);
      } else {
        piece := [byte];
        stepColumn := nextColumn + 1;
        stepLeading := LeadingAfterByte(byte, nextLeading);
      }
      assert ByteExpansionSummary(
          tabs, initialOnly, byte, nextColumn, nextLeading,
          piece, stepColumn, stepLeading
        );

      ghost var priorPieces := pieces;
      ghost var priorColumns := columns;
      ghost var priorLeadings := leadings;
      JoinPiecesSnoc(priorPieces, piece);
      out := out + piece;
      pieces := priorPieces + [piece];
      columns := priorColumns + [stepColumn];
      leadings := priorLeadings + [stepLeading];
      nextColumn := stepColumn;
      nextLeading := stepLeading;
      assert forall j: nat :: j < i + 1 ==>
                                ByteExpansionSummary(
                                  tabs, initialOnly, data[j], columns[j], leadings[j],
                                  pieces[j], columns[j + 1], leadings[j + 1]
                                ) by {
        forall j: nat | j < i + 1
          ensures ByteExpansionSummary(
                    tabs, initialOnly, data[j], columns[j], leadings[j],
                    pieces[j], columns[j + 1], leadings[j + 1]
                  )
        {
          if j < i {
            assert pieces[j] == priorPieces[j];
            assert columns[j] == priorColumns[j];
            assert columns[j + 1] == priorColumns[j + 1];
            assert leadings[j] == priorLeadings[j];
            assert leadings[j + 1] == priorLeadings[j + 1];
          } else {
            assert j == i;
            assert data[j] == byte;
            assert pieces[j] == piece;
            assert columns[j] == priorColumns[i];
            assert leadings[j] == priorLeadings[i];
          }
        }
      }
      assert out == Spec.JoinPieces(pieces);
      i := i + 1;
    }
    reveal DataExpansionWitnessSummary();
  }

  method ProcessInputPieceMethod(
    cmd: Schema.ExpandCmd,
    result: BenchWorld.IOResult<BenchWorld.Bytes>,
                                column: nat,
                                leading: bool
  )
    returns (
      out: BenchWorld.Bytes,
      nextColumn: nat,
      nextLeading: bool
    )
    ensures InputPieceSummary(
              cmd, result, column, leading, out, nextColumn, nextLeading
            )
  {
    match result
    case Ok(data) =>
      ghost var pieces: seq<BenchWorld.Bytes>;
      ghost var columns: seq<nat>;
      ghost var leadings: seq<bool>;
      out, nextColumn, nextLeading, pieces, columns, leadings :=
        ExpandDataFromMethod(
          cmd.tabs, cmd.initialOnly, data, column, leading
        );
    case Err(error) =>
      if error.StreamFailure? {
        ghost var pieces: seq<BenchWorld.Bytes>;
        ghost var columns: seq<nat>;
        ghost var leadings: seq<bool>;
        out, nextColumn, nextLeading, pieces, columns, leadings :=
          ExpandDataFromMethod(
            cmd.tabs, cmd.initialOnly, error.partial, column, leading
          );
      } else {
        out := [];
        nextColumn := column;
        nextLeading := leading;
      }
  }

  method ErrorPieceMethod(input: Schema.Input, result: BenchWorld.IOResult<BenchWorld.Bytes>)
    returns (out: BenchWorld.Bytes, had: bool)
    ensures ErrorPieceSummary(input, result, out, had)
  {
    match input
    case Stdin =>
      out := if result.Err? then Text.ErrorMessage("-", result.e) else [];
      had := result.Err?;
    case File(path) =>
      match result
      case Ok(_) =>
        out := [];
        had := false;
      case Err(err) =>
        out := Text.ErrorMessage(path, err);
        had := true;
  }

  twostate predicate PreparedSummary(
    raw: Schema.ExpandCmdRaw, io: BenchIO.IO, exit: int
  , plannedStdout: BenchWorld.Bytes, plannedStderr: BenchWorld.Bytes)
    reads io.stdinRegion
  {
    var cmd := Command(raw);
    if cmd.mode == Schema.ModeHelp then
      io.stdin() == old(io.stdin()) &&
      plannedStdout == Spec.HelpText() &&
      plannedStderr == [] &&
      exit == 0
    else if cmd.mode == Schema.ModeVersion then
      io.stdin() == old(io.stdin()) &&
      plannedStdout == Spec.VersionText() &&
      plannedStderr == [] &&
      exit == 0
    else if cmd.mode == Schema.ModeInvalidTabs then
      io.stdin() == old(io.stdin()) &&
      plannedStdout == [] &&
      plannedStderr == Spec.InvalidTabsMessage(cmd.invalidTabsValue) &&
      exit == 1
    else
      exists output: BenchWorld.Bytes,
        errorOutput: BenchWorld.Bytes, hadError: bool ::
        InputTraceSummary(
          cmd, old(io.fs()), old(io.stdin()), io.stdin(),
          output, errorOutput, hadError,
          old(io.trustedStreams())
        ) &&
        plannedStdout == output &&
        plannedStderr == errorOutput &&
        exit == (if hadError then 1 else 0)
  }

  method {:isolate_assertions} Prepare(raw: Schema.ExpandCmdRaw, io: BenchIO.IO) returns (exit: int, plannedOut: BenchWorld.Bytes, plannedErr: BenchWorld.Bytes)
    modifies io.stdinRegion
    ensures PreparedSummary(raw, io, exit, plannedOut, plannedErr)
  {
    plannedOut := [];
    plannedErr := [];

    ghost var preFs := io.fs();
    ghost var preStdin := io.stdin();
    var cmd := Command(raw);

    match cmd.mode
    case ModeHelp =>
      var help := Spec.HelpText();
      plannedOut := plannedOut + help;
      exit := 0;
    case ModeVersion =>
      var version := Spec.VersionText();
      plannedOut := plannedOut + version;
      exit := 0;
    case ModeInvalidTabs =>
      var msg := Text.InvalidTabsMessage(cmd.invalidTabsValue);
      plannedErr := plannedErr + msg;
      exit := 1;
    case ModeRun =>
      var out: BenchWorld.Bytes := [];
      var err: BenchWorld.Bytes := [];
      var hadError := false;
      var column: nat := 0;
      var leading := true;
      ghost var results: seq<BenchWorld.IOResult<BenchWorld.Bytes>> := [];
      ghost var outputPieces: seq<BenchWorld.Bytes> := [];
      ghost var errorPieces: seq<BenchWorld.Bytes> := [];
      ghost var errorFlags: seq<bool> := [];
      ghost var columns: seq<nat> := [0];
      ghost var leadings: seq<bool> := [true];
      ghost var stdinStates: seq<BenchWorld.Bytes> := [preStdin];
      var inputCount: nat := |cmd.inputs|;
      var i: nat := 0;
      while i < inputCount
        invariant inputCount == |cmd.inputs|
        invariant 0 <= i <= inputCount
        invariant plannedOut == []
        invariant plannedErr == []
        invariant |columns| == i + 1 && columns[i] == column
        invariant |leadings| == i + 1 && leadings[i] == leading
        invariant |stdinStates| == i + 1 && stdinStates[i] == io.stdin()
        invariant InputTracePrefixSummary(
                    cmd, preFs, preStdin, i, io.stdin(),
                    out, err, hadError, results, outputPieces,
                    errorPieces, errorFlags, columns, leadings, stdinStates,
                    old(io.trustedStreams())
                  )
      {
        var input := cmd.inputs[i];
        var readResult: BenchWorld.IOResult<BenchWorld.Bytes>;
        ghost var currentStdin := io.stdin();
        match input {
          case Stdin =>
            ghost var beforeStdin := io.stdin();
            readResult := io.ReadStdin();
          case File(path) =>
            readResult := io.ReadFile(path);
            assert readResult == IOContract.ObservedReadFileResultFields(preFs, old(io.trustedStreams()), path);
        }
        assert ReadStepSummary(
            input, preFs, currentStdin, io.stdin(), readResult,
            old(io.trustedStreams())
          );

        var outPiece, nextColumn, nextLeading :=
          ProcessInputPieceMethod(cmd, readResult, column, leading);
        var errPiece, hadPiece := ErrorPieceMethod(input, readResult);
        AppendInputTraceWitness(
          cmd, preFs, preStdin, i, currentStdin,
          out, err, hadError, results, outputPieces,
          errorPieces, errorFlags, columns, leadings, stdinStates,
          readResult, outPiece, errPiece, hadPiece,
          nextColumn, nextLeading, io.stdin(),
          old(io.trustedStreams())
        );
        out := out + outPiece;
        err := err + errPiece;
        hadError := hadError || hadPiece;
        column := nextColumn;
        leading := nextLeading;
        results := results + [readResult];
        outputPieces := outputPieces + [outPiece];
        errorPieces := errorPieces + [errPiece];
        errorFlags := errorFlags + [hadPiece];
        columns := columns + [nextColumn];
        leadings := leadings + [nextLeading];
        stdinStates := stdinStates + [io.stdin()];
        var next: nat := i + 1;
        assert next <= inputCount;
        assert inputCount - next < inputCount - i;
        i := next;
      }
      assert InputTraceSummary(
          cmd, preFs, preStdin, io.stdin(), out, err, hadError,
          old(io.trustedStreams())
        );
      plannedOut := plannedOut + out;
      plannedErr := plannedErr + err;
      exit := if hadError then 1 else 0;
      assert InputTraceSummary(
          cmd, preFs, preStdin, io.stdin(), out, err, hadError,
          old(io.trustedStreams())
        );
      assert exists
          output: BenchWorld.Bytes,
          errorOutput: BenchWorld.Bytes,
          failed: bool ::
          InputTraceSummary(
            cmd, preFs, preStdin, io.stdin(),
            output, errorOutput, failed,
            old(io.trustedStreams())
          ) &&
          plannedOut == output &&
          plannedErr == errorOutput &&
          exit == (if failed then 1 else 0);

  }

  twostate predicate CoreSummary(raw: Schema.ExpandCmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdinRegion, io.stdoutRegion, io.stderrRegion
  {
    exists out: BenchWorld.Bytes, diagnostics: BenchWorld.Bytes, normalExit: int ::
      PreparedSummary(raw, io, normalExit,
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
      errors := errors + Text.StreamWriteErrorMessage(message);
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

  method RunCore(raw: Schema.ExpandCmdRaw, io: BenchIO.IO) returns (exit: int)
    modifies io.stdinRegion, io.stdoutRegion, io.stderrRegion
    ensures CoreSummary(raw, io, exit)
  {
    var normalExit, out, diagnostics := Prepare(raw, io);

    assert PreparedSummary(raw, io, normalExit, out, diagnostics);
    if Spec.Emits(raw) {
      exit := Flush(io, out, diagnostics, normalExit);
    } else {
      exit := normalExit;
    }
    assert PreparedSummary(raw, io, normalExit, out, diagnostics);
    assert Spec.Emission(raw, io, out, diagnostics, normalExit, exit);
  }
}
