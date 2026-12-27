include "IOContract.dfy"

// The inputs of a program that reads every FILE operand to its end.
module InputFiles {
  import opened BenchWorld
  import C = IOContract

  datatype Input = Stdin | File(path: Path)

  // The operand "-" stands for standard input. So does an empty operand list.
  function InputsOf(operands: seq<string>): seq<Input>
  {
    if operands == [] then [Stdin]
    else seq(|operands|, i requires 0 <= i < |operands| => if operands[i] == "-" then Stdin else File(operands[i]))
  }

  // results[i] is the result of reading inputs[i], in this order. A second read of standard input gets what the
  // first one left.
  ghost predicate InputsRead(
    inputs: seq<Input>, fs: FileSystem, streams: TrustedStreamRequest -> TrustedStreamResult,
    beforeStdin: Bytes, afterStdin: Bytes, results: seq<IOResult<Bytes>>
  )
  {
    |results| == |inputs| &&
    exists stdins: seq<Bytes> ::
      |stdins| == |inputs| + 1 && stdins[0] == beforeStdin && stdins[|inputs|] == afterStdin &&
      forall i: nat | i < |inputs| :: InputRead(inputs[i], fs, streams, stdins[i], stdins[i + 1], results[i])
  }

  ghost predicate InputRead(
    input: Input, fs: FileSystem, streams: TrustedStreamRequest -> TrustedStreamResult,
    beforeStdin: Bytes, afterStdin: Bytes, result: IOResult<Bytes>
  )
  {
    match input
    case Stdin =>
      result == C.ObservedReadStdinResultFields(beforeStdin, streams) &&
      afterStdin == C.ObservedReadStdinRemainingFields(beforeStdin, streams)
    case File(path) =>
      result == C.ObservedReadFileResultFields(fs, streams, path) && afterStdin == beforeStdin
  }

  // The data that each read delivered, also if it failed later.
  function Texts(results: seq<IOResult<Bytes>>): seq<Bytes>
  {
    seq(|results|, i requires 0 <= i < |results| => C.ReadResultData(results[i]))
  }
}
