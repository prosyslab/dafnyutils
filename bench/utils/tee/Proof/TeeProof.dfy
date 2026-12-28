include "../Spec/TeeSpec.dfy"

module TeeProof {
  import opened BenchWorld
  import opened Emission
  import opened Sequences
  import opened TeeSpec

  lemma OutputErrorsNext(outputs: seq<Path>, results: seq<IOResult<WriteReceipt>>, i: nat, phase: Phase)
    requires |results| == |outputs| && i < |outputs|
    ensures OutputErrors(outputs[..i + 1], results[..i + 1], phase) ==
            OutputErrors(outputs[..i], results[..i], phase) + OutputError(outputs[i], results[i], phase)
  {
    var lines: seq<Bytes> := seq(i + 1, k requires 0 <= k < i + 1 =>
      OutputError(outputs[..i + 1][k], results[..i + 1][k], phase));
    assert lines[..i] == seq(i, k requires 0 <= k < i => OutputError(outputs[..i][k], results[..i][k], phase));
  }
}
