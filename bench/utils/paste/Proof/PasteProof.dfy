include "../Spec/PasteSpec.dfy"

module PasteProof {
  import BenchIO
  import opened BenchWorld
  import opened PasteSchema
  import opened PasteSpec
  import opened Emission
  import opened InputFiles
  import opened Sequences

  lemma ConcatSnoc<T>(pieces: seq<seq<T>>, last: seq<T>)
    ensures Concat(pieces + [last]) == Concat(pieces) + last
  {
    assert (pieces + [last])[..|pieces|] == pieces;
  }

  lemma TokensSnoc(tokens: seq<Token>, token: Token)
    ensures Concat(WrittenTokens(tokens + [token])) == Concat(WrittenTokens(tokens)) + Written(token)
  {
    assert WrittenTokens(tokens + [token]) == WrittenTokens(tokens) + [Written(token)];
    ConcatSnoc(WrittenTokens(tokens), Written(token));
  }

  lemma TerminatedSnoc(lines: seq<Bytes>, line: Bytes, end: RawByte)
    ensures Concat(Terminated(lines + [line], end)) == Concat(Terminated(lines, end)) + line + [end]
  {
    assert Terminated(lines + [line], end) == Terminated(lines, end) + [line + [end]];
    ConcatSnoc(Terminated(lines, end), line + [end]);
  }

  // Every input before operand `i` is a FILE or "-".
  lemma {:induction false} OperandCounts(inputs: seq<Input>, i: nat)
    requires i <= |inputs|
    ensures |FileInputs(inputs[..i])| + multiset(inputs[..i])[Stdin] == i
  {
    if i > 0 {
      OperandCounts(inputs, i - 1);
      OperandStep(inputs, i - 1);
    }
  }

  lemma OperandStep(inputs: seq<Input>, i: nat)
    requires i < |inputs|
    ensures multiset(inputs[..i + 1])[Stdin] == multiset(inputs[..i])[Stdin] + if inputs[i].Stdin? then 1 else 0
    ensures FileInputs(inputs[..i + 1]) == FileInputs(inputs[..i]) + if inputs[i].File? then [inputs[i]] else []
  {
    assert inputs[..i + 1] == inputs[..i] + [inputs[i]];
    assert inputs[..i + 1][..i] == inputs[..i];
  }

  lemma {:induction false} OperandMonotone(inputs: seq<Input>, i: nat, j: nat)
    requires i <= j <= |inputs|
    ensures multiset(inputs[..i])[Stdin] <= multiset(inputs[..j])[Stdin]
    ensures |FileInputs(inputs[..i])| <= |FileInputs(inputs[..j])|
    decreases j - i
  {
    if i < j {
      OperandStep(inputs, i);
      OperandMonotone(inputs, i + 1, j);
    }
  }

  lemma {:induction false} FilesAreFiles(inputs: seq<Input>)
    ensures forall k | 0 <= k < |FileInputs(inputs)| :: FileInputs(inputs)[k].File?
  {
    if inputs != [] {
      FilesAreFiles(inputs[..|inputs| - 1]);
    }
  }

  // Opening and reading files leaves the bytes of standard input.
  lemma FilesKeepStdin(
    files: seq<Input>, onStdin: seq<bool>, fs: FileSystem, streams: TrustedStreamRequest -> TrustedStreamResult,
    before: InputState, after: InputState, results: seq<IOResult<Bytes>>
  )
    requires FilesOpened(files, onStdin, fs, streams, before, after, results)
    requires forall k | 0 <= k < |files| :: files[k].File?
    ensures after.bytes == before.bytes
  {
    var states: seq<InputState> :|
      |states| == |files| + 1 && states[0] == before && states[|files|] == after &&
      forall i: nat | i < |files| ::
        FileOpened(files[i], onStdin[i], fs, streams, states[i], states[i + 1], results[i]);
    for i := 0 to |files|
      invariant states[i].bytes == before.bytes
    {
      assert FileOpened(files[i], onStdin[i], fs, streams, states[i], states[i + 1], results[i]);
    }
  }

  // The reads of standard input up to FILE operand `k` are among all of them.
  lemma OnStdinMonotone(onStdin: seq<bool>, k: nat)
    requires k < |onStdin|
    ensures multiset(onStdin[..k + 1])[true] == multiset(onStdin[..k])[true] + if onStdin[k] then 1 else 0
    ensures multiset(onStdin[..k + 1])[true] <= multiset(onStdin)[true]
  {
    assert onStdin[..k + 1] == onStdin[..k] + [onStdin[k]];
    assert onStdin == onStdin[..k + 1] + onStdin[k + 1..];
  }

  twostate lemma ReportImpliesSpec(raw: PasteCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
    ensures Spec(raw, io, exit)
  {
  }
}
