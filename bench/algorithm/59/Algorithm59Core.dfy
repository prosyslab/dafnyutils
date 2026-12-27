include "Algorithm59Schema.dfy"
include "../../core/IO.dfy"
include "Algorithm59Spec.dfy"

module Algorithm59Core {
  import BenchIO
  import BenchWorld
  import Schema = Algorithm59Schema
  import CliSpec = Algorithm59Spec
  import AlgorithmIO

  twostate predicate CoreSummary(raw: Schema.Algorithm59CmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdoutRegion, io.stderrRegion
  {
    if CliSpec.Valid(raw) then
      exists output: string ::
        AnswerSummary(raw.a, raw.s, output) && AlgorithmIO.Answered(io, CliSpec.OutputText(output), exit)
    else
      AlgorithmIO.InvalidInput(io, CliSpec.InvalidInputText(), exit)
  }

  method RunCore(raw: Schema.Algorithm59CmdRaw, io: BenchIO.IO) returns (exit: int)
    modifies io.stdoutRegion, io.stderrRegion
    ensures CoreSummary(raw, io, exit)
  {
    if !CliSpec.Valid(raw) {
      var written := io.WriteStderr(CliSpec.InvalidInputText());
      exit := if written.Err? then 1 else 2;
      return;
    }
    var output := Solve(raw.a, raw.s);
    var text := CliSpec.OutputText(output);
    var written := io.WriteStdout(text);
    exit := if written.Err? then 1 else 0;
  }

  // Left of every position that forbids the swap there are only elements that belong there.
  ghost predicate Closed(a: seq<int>, s: string)
    requires |s| == |a| - 1
  {
    forall b, k :: 0 <= b <= k < |s| && s[k] != '1' ==> a[b] <= k + 1
  }

  ghost predicate AnswerSummary(a: seq<int>, s: string, output: string)
  {
    |s| == |a| - 1 &&
    output == if Closed(a, s) then CliSpec.PositiveResult() else CliSpec.NegativeResult()
  }

  method Solve(a: seq<int>, s: string) returns (output: string)
    requires |a| >= 1 && |s| == |a| - 1
    ensures AnswerSummary(a, s, output)
  {
    var largest, closed := a[0], true;
    ghost var at := 0;
    for k := 0 to |s|
      invariant 0 <= at < |a| && (at == 0 || at < k) && largest == a[at]
      invariant forall b :: 0 <= b < k ==> a[b] <= largest
      invariant closed <==> forall b, j :: 0 <= b <= j < k && s[j] != '1' ==> a[b] <= j + 1
    {
      if a[k] > largest {
        largest := a[k];
        at := k;
      }
      if s[k] != '1' && largest > k + 1 {
        closed := false;
      }
    }
    output := if closed then CliSpec.PositiveResult() else CliSpec.NegativeResult();
  }
}
