include "Algorithm20Schema.dfy"
include "../../core/IO.dfy"
include "Algorithm20Spec.dfy"

module Algorithm20Core {
  import BenchIO
  import BenchWorld
  import Schema = Algorithm20Schema
  import CliSpec = Algorithm20Spec
  import AlgorithmIO

  twostate predicate CoreSummary(raw: Schema.Algorithm20CmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdoutRegion, io.stderrRegion
  {
    if CliSpec.Valid(raw) then
      exists result: int ::
        AnswerSummary(raw.time, result) && AlgorithmIO.Answered(io, CliSpec.OutputText(result), exit)
    else
      AlgorithmIO.InvalidInput(io, CliSpec.InvalidInputText(), exit)
  }

  method RunCore(raw: Schema.Algorithm20CmdRaw, io: BenchIO.IO) returns (exit: int)
    modifies io.stdoutRegion, io.stderrRegion
    ensures CoreSummary(raw, io, exit)
  {
    if !CliSpec.Valid(raw) {
      var written := io.WriteStderr(CliSpec.InvalidInputText());
      exit := if written.Err? then 1 else 2;
      return;
    }
    var result := Solve(raw.time);
    var text := CliSpec.OutputText(result);
    var written := io.WriteStdout(text);
    exit := if written.Err? then 1 else 0;
  }

  // Midnight, 00:00, is a palindrome and is less than a day away.
  lemma MidnightIsPalindrome(time: string) returns (wait: nat)
    requires |time| == 5
    ensures CliSpec.PalindromeAfter(time, wait)
  {
    var totalMinutes := CliSpec.TimeToMinutes(time);
    wait := (-totalMinutes) % 1440;
    assert (totalMinutes + wait) % 1440 == 0;
  }

  method Solve(time: string) returns (result: int)
    requires |time| == 5
    ensures AnswerSummary(time, result)
  {
    ghost var midnight := MidnightIsPalindrome(time);
    result := 0;
    while !CliSpec.PalindromeAfter(time, result)
      invariant 0 <= result <= midnight
      invariant forall k: int :: 0 <= k < result ==> !CliSpec.PalindromeAfter(time, k)
      decreases midnight - result
    {
      result := result + 1;
    }
  }

  ghost predicate AnswerSummary(time: string, result: int)
  {
    |time| == 5 &&
    0 <= result &&
    CliSpec.PalindromeAfter(time, result) &&
    forall k: int :: 0 <= k < result ==> !CliSpec.PalindromeAfter(time, k)
  }
}
