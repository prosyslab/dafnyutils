include "../Spec/EchoSpec.dfy"

module EchoProof {
  import BenchIO
  import Sequences
  import opened Emission
  import opened EchoSchema
  import opened EchoSpec

  lemma LettersAppend(words: seq<string>, word: string)
    requires forall i | 0 <= i < |words| :: OptionWord(words[i])
    requires OptionWord(word)
    ensures forall i | 0 <= i < |words + [word]| :: OptionWord((words + [word])[i])
    ensures Letters(words + [word]) == Letters(words) + word[1..]
  {
    var all := words + [word];
    var tails := seq(|all|, i requires 0 <= i < |all| && OptionWord(all[i]) => all[i][1..]);
    assert tails[..|words|] ==
           seq(|words|, i requires 0 <= i < |words| && OptionWord(words[i]) => words[i][1..]);
  }

  lemma EscapesOnAppend(letters: string, letter: char)
    ensures EscapesOn(letters + [letter]) <==> letter == 'e' || (letter != 'E' && EscapesOn(letters))
  {
    var all := letters + [letter];
    if letter == 'e' {
      assert all[|letters|..] == [letter];
      assert all[|letters|] == 'e';
    } else if letter != 'E' {
      forall i | 0 <= i < |letters|
        ensures all[i] == letters[i] && ('E' !in all[i..] <==> 'E' !in letters[i..])
      {
        assert all[i..] == letters[i..] + [letter];
      }
    } else {
      forall i | 0 <= i < |all|
        ensures 'E' in all[i..]
      {
        assert all[i..][|letters| - i] == 'E';
      }
    }
  }

  twostate lemma ReportImpliesSpec(raw: EchoCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires PreparedSpec(raw, "POSIXLY_CORRECT" in old(io.env()), report)
    requires Emitted(io, report, OnWriteError, exit)
    ensures Spec(raw, io, exit)
  {
  }
}
