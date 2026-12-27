// Mathematical functions on sequences that several specifications use.
module Sequences {
  // All pieces one after another.
  function Concat<T>(pieces: seq<seq<T>>): (joined: seq<T>)
  {
    if pieces == [] then [] else Concat(pieces[..|pieces| - 1]) + pieces[|pieces| - 1]
  } by method {
    joined := [];
    for i := 0 to |pieces|
      invariant joined == Concat(pieces[..i])
    {
      assert pieces[..i + 1][..i] == pieces[..i];
      joined := joined + pieces[i];
    }
    assert pieces[..|pieces|] == pieces;
  }
}
