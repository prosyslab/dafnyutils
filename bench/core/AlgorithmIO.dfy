include "IO.dfy"

// The text protocol of the algorithm tasks: tokens and integers on standard input, one answer on standard output.
module AlgorithmIO {
  import opened BenchWorld
  import BenchIO
  import C = IOContract

  predicate Whitespace(ch: char)
  {
    ch in {' ', '\t', '\r', '\n'} || ch as int == 11 || ch as int == 12
  }

  // The longest pieces of `input` without white space, in order.
  method Tokens(input: string) returns (tokens: seq<string>)
  {
    tokens := [];
    var i := 0;
    while i < |input|
      invariant 0 <= i <= |input|
    {
      if Whitespace(input[i]) {
        i := i + 1;
      } else {
        var start := i;
        i := i + 1;
        while i < |input| && !Whitespace(input[i])
          invariant start < i <= |input|
        {
          i := i + 1;
        }
        tokens := tokens + [input[start..i]];
      }
    }
  }

  // Decimal digits after an optional sign.
  method Integer(token: string) returns (value: int, ok: bool)
  {
    var digits := if token != "" && token[0] in "+-" then token[1..] else token;
    value := 0;
    for i := 0 to |digits|
    {
      if !('0' <= digits[i] <= '9') {
        return 0, false;
      }
      value := value * 10 + (digits[i] - '0') as int;
    }
    return if token != "" && token[0] == '-' then -value else value, digits != "";
  }

  method Integers(tokens: seq<string>) returns (values: seq<int>, ok: bool)
  {
    values, ok := [], true;
    for i := 0 to |tokens|
    {
      var value, valid := Integer(tokens[i]);
      values, ok := values + [value], ok && valid;
    }
  }

  // The run printed the answer. The exit status is 1 if that failed.
  twostate predicate Answered(io: BenchIO.IO, text: Bytes, exit: int)
    reads io.stdoutRegion, io.stderrRegion
  {
    io.stderr() == old(io.stderr()) &&
    exists committed: nat, err: int ::
      C.WriteStdoutSpec(old(io.stdout()), old(io.trustedStreams()), io.stdout(), text, committed, err) &&
      exit == if err == 0 then 0 else 1
  }

  // The run printed the error message. The exit status is 2, or 1 if that failed.
  twostate predicate InvalidInput(io: BenchIO.IO, message: Bytes, exit: int)
    reads io.stdoutRegion, io.stderrRegion
  {
    io.stdout() == old(io.stdout()) &&
    exists committed: nat, err: int ::
      C.WriteStderrSpec(old(io.stderr()), old(io.trustedStreams()), io.stderr(), message, committed, err) &&
      exit == if err == 0 then 2 else 1
  }
}
