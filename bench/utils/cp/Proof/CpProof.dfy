include "../Spec/CpSpec.dfy"

// Reading the number of a backup name back from its decimal text.
module CpProof {
  import BenchIO
  import Decimal
  import S = CpSpec
  import opened BenchWorld
  import opened Emission
  import opened CpSchema

  predicate Digit(c: char)
  {
    '0' <= c <= '9'
  }

  predicate Digits(text: string)
  {
    forall i | 0 <= i < |text| :: Digit(text[i])
  }

  function Value(text: string): nat
    requires Digits(text)
    decreases |text|
  {
    if text == "" then 0 else Value(text[..|text| - 1]) * 10 + (text[|text| - 1] as int - '0' as int)
  }

  lemma NatTextShape(value: nat)
    ensures Digits(Decimal.NatText(value)) && |Decimal.NatText(value)| >= 1
    ensures value > 0 ==> Decimal.NatText(value)[0] != '0'
    ensures Value(Decimal.NatText(value)) == value
  {
    var text := Decimal.NatText(value);
    var digit := "0123456789"[value % 10];
    assert Digit(digit) && digit as int - '0' as int == value % 10;
    if value < 10 {
      assert text == [digit];
      assert text[..|text| - 1] == "";
    } else {
      NatTextShape(value / 10);
      assert text == Decimal.NatText(value / 10) + [digit];
      assert text[..|text| - 1] == Decimal.NatText(value / 10);
      assert text[0] == Decimal.NatText(value / 10)[0];
    }
  }

  lemma ValueText(text: string)
    requires Digits(text) && |text| >= 1 && text[0] != '0'
    ensures Value(text) > 0 && Decimal.NatText(Value(text)) == text
    decreases |text|
  {
    var last := text[|text| - 1];
    var digit := last as int - '0' as int;
    assert Digit(last);
    assert "0123456789"[digit] == last;
    if |text| == 1 {
      assert text == [last];
      assert text[..0] == "";
    } else {
      var front := text[..|text| - 1];
      assert front[0] == text[0];
      ValueText(front);
      assert Value(text) == Value(front) * 10 + digit;
      assert Value(text) / 10 == Value(front) && Value(text) % 10 == digit;
      assert text == front + [last];
    }
  }

  // A backup name of `base` is `base`, ".~", the digits of its number and "~".
  lemma NumberedParts(base: string, name: string, version: nat)
    requires S.NumberedName(base, name, version)
    ensures |name| >= |base| + 4
    ensures name[..|base| + 2] == base + ".~" && name[|name| - 1] == '~'
    ensures name[|base| + 2..|name| - 1] == Decimal.NatText(version)
    ensures Digits(name[|base| + 2..|name| - 1]) && name[|base| + 2] != '0'
    ensures Value(name[|base| + 2..|name| - 1]) == version
  {
    var digits := Decimal.NatText(version);
    NatTextShape(version);
    assert name == base + ".~" + digits + "~";
    assert name[..|base| + 2] == base + ".~";
    assert name[|base| + 2..|name| - 1] == digits;
  }

  lemma NoChildren()
    ensures S.ChildParts([]) == [] && S.AllSucceeded([]) && !S.AnyIntoSelf([])
  {
  }

  lemma ExtendChildren(children: seq<S.Visit>, next: S.Visit)
    ensures S.ChildParts(children + [next]) == S.ChildParts(children) + next.parts
    ensures S.AllSucceeded(children + [next]) == (S.AllSucceeded(children) && next.ok)
    ensures S.AnyIntoSelf(children + [next]) == (S.AnyIntoSelf(children) || next.intoSelf)
  {
    var extended := children + [next];
    var pieces := seq(|extended|, i requires 0 <= i < |extended| => extended[i].parts);
    assert pieces[..|pieces| - 1] == seq(|children|, i requires 0 <= i < |children| => children[i].parts);
    assert extended[|children|] == next;
    assert forall i | 0 <= i < |children| :: extended[i] == children[i];
  }

  // The copies of the entries are all that the relation reads of the copy of the directory.
  lemma SameEntries(
    context: S.Observed, settings: S.Settings, raw: CpCmdRaw, job: S.Job, source: FileStatus, vacant: bool,
    covered: bool, fs: FileSystem, memory: S.Memory, first: S.Visit, second: S.Visit, gathered: S.Gathered)
    requires first.children == second.children
    requires S.Entries(context, settings, raw, job, source, vacant, covered, fs, memory, first, gathered)
    ensures S.Entries(context, settings, raw, job, source, vacant, covered, fs, memory, second, gathered)
  {
    hide *;
    reveal S.Entries;
    if !S.Crosses(raw, job, source) {
      var listed: seq<S.Entry>, openable: bool, err: int, closeErr: int :|
        S.Listed(context, fs, job.src, listed, openable, err, closeErr) &&
        var failure := if closeErr != 0 then closeErr else err;
        if failure != 0 then
          first.children == [] &&
          gathered == S.Gathered(fs, memory, [Diag(S.Failure("cp: cannot access", job.src, failure))], false, false)
        else
          exists names: seq<S.Entry> ::
            S.InodeOrder(listed, names) &&
            S.Traversed(context, settings, raw, job, source, names, vacant, covered, fs, memory, first) &&
            var children := first.children;
            gathered == S.Gathered(if children == [] then fs else children[|children| - 1].after,
                                   if children == [] then memory else children[|children| - 1].memory,
                                   S.ChildParts(children), S.AllSucceeded(children), S.AnyIntoSelf(children));
      if err == 0 && closeErr == 0 {
        var names: seq<S.Entry> :|
          S.InodeOrder(listed, names) &&
          S.Traversed(context, settings, raw, job, source, names, vacant, covered, fs, memory, first);
        SameTraversed(context, settings, raw, job, source, names, vacant, covered, fs, memory, first, second);
      }
    }
  }

  lemma SameTraversed(
    context: S.Observed, settings: S.Settings, raw: CpCmdRaw, job: S.Job, source: FileStatus, names: seq<S.Entry>,
    vacant: bool, covered: bool, fs: FileSystem, memory: S.Memory, first: S.Visit, second: S.Visit)
    requires first.children == second.children
    requires S.Traversed(context, settings, raw, job, source, names, vacant, covered, fs, memory, first)
    ensures S.Traversed(context, settings, raw, job, source, names, vacant, covered, fs, memory, second)
  {
    hide *;
    reveal S.Traversed;
  }

  lemma NoSteps()
    ensures S.StepParts([]) == [] && S.StepProtections([]) == []
  {
  }

  lemma ExtendSteps(steps: seq<S.ParentStep>, next: S.ParentStep)
    ensures S.StepParts(steps + [next]) == S.StepParts(steps) + next.parts
    ensures S.StepProtections(steps + [next]) == S.StepProtections(steps) + next.protection
  {
    var extended := steps + [next];
    var parts := seq(|extended|, i requires 0 <= i < |extended| => extended[i].parts);
    assert parts[..|parts| - 1] == seq(|steps|, i requires 0 <= i < |steps| => steps[i].parts);
    var protections := seq(|extended|, i requires 0 <= i < |extended| => extended[i].protection);
    assert protections[..|protections| - 1] == seq(|steps|, i requires 0 <= i < |steps| => steps[i].protection);
  }

  lemma NoOperands()
    ensures S.OperandParts([]) == [] && S.AllOperandsCopied([])
  {
  }

  lemma ExtendOperands(operands: seq<S.Operand>, next: S.Operand)
    ensures S.OperandParts(operands + [next]) == S.OperandParts(operands) + next.parts
    ensures S.AllOperandsCopied(operands + [next]) == (S.AllOperandsCopied(operands) && next.ok)
  {
    var extended := operands + [next];
    assert extended[|operands|] == next;
    assert forall i | 0 <= i < |operands| :: extended[i] == operands[i];
    var pieces := seq(|extended|, i requires 0 <= i < |extended| => extended[i].parts);
    assert pieces[..|pieces| - 1] == seq(|operands|, i requires 0 <= i < |operands| => operands[i].parts);
  }

  twostate lemma ReportImpliesSpec(raw: CpCmdRaw, io: BenchIO.IO, report: Report, exit: int)
    requires S.PreparedSpec(raw, io, report) && Emitted(io, report, S.OnWriteError, exit)
    ensures S.Spec(raw, io, exit)
  {
  }

  // ----- The loops of the Core -----

  lemma ExtendCopied(
    context: S.Observed, settings: S.Settings, raw: CpCmdRaw, job: S.Job, source: FileStatus, names: seq<S.Entry>,
    vacant: bool, covered: bool, fs: FileSystem, memory: S.Memory, children: seq<S.Visit>, next: S.Visit)
    requires |children| < |names|
    requires forall i: nat | i < |children| ::
               S.EntryCopied(context, settings, raw, job, source, names, vacant, covered, fs, memory, children, i)
    requires S.Copied(context, settings, raw, S.Child(job, source, names[|children|].name, vacant, covered),
                      if children == [] then fs else children[|children| - 1].after,
                      if children == [] then memory else children[|children| - 1].memory, next)
    ensures forall i: nat | i < |children + [next]| ::
              S.EntryCopied(context, settings, raw, job, source, names, vacant, covered, fs, memory,
                            children + [next], i)
  {
    hide *;
    var extended := children + [next];
    forall i: nat | i < |extended|
      ensures S.EntryCopied(context, settings, raw, job, source, names, vacant, covered, fs, memory, extended, i)
    {
      reveal S.EntryCopied;
      assert i > 0 ==> extended[i - 1] == children[i - 1];
      if i < |children| {
        assert extended[i] == children[i];
        assert S.EntryCopied(context, settings, raw, job, source, names, vacant, covered, fs, memory, children, i);
      } else {
        assert extended[i] == next;
      }
    }
  }

  lemma ExtendMade(
    context: S.Observed, settings: S.Settings, raw: CpCmdRaw, directory: string, names: seq<string>,
    fs: FileSystem, newParent: bool, steps: seq<S.ParentStep>, next: S.ParentStep)
    requires |steps| < |names|
    requires forall i: nat | i < |steps| ::
               S.ParentStepMade(context, settings, raw, directory, names, fs, newParent, steps, i)
    requires S.ParentMade(context, settings, raw, directory, names[|steps|],
                          if steps == [] then fs else steps[|steps| - 1].after,
                          if steps == [] then newParent else steps[|steps| - 1].newParent, next)
    ensures forall i: nat | i < |steps + [next]| ::
              S.ParentStepMade(context, settings, raw, directory, names, fs, newParent, steps + [next], i)
  {
    hide *;
    var extended := steps + [next];
    forall i: nat | i < |extended|
      ensures S.ParentStepMade(context, settings, raw, directory, names, fs, newParent, extended, i)
    {
      reveal S.ParentStepMade;
      assert i > 0 ==> extended[i - 1] == steps[i - 1];
      if i < |steps| {
        assert extended[i] == steps[i];
        assert S.ParentStepMade(context, settings, raw, directory, names, fs, newParent, steps, i);
      } else {
        assert extended[i] == next;
      }
    }
  }

  lemma ExtendOperandsEach(
    context: S.Observed, settings: S.Settings, raw: CpCmdRaw, directory: string, sources: seq<string>,
    fs: FileSystem, operands: seq<S.Operand>, next: S.Operand)
    requires |operands| < |sources|
    requires forall i: nat | i < |operands| ::
               S.OperandCopied(context, settings, raw, directory, sources, fs, operands, i)
    requires S.CopiedInto(context, settings, raw, directory, sources[|operands|],
                          if operands == [] then fs else operands[|operands| - 1].after,
                          if operands == [] then S.NoMemory else operands[|operands| - 1].memory,
                          |operands| > 0 && operands[|operands| - 1].newParent, next)
    ensures forall i: nat | i < |operands + [next]| ::
              S.OperandCopied(context, settings, raw, directory, sources, fs, operands + [next], i)
  {
    hide *;
    var extended := operands + [next];
    forall i: nat | i < |extended|
      ensures S.OperandCopied(context, settings, raw, directory, sources, fs, extended, i)
    {
      reveal S.OperandCopied;
      assert i > 0 ==> extended[i - 1] == operands[i - 1];
      if i < |operands| {
        assert extended[i] == operands[i];
        assert S.OperandCopied(context, settings, raw, directory, sources, fs, operands, i);
      } else {
        assert extended[i] == next;
      }
    }
  }
}
