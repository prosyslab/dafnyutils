include "../Spec/RealpathSpec.dfy"
include "../Proof/RealpathPathProof.dfy"

module RealpathCore {
  import BenchIO
  import BW = BenchWorld
  import C = IOContract
  import E = Errnos
  import R = Results
  import S = RealpathSchema
  import Spec = RealpathSpec
  import Utf8 = Utf8Semantics
  import CliTypes
  import PathProof = RealpathPathProof
  import opened Emission

  // The loop detection keeps at most 20 links in `warm` and the later ones in `seen`.
  predicate ValidHistory(history: Spec.History)
  {
    history.warm <= 20 && |history.seen| <= Spec.NativeRecordCapacity
  }

  predicate Extends(before: Spec.History, after: Spec.History)
  {
    before.warm <= after.warm && before.seen <= after.seen
  }

  lemma JoinSnoc(parts: seq<string>, name: string)
    ensures BW.JoinSegments(parts + [name]) ==
            (if parts == [] then name else BW.JoinSegments(parts) + "/" + name)
    decreases |parts|
  {
    if |parts| > 1 {
      JoinSnoc(parts[1..], name);
      assert (parts + [name])[1..] == parts[1..] + [name];
      assert (parts + [name])[0] == parts[0];
      reveal BW.JoinSegments();
      calc {
         BW.JoinSegments(parts + [name]);
      == parts[0] + "/" + BW.JoinSegments(parts[1..] + [name]);
      == parts[0] + "/" + (BW.JoinSegments(parts[1..]) + "/" + name);
      == BW.JoinSegments(parts) + "/" + name;
      }
    }
  }

  method BuildExpression(text: string, anchor: string) returns (expr: Spec.PathExpr)
    ensures Spec.Origin(expr) == anchor
    ensures BW.JoinSegments(Spec.Components(expr)) == text
    ensures forall name | name in Spec.Components(expr) :: '/' !in name
  {
    expr := Spec.Anchor(anchor);
    var start, i := 0, 0;
    while i < |text|
      invariant 0 <= start <= i <= |text|
      invariant Spec.Origin(expr) == anchor
      invariant forall name | name in Spec.Components(expr) :: '/' !in name
      invariant '/' !in text[start..i]
      invariant BW.JoinSegments(Spec.Components(expr)) +
                (if Spec.Components(expr) == [] then "" else "/") + text[start..i] == text[..i]
      decreases |text| - i
    {
      if text[i] == '/' {
        ghost var previous := Spec.Components(expr);
        JoinSnoc(previous, text[start..i]);
        expr := Spec.Child(expr, text[start..i]);
        start := i + 1;
      }
      i := i + 1;
    }
    JoinSnoc(Spec.Components(expr), text[start..]);
    expr := Spec.Child(expr, text[start..]);
  }

  method ParsePath(path: string, cwd: string) returns (expr: Spec.PathExpr)
    ensures Spec.Syntax(path, cwd, expr)
  {
    expr := BuildExpression(if BW.IsAbsolutePath(path) then path[1..] else path,
                            if BW.IsAbsolutePath(path) then "/" else cwd);
  }

  method Parent(path: string) returns (parent: string)
    ensures Spec.ParentPath(path, parent)
  {
    var i := |path|;
    while i > 0 && path[i - 1] != '/'
      invariant 0 <= i <= |path|
      invariant forall j: nat | i <= j < |path| :: path[j] != '/'
      decreases i
    {
      i := i - 1;
    }
    if i <= 1 { parent := "/"; }
    else { parent := path[..i - 1]; }
    if i == 0 {
      assert '/' !in path;
    } else {
      assert exists cut: nat ::
          cut < |path| && path[cut] == '/' &&
          (forall j: nat | cut < j < |path| :: path[j] != '/') &&
          parent == (if cut == 0 then "/" else path[..cut]);
    }
  }

  // The first segment of `suffix` that is not a dot decides whether it needs a directory.
  lemma FirstNamed(suffix: string, dots: nat)
    requires |suffix| > 0 && suffix[0] == '/'
    requires dots < |BW.SplitSegments(suffix, 0, 0)| && BW.SplitSegments(suffix, 0, 0)[dots] != "."
    requires forall j: nat | j < dots :: BW.SplitSegments(suffix, 0, 0)[j] == "."
    ensures Spec.DirectorySuffix(suffix) == (BW.SplitSegments(suffix, 0, 0)[dots] == "..")
  {
    var parts := BW.SplitSegments(suffix, 0, 0);
    if parts[dots] != ".." {
      forall i: nat | i < |parts| && parts[i] == ".."
        ensures !(forall j: nat | j < i :: parts[j] == ".")
      {
        assert dots < i;
      }
    }
  }

  // The suffix that follows a component is `full[at..]`. A slice copies the rest of the path, so these
  // methods read the path by index.
  method NeedsDirectory(full: string, at: nat) returns (needed: bool)
    requires at <= |full|
    ensures needed == Spec.DirectorySuffix(full[at..])
  {
    ghost var suffix := full[at..];
    var length := |full| - at;
    if length == 0 || full[at] != '/' { return false; }
    // Segments are split off only up to the first name: a suffix can hold the rest of a long path.
    ghost var parts := BW.SplitSegments(suffix, 0, 0);
    ghost var dots: nat := 0;
    var i, start := 0, 0;
    while i < length
      invariant 0 <= start <= i <= length
      invariant dots <= |parts| && parts[dots..] == BW.SplitSegments(suffix, i, start)
      invariant forall j: nat | j < dots :: parts[j] == "."
      decreases length - i
    {
      assert suffix[i] == full[at + i];
      if full[at + i] == '/' {
        if start < i {
          var part := full[at + start..at + i];
          assert suffix[start..i] == part;
          assert parts[dots..] == [part] + BW.SplitSegments(suffix, i + 1, i + 1);
          assert parts[dots] == part;
          if part != "." {
            FirstNamed(suffix, dots);
            return part == "..";
          }
          assert parts[dots + 1..] == BW.SplitSegments(suffix, i + 1, i + 1);
          dots := dots + 1;
        }
        start := i + 1;
      }
      i := i + 1;
    }
    if start < length {
      var last := full[at + start..];
      assert i == |suffix| && suffix[start..i] == last;
      assert parts[dots..] == [last];
      assert parts[dots] == last;
      if last != "." {
        FirstNamed(suffix, dots);
        return last == "..";
      }
    }
    assert forall j: nat | j < |parts| :: parts[j] == ".";
    needed := true;
  }

  method OnlySlashes(full: string, at: nat) returns (only: bool)
    requires at <= |full|
    ensures only == Spec.Slashes(full[at..])
  {
    var i := at;
    while i < |full| && full[i] == '/'
      invariant at <= i <= |full|
      invariant forall j: nat | at <= j < i :: full[j] == '/'
    {
      i := i + 1;
    }
    only := i == |full|;
    ghost var suffix := full[at..];
    if only {
      forall c | c in suffix
        ensures c == '/'
      {
        var j :| 0 <= j < |suffix| && suffix[j] == c;
        assert suffix[j] == full[at + j];
      }
    } else {
      assert suffix[i - at] == full[i] && suffix[i - at] in suffix;
    }
  }

  method ObserveStatus(io: BenchIO.IO, path: string) returns (status: Spec.Status)
    ensures Spec.StatusObservation(io.fs(), io.trustedNativeFailures(), path, status)
  {
    var result := io.IsDirectory(path, true);
    status := Spec.ObservedStatus(result.Ok?, C.ResultValue(result, false), C.ResultErrno(result));
  }

  // The components of a path that are still to be interpreted, each with the text that follows it.
  datatype Pending = Done | Next(expr: Spec.PathExpr, ghost suffix: string, length: nat, rest: Pending)

  // `pending` leads from `parent`, which is followed by `parentSuffix`, down to `expr`.
  ghost predicate Leads(pending: Pending, parent: Spec.PathExpr, parentSuffix: string,
                        expr: Spec.PathExpr, suffix: string)
    decreases pending
  {
    match pending
    case Done => parent == expr && parentSuffix == suffix
    case Next(child, rest, _, next) =>
      child.Child? && child.parent == parent && parentSuffix == "/" + child.name + rest &&
      Leads(next, child, rest, expr, suffix)
  }

  // Every suffix in `pending` is the end of `full` that its length gives.
  ghost predicate Placed(pending: Pending, full: string)
    decreases pending
  {
    match pending
    case Done => true
    case Next(_, suffix, length, next) =>
      length <= |full| && full[|full| - length..] == suffix && Placed(next, full)
  }

  lemma PlacedLonger(pending: Pending, full: string, head: string)
    requires Placed(pending, full)
    ensures Placed(pending, head + full)
    decreases pending
  {
    if pending.Next? {
      assert (head + full)[|head + full| - pending.length..] == full[|full| - pending.length..];
      PlacedLonger(pending.rest, full, head);
    }
  }

  // The interpreters walk a path with loops: it can have more components than the stack takes frames.
  // `full` is the text that follows the anchor. The suffix of each component is an end of it, so that
  // no suffix is built as a text of its own.
  method Unwind(expr: Spec.PathExpr, suffix: string)
    returns (anchor: Spec.PathExpr, full: string, pending: Pending)
    ensures anchor.Anchor? && Leads(pending, anchor, full, expr, suffix) && Placed(pending, full)
  {
    anchor, full, pending := expr, suffix, Done;
    while anchor.Child?
      invariant Leads(pending, anchor, full, expr, suffix) && Placed(pending, full)
      decreases anchor
    {
      var head := "/" + anchor.name;
      PlacedLonger(pending, full, head);
      assert (head + full)[|head + full| - |full|..] == full;
      pending := Next(anchor, full, |full|, pending);
      full := head + full;
      anchor := anchor.parent;
    }
  }

  method InterpretStrip(expr: Spec.PathExpr, existence: S.Existence,
                        suffix: string, io: BenchIO.IO)
    returns (result: Spec.PathResult, ghost proof: Spec.MeaningProof)
    ensures Spec.Meaning(io.fs(), io.trustedNativeFailures(), existence,
                         expr, suffix, result, proof)
  {
    hide *;
    var anchor, full, pending := Unwind(expr, suffix);
    PathProof.Directory(io.fs(), io.trustedNativeFailures(), existence, anchor.directory, full);
    result, proof := Spec.Ok(anchor.directory), Spec.DirectoryMeaning;
    ghost var done, text := anchor, full;
    while pending.Next?
      invariant Leads(pending, done, text, expr, suffix) && Placed(pending, full)
      invariant Spec.Meaning(io.fs(), io.trustedNativeFailures(), existence, done, text, result, proof)
      decreases pending
    {
      reveal Leads(), Placed();
      var current := pending.expr;
      ghost var rest := pending.suffix;
      var at := |full| - pending.length;
      assert full[at..] == rest;
      assert current.Child? && current.parent == done && text == "/" + current.name + rest;
      assert Leads(pending.rest, current, rest, expr, suffix) && Placed(pending.rest, full);
      var parent := result;
      ghost var prior := proof;
      ghost var rule := Spec.SameDirectory;
      if !parent.Ok? {
        rule := Spec.InheritedFailure;
        PathProof.Failure(io.fs(), io.trustedNativeFailures(), existence, parent, current.name, rest);
      } else if current.name == "" || current.name == "." {
        PathProof.Same(io.fs(), io.trustedNativeFailures(), existence, parent, current.name, rest);
      } else if current.name == ".." {
        var value := Parent(parent.v);
        result := Spec.Ok(value);
        rule := Spec.ParentDirectory;
        PathProof.Up(io.fs(), io.trustedNativeFailures(), existence, parent.v, current.name, rest, value);
      } else {
        var status;
        result, status := Ordinary(parent.v, current.name, existence, full, at, io);
        rule := Spec.Ordinary(status);
        PathProof.Name(io.fs(), io.trustedNativeFailures(), existence,
                       parent.v, current.name, rest, result, status);
      }
      PathProof.Child(io.fs(), io.trustedNativeFailures(), existence, current.parent,
                      current.name, rest, parent, result, prior, rule);
      proof := Spec.ChildMeaning(prior, parent, rule);
      done, text, pending := current, rest, pending.rest;
    }
    reveal Leads();
  }

  method Ordinary(parent: string, name: string, existence: S.Existence,
                  full: string, at: nat, io: BenchIO.IO)
    returns (result: Spec.PathResult, status: Spec.Status)
    requires at <= |full|
    ensures Spec.OrdinaryMeaning(io.fs(), io.trustedNativeFailures(), existence,
                                 parent, name, full[at..], result, status)
  {
    ghost var suffix := full[at..];
    assert suffix == "" <==> at == |full|;
    var path := Spec.ChildPath(parent, name);
    // Missing components need no directory, so -m does not look at the rest of the path.
    var needsDirectory := false;
    if existence != S.Missing { needsDirectory := NeedsDirectory(full, at); }
    status := Spec.NoStatus;
    if existence != S.Missing && (needsDirectory || at == |full|) {
      status := ObserveStatus(io, if needsDirectory then path + "/" else path);
    }
    var error := 0;
    if existence != S.Missing {
      if needsDirectory {
        var missingLast := false;
        if !status.ok && existence == S.AllButLast && status.err == E.ENOENT {
          missingLast := OnlySlashes(full, at);
        }
        if !status.ok && !missingLast {
          error := status.err;
        }
      } else if at == |full| && !status.ok &&
                !(existence == S.AllButLast && status.err == E.ENOENT) {
        error := status.err;
      }
    }
    result := if error == 0 then Spec.Ok(path) else Spec.Err(error);
  }

  ghost function Depth(expr: Spec.PathExpr): nat
    decreases expr
  {
    match expr
    case Anchor(_) => 0
    case Child(parent, _) => Depth(parent) + 1
  }

  method InterpretPhysical(expr: Spec.PathExpr, existence: S.Existence,
                           suffix: string, before: Spec.History, io: BenchIO.IO)
    returns (result: Spec.PathResult, after: Spec.History, ghost proof: Spec.PhysicalProof)
    requires ValidHistory(before)
    modifies io.statusObservationsRegion
    ensures ValidHistory(after) && Extends(before, after)
    ensures old(io.statusCursor()) <= io.statusCursor()
    ensures Spec.PhysicalMeaning(io.fs(), io.trustedNativeFailures(), io.statusObservations(),
                                 old(io.statusCursor()), io.statusCursor(), existence, expr, suffix, before, after, result, proof)
    decreases 20 - before.warm, Spec.NativeRecordCapacity - |before.seen|, Depth(expr), 1
  {
    hide *;
    reveal ValidHistory(), Extends();
    ghost var first := io.statusCursor();
    var anchor, full, pending := Unwind(expr, suffix);
    PathProof.PhysicalDirectory(io.fs(), io.trustedNativeFailures(), io.statusObservations(),
                                first, existence, anchor.directory, full, before);
    result, after, proof := Spec.Ok(anchor.directory), before, Spec.PhysicalDirectory;
    ghost var done, text := anchor, full;
    while pending.Next?
      invariant Leads(pending, done, text, expr, suffix) && Placed(pending, full)
      invariant ValidHistory(after) && Extends(before, after)
      invariant first == old(io.statusCursor()) <= io.statusCursor()
      invariant Spec.PhysicalMeaning(io.fs(), io.trustedNativeFailures(), io.statusObservations(),
                                     first, io.statusCursor(), existence, done, text, before, after, result, proof)
      decreases pending
    {
      reveal Leads(), Placed();
      var current := pending.expr;
      ghost var rest := pending.suffix;
      var at := |full| - pending.length;
      assert full[at..] == rest;
      assert current.Child? && current.parent == done && text == "/" + current.name + rest;
      assert Leads(pending.rest, current, rest, expr, suffix) && Placed(pending.rest, full);
      var parent, parentHistory := result, after;
      ghost var prior := proof;
      ghost var middle := io.statusCursor();
      PathProof.SetCardinality(before.seen, parentHistory.seen);
      ghost var rule;
      result, after, rule := PhysicalComponent(parent, current.name, existence, full, at,
                                               parentHistory, Depth(expr), io);
      PathProof.PhysicalChild(io.fs(), io.trustedNativeFailures(), io.statusObservations(),
                              first, middle, io.statusCursor(), existence, current.parent, current.name, rest,
                              before, parentHistory, after, parent, result, prior, rule);
      proof := Spec.PhysicalChild(prior, parent, parentHistory, middle, rule);
      done, text, pending := current, rest, pending.rest;
    }
    reveal Leads();
  }

  method PhysicalComponent(parent: Spec.PathResult, name: string, existence: S.Existence,
                           full: string, at: nat, before: Spec.History, ghost depth: nat, io: BenchIO.IO)
    returns (result: Spec.PathResult, after: Spec.History, ghost rule: Spec.PhysicalRule)
    requires at <= |full| && ValidHistory(before)
    modifies io.statusObservationsRegion
    ensures ValidHistory(after) && Extends(before, after)
    ensures old(io.statusCursor()) <= io.statusCursor()
    ensures Spec.PhysicalComponent(io.fs(), io.trustedNativeFailures(), io.statusObservations(),
                                   old(io.statusCursor()), io.statusCursor(), existence, parent, name, full[at..], before,
                                   after, result, rule)
    decreases 20 - before.warm, Spec.NativeRecordCapacity - |before.seen|, depth, 0
  {
    hide *;
    reveal Spec.PhysicalComponent(), ValidHistory(), Extends();
    ghost var first := io.statusCursor();
    ghost var suffix := full[at..];
    after := before;
    if !parent.Ok? { return parent, after, Spec.PhysicalFailure; }
    if name == "" || name == "." { return parent, after, Spec.PhysicalSame; }
    if name == ".." {
      var value := Parent(parent.v);
      return Spec.Ok(value), after, Spec.PhysicalParent;
    }
    var path := Spec.ChildPath(parent.v, name);
    var read := io.ReadLink(path);
    if read.Err? {
      var status := Spec.NoStatus;
      var needsDirectory := false;
      if existence != S.Missing { needsDirectory := NeedsDirectory(full, at); }
      if needsDirectory { status := ObserveStatus(io, path + "/"); }
      var error := 0;
      if existence != S.Missing {
        // Only a missing name asks whether slashes alone follow it.
        var onlySlashes := OnlySlashes(full, at);
        if needsDirectory {
          if !status.ok && !(existence == S.AllButLast && status.err == E.ENOENT && onlySlashes) {
            error := status.err;
          }
        } else {
          error := C.ResultErrno(read);
          if error == E.EINVAL ||
             (existence == S.AllButLast && error == E.ENOENT && onlySlashes) { error := 0; }
        }
      }
      result := if error == 0 then Spec.Ok(path) else Spec.Err(error);
      reveal Spec.PhysicalOrdinaryMeaning(), Spec.EntryStatus();
      assert error == (if result.Err? then result.e else 0);
      assert Spec.EntryStatus(io.fs(), io.trustedNativeFailures(), path, suffix, status);
      assert Spec.PhysicalOrdinaryMeaning(io.fs(), io.trustedNativeFailures(), existence,
                                          parent.v, name, suffix, result, read, status);
      return result, after, Spec.PhysicalOrdinary(read, status);
    }
    var status := Spec.NoParentStatus;
    if before.warm == 20 {
      var observed := io.GetFileStatus(Spec.ChildPath(parent.v, ""), true);
      status := Spec.ParentStatus(observed);
    }
    ghost var middle := io.statusCursor();
    assert Spec.ParentQuery(io.fs(), io.trustedNativeFailures(), io.statusObservations(),
                            first, middle, parent.v, before, status) by { reveal Spec.ParentQuery(); }
    if status.ParentStatus? && status.result.Err? {
      return Spec.Err(C.ResultErrno(status.result)), after, Spec.PhysicalParentFailure(read.v, status);
    }
    // The rest of the path is copied for a link only, as GNU copies it.
    var rest := full[at..];
    var key := Spec.ParentKey(status, name + rest);
    reveal Spec.Repeated(), Spec.Full();
    if Spec.Repeated(before, key) {
      result := if existence == S.Missing then Spec.Ok(path) else Spec.Err(E.ELOOP);
      return result, after, Spec.PhysicalRepeat(read.v, status);
    }
    if Spec.Full(before) { return Spec.MemoryFatal, after, Spec.PhysicalMemory(read.v, status); }
    var next := Spec.Added(before, key);
    reveal Spec.Added();
    assert ValidHistory(next) && Extends(before, next);
    var expr := ParsePath(read.v, parent.v);
    ghost var proof;
    result, after, proof := InterpretPhysical(expr, existence, rest, next, io);
    rule := Spec.PhysicalFollow(read.v, status, expr, proof);
  }

  method PhysicalCanonicalize(existence: S.Existence, cwd: string, path: string, io: BenchIO.IO)
    returns (result: Spec.PathResult)
    modifies io.statusObservationsRegion
    ensures Spec.PhysicalCanonicalizes(io.fs(), io.trustedNativeFailures(), io.statusObservations(),
                                       old(io.statusCursor()), io.statusCursor(), existence, cwd, path, result)
  {
    hide *;
    var expr := ParsePath(path, cwd);
    ghost var first := io.statusCursor();
    var after;
    ghost var proof;
    assert ValidHistory(Spec.History(0, {})) by { reveal ValidHistory(); }
    result, after, proof := InterpretPhysical(expr, existence, "", Spec.History(0, {}), io);
    reveal Spec.PhysicalCanonicalizes();
  }

  method Canonicalize(raw: S.RealpathCmdRaw, cwd: BW.IOResult<string>,
                                                              path: string, io: BenchIO.IO) returns (result: Spec.PathResult)
    modifies io.statusObservationsRegion
    ensures Spec.Canonicalizes(io.fs(), io.trustedNativeFailures(), io.statusObservations(),
                               old(io.statusCursor()), io.statusCursor(), raw, cwd, path, result)
  {
    hide *;
    reveal Spec.Canonicalizes();
    if path == "" { return Spec.Err(E.ENOENT); }
    if !BW.IsAbsolutePath(path) && cwd.Err? {
      return if C.ResultErrno(cwd) == E.ENOMEM then Spec.MemoryFatal else Spec.Err(C.ResultErrno(cwd));
    }
    if Spec.LinkMode(raw) == S.Physical {
      result := PhysicalCanonicalize(Spec.Required(raw), if cwd.Ok? then cwd.v else "/", path, io);
      return;
    }
    var expr := ParsePath(path, if cwd.Ok? then cwd.v else "/");
    ghost var proof;
    var prior;
    prior, proof := InterpretStrip(expr, Spec.Required(raw), "", io);
    if Spec.LinkMode(raw) == S.Strip || !prior.Ok? { result := prior; }
    else { result := PhysicalCanonicalize(Spec.Required(raw), "/", prior.v, io); }
  }

  // BW.SplitSegments and BW.JoinSegments recurse once for each character or name, and JoinSegments copies
  // the rest of the names at each step. These loops give the same results.
  method Segments(path: string) returns (parts: seq<string>)
    ensures parts == BW.SplitSegments(path, 0, 0)
  {
    parts := [];
    var start := 0;
    for i := 0 to |path|
      invariant 0 <= start <= i
      invariant parts + BW.SplitSegments(path, i, start) == BW.SplitSegments(path, 0, 0)
    {
      if path[i] == '/' {
        ghost var head := if i == start then [] else [path[start..i]];
        assert BW.SplitSegments(path, i, start) == head + BW.SplitSegments(path, i + 1, i + 1);
        if start < i { parts := parts + [path[start..i]]; }
        start := i + 1;
      }
    }
    if start < |path| {
      assert path[start..|path|] == path[start..];
      parts := parts + [path[start..]];
    }
  }

  method Join(parts: seq<string>) returns (joined: string)
    ensures joined == BW.JoinSegments(parts)
  {
    if parts == [] { return ""; }
    joined := parts[|parts| - 1];
    assert parts[|parts| - 1..] == [joined];
    for i := |parts| - 1 downto 0
      invariant joined == BW.JoinSegments(parts[i..])
    {
      assert parts[i..][1..] == parts[i + 1..];
      joined := parts[i] + "/" + joined;
    }
    assert parts[0..] == parts;
  }

  method Relative(from: string, target: string) returns (value: string)
    ensures Spec.RelativePath(from, target, value)
  {
    var left := Segments(from);
    var right := Segments(target);
    var common := 0;
    while common < |left| && common < |right| && left[common] == right[common]
      invariant 0 <= common <= |left| && common <= |right|
      invariant left[..common] == right[..common]
      decreases |left| - common
    { common := common + 1; }
    var components := seq(|left| - common, i => "..") + right[common..];
    value := ".";
    if components != [] { value := Join(components); }
    assert Spec.LongestCommonPrefix(left, right, common);
  }

  method PrepareDirectory(raw: S.RealpathCmdRaw, cwd: BW.IOResult<string>, operand: string,
                                                                  io: BenchIO.IO) returns (result: Spec.DirectoryResult, ghost evidence: Spec.DirectoryEvidence)
    modifies io.statusObservationsRegion
    ensures Spec.DirectoryPreparation(io.fs(), io.trustedNativeFailures(), io.statusObservations(),
                                      old(io.statusCursor()), io.statusCursor(), raw, cwd, operand, evidence) && evidence.result == result
  {
    var canonical := Canonicalize(raw, cwd, operand, io);
    var status := Spec.NoStatus;
    if canonical.MemoryFatal? { result := Spec.DirectoryMemory; }
    else if canonical.Err? { result := Spec.DirectoryFailure(operand, canonical.e, false); }
    else if Spec.Required(raw) != S.Existing { result := Spec.DirectoryReady(canonical.v); }
    else {
      status := ObserveStatus(io, canonical.v);
      if !status.ok { result := Spec.DirectoryFailure(canonical.v, status.err, true); }
      else if !status.directory { result := Spec.DirectoryFailure(operand, E.ENOTDIR, false); }
      else { result := Spec.DirectoryReady(canonical.v); }
    }
    evidence := Spec.DirectoryEvidence(canonical, status, result);
  }

  method PrepareRelative(raw: S.RealpathCmdRaw, cwd: BW.IOResult<string>, io: BenchIO.IO)
    returns (setup: Spec.Setup, ghost evidence: Spec.RelativeEvidence)
    modifies io.statusObservationsRegion
    ensures Spec.RelativeSetup(io.fs(), io.trustedNativeFailures(), io.statusObservations(),
                               old(io.statusCursor()), io.statusCursor(), raw, cwd, setup, evidence)
  {
    hide *;
    reveal Spec.RelativeSetup(), Spec.ToOperand(), Spec.SetupFailure();
    ghost var empty := Spec.DirectoryEvidence(Spec.Ok("/"), Spec.NoStatus, Spec.DirectoryReady("/"));
    evidence := Spec.RelativeEvidence(empty, empty, io.statusCursor());
    var requested := Spec.ToOperand(raw);
    if requested.None? { return Spec.RelativeReady(CliTypes.None, CliTypes.None), evidence; }
    var relativeTo, toEvidence := PrepareDirectory(raw, cwd, requested.value, io);
    evidence := Spec.RelativeEvidence(toEvidence, empty, io.statusCursor());
    if !relativeTo.DirectoryReady? { return Spec.SetupFailure(relativeTo), evidence; }
    if raw.relativeBase.None? {
      return Spec.RelativeReady(CliTypes.Some(relativeTo.path), CliTypes.None), evidence;
    }
    if raw.relativeTo.None? {
      return Spec.RelativeReady(CliTypes.Some(relativeTo.path), CliTypes.Some(relativeTo.path)), evidence;
    }
    ghost var cursor := io.statusCursor();
    var relativeBase, baseEvidence := PrepareDirectory(raw, cwd, raw.relativeBase.value, io);
    evidence := Spec.RelativeEvidence(toEvidence, baseEvidence, cursor);
    if !relativeBase.DirectoryReady? { return Spec.SetupFailure(relativeBase), evidence; }
    setup := if Spec.PathPrefix(relativeBase.path, relativeTo.path) then
      Spec.RelativeReady(CliTypes.Some(relativeTo.path), CliTypes.Some(relativeBase.path))
    else Spec.RelativeReady(CliTypes.None, CliTypes.None);
  }

  method Render(setup: Spec.Setup, path: string) returns (value: string)
    requires setup.RelativeReady?
    ensures Spec.OutputPath(setup, path, value)
  {
    if setup.relativeTo.Some? &&
       (setup.relativeBase.None? || Spec.PathPrefix(setup.relativeBase.value, path)) {
      value := Relative(setup.relativeTo.value, path);
    } else { value := path; }
  }

  method Operand(raw: S.RealpathCmdRaw, cwd: BW.IOResult<string>, setup: Spec.Setup,
                                                         path: string, io: BenchIO.IO)
    returns (result: Spec.PathResult, part: Part)
    requires setup.RelativeReady?
    modifies io.statusObservationsRegion
    ensures Spec.OperandPart(io.fs(), io.trustedNativeFailures(), io.statusObservations(),
                             old(io.statusCursor()), io.statusCursor(), raw, cwd, setup, path, result, part)
  {
    hide *;
    reveal Spec.OperandPart(), C.GetCLocaleErrnoTextSpec();
    result := Canonicalize(raw, cwd, path, io);
    match result {
      case MemoryFatal =>
        part := Diag(Spec.MemoryText());
      case Err(e) =>
        part := Diag([]);
        if !raw.quiet {
          var reason := io.GetCLocaleErrnoText(e);
          part := Diag(Spec.PathErrorText(path, reason));
        }
      case Ok(resolved) =>
        var value := Render(setup, resolved);
        part := Out(Utf8.Encode(value) + Spec.Delimiter(raw));
    }
  }

  method Operands(raw: S.RealpathCmdRaw, cwd: BW.IOResult<string>, setup: Spec.Setup, io: BenchIO.IO)
    returns (report: Report)
    requires setup.RelativeReady?
    modifies io.statusObservationsRegion
    ensures Spec.Operands(io.fs(), io.trustedNativeFailures(), io.statusObservations(),
                          old(io.statusCursor()), io.statusCursor(), raw, cwd, setup, report)
  {
    hide *;
    ghost var first := io.statusCursor();
    ghost var results: seq<Spec.PathResult> := [];
    ghost var cursors: seq<nat> := [first];
    var parts: seq<Part> := [];
    var exit := 0;
    var i := 0;
    var fatal := false;
    while i < |raw.operands| && !fatal
      invariant 0 <= i <= |raw.operands|
      invariant |results| == i && |parts| == i
      invariant |cursors| == i + 1 && cursors[0] == first && cursors[i] == io.statusCursor()
      invariant forall j: nat | j < i ::
                  Spec.OperandPart(io.fs(), io.trustedNativeFailures(), io.statusObservations(), cursors[j],
                                   cursors[j + 1], raw, cwd, setup, raw.operands[j], results[j], parts[j])
      invariant forall j: nat | j + 1 < i :: !results[j].MemoryFatal?
      invariant fatal <==> i > 0 && results[i - 1].MemoryFatal?
      invariant exit == (if forall j: nat | j < i :: results[j].Ok? then 0 else 1)
      decreases |raw.operands| - i
    {
      var result, part := Operand(raw, cwd, setup, raw.operands[i], io);
      assert forall j: nat | j < i :: (results + [result])[j] == results[j];
      assert (results + [result])[i] == result;
      parts, results := parts + [part], results + [result];
      cursors := cursors + [io.statusCursor()];
      if !result.Ok? {
        exit := 1;
      }
      fatal := result.MemoryFatal?;
      i := i + 1;
    }
    report := Report(parts, exit);
    reveal Spec.Operands();
  }

  method Prepare(raw: S.RealpathCmdRaw, io: BenchIO.IO) returns (report: Report)
    modifies io.directoryStateRegion, io.statusObservationsRegion
    ensures Spec.PreparedSpec(raw, io, report)
  {
    hide *;
    reveal Spec.PreparedSpec(), Printed(), Rejected(), C.GetCLocaleErrnoTextSpec();
    if !raw.mode.ModeRun? {
      return Printed(if raw.mode.ModeHelp? then Spec.HelpText() else Spec.VersionText(), 0);
    }
    if raw.operands == [] {
      return Rejected(Spec.MissingOperandText(), 1);
    }
    var cwd := io.GetCwd();
    assert Spec.CwdObservation(io, cwd) by { reveal Spec.CwdObservation(); }
    var setup, evidence := PrepareRelative(raw, cwd, io);
    if setup.RelativeMemory? {
      report := Rejected(Spec.MemoryText(), 1);
    } else if setup.RelativeFailure? {
      var reason := io.GetCLocaleErrnoText(setup.error);
      report := Rejected(Spec.SetupError(setup, reason), 1);
    } else {
      report := Operands(raw, cwd, setup, io);
    }
  }

  method Print(report: Report, io: BenchIO.IO) returns (exit: int)
    modifies io.stdoutRegion, io.stderrRegion
    ensures Emitted(io, report, Spec.OnWriteError, exit)
  {
    var output := Output(report.parts);
    var committed: nat, outErr := 0, 0;
    var reason := "";
    if output != [] {
      var result := io.WriteStdout(output);
      committed, outErr := C.WriteResultCommitted(result), C.ResultErrno(result);
      reason := io.GetCLocaleErrnoText(outErr);
    }
    var errors := ErrorOutput(report.parts, Spec.OnWriteError, committed, outErr, reason);
    var errCommitted: nat, errErr := 0, 0;
    if errors != [] {
      var result := io.WriteStderr(errors);
      errCommitted, errErr := C.WriteResultCommitted(result), C.ResultErrno(result);
    }
    exit := if outErr != 0 || errErr != 0 then Spec.OnWriteError.exit else report.exit;
    assert StdoutWritten(old(io.stdout()), io.trustedStreams(), io.stdout(), output, committed, outErr);
    assert StderrWritten(old(io.stderr()), io.trustedStreams(), io.stderr(),
                         ErrorOutput(report.parts, Spec.OnWriteError, committed, outErr,
                                     C.CLocaleErrnoTextResult(outErr)),
                         errCommitted, errErr);
  }

  method RunCore(raw: S.RealpathCmdRaw, io: BenchIO.IO) returns (exit: int, ghost report: Report)
    modifies io.directoryStateRegion, io.statusObservationsRegion, io.stdoutRegion, io.stderrRegion
    ensures Spec.PreparedSpec(raw, io, report) && Emitted(io, report, Spec.OnWriteError, exit)
  {
    var prepared := Prepare(raw, io);
    exit := Print(prepared, io);
    report := prepared;
  }
}
