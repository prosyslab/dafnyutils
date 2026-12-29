// The MODE of GNU chmod, after gnulib lib/modechange.c (mode_compile and mode_adjust).
//
// A string is a MODE iff some well-formed expression renders to it. The expression says how to
// change the permissions of a file. No parsing algorithm appears here.
module ChmodModeSpec {
  // ---------------------------------------------------------------------------
  // Abstract syntax
  // ---------------------------------------------------------------------------

  datatype Who = WhoU | WhoG | WhoO | WhoA
  datatype OpSym = OpAdd | OpRemove | OpSet
  datatype Perm = PermR | PermW | PermX | PermCondX | PermS | PermT
  datatype CopySrc = FromU | FromG | FromO

  type OctDigit = d: nat | d < 8

  // The right-hand side of one operator.
  datatype Rhs =
    | Perms(perms: seq<Perm>)        // [rwxXst]*, possibly empty
    | Copy(src: CopySrc)             // u | g | o: copy that class's current bits
    | Octal(digits: seq<OctDigit>)   // [0-7]+ after an operator

  datatype Action = Action(op: OpSym, rhs: Rhs)

  // [ugoa]* followed by one or more actions.
  datatype Clause = Clause(who: seq<Who>, actions: seq<Action>)

  datatype ModeExpr =
    | Absolute(digits: seq<OctDigit>)  // the whole string is an octal number
    | Symbolic(clauses: seq<Clause>)   // clauses separated by ','

  // ---------------------------------------------------------------------------
  // Well-formedness
  // ---------------------------------------------------------------------------

  const ALLM: nat := 4095 // 07777

  function OctalValue(ds: seq<OctDigit>): nat
    decreases |ds|
  {
    if |ds| == 0 then 0 else OctalValue(ds[..|ds| - 1]) * 8 + ds[|ds| - 1]
  }

  // An octal right-hand side needs an empty who list, a value of at most 07777,
  // and must end its clause (GNU requires ',' or the end right after the digits).
  predicate ActionWellFormed(who: seq<Who>, a: Action, isLast: bool)
  {
    match a.rhs
    case Octal(ds) => |ds| > 0 && OctalValue(ds) <= ALLM && |who| == 0 && isLast
    case _ => true
  }

  predicate ClauseWellFormed(c: Clause)
  {
    |c.actions| > 0 &&
    forall i :: 0 <= i < |c.actions| ==>
                  ActionWellFormed(c.who, c.actions[i], i == |c.actions| - 1)
  }

  predicate WellFormed(e: ModeExpr)
  {
    match e
    case Absolute(ds) => |ds| > 0 && OctalValue(ds) <= ALLM
    case Symbolic(cs) => |cs| > 0 && forall c :: c in cs ==> ClauseWellFormed(c)
  }

  // ---------------------------------------------------------------------------
  // Concrete syntax: Render
  // ---------------------------------------------------------------------------

  function WhoChar(w: Who): char
  {
    match w
    case WhoU => 'u'
    case WhoG => 'g'
    case WhoO => 'o'
    case WhoA => 'a'
  }

  function OpChar(o: OpSym): char
  {
    match o
    case OpAdd => '+'
    case OpRemove => '-'
    case OpSet => '='
  }

  function PermChar(p: Perm): char
  {
    match p
    case PermR => 'r'
    case PermW => 'w'
    case PermX => 'x'
    case PermCondX => 'X'
    case PermS => 's'
    case PermT => 't'
  }

  function SrcChar(s: CopySrc): char
  {
    match s
    case FromU => 'u'
    case FromG => 'g'
    case FromO => 'o'
  }

  function DigitChar(d: OctDigit): char
  {
    ('0' as int + d) as char
  }

  function RenderWho(ws: seq<Who>): string
    decreases |ws|
  {
    if |ws| == 0 then "" else [WhoChar(ws[0])] + RenderWho(ws[1..])
  }

  function RenderPerms(ps: seq<Perm>): string
    decreases |ps|
  {
    if |ps| == 0 then "" else [PermChar(ps[0])] + RenderPerms(ps[1..])
  }

  function RenderDigits(ds: seq<OctDigit>): string
    decreases |ds|
  {
    if |ds| == 0 then "" else [DigitChar(ds[0])] + RenderDigits(ds[1..])
  }

  function RenderRhs(r: Rhs): string
  {
    match r
    case Perms(ps) => RenderPerms(ps)
    case Copy(src) => [SrcChar(src)]
    case Octal(ds) => RenderDigits(ds)
  }

  function RenderActions(as_: seq<Action>): string
    decreases |as_|
  {
    if |as_| == 0 then ""
    else [OpChar(as_[0].op)] + RenderRhs(as_[0].rhs) + RenderActions(as_[1..])
  }

  function RenderClause(c: Clause): string
  {
    RenderWho(c.who) + RenderActions(c.actions)
  }

  function RenderClauses(cs: seq<Clause>): string
    decreases |cs|
  {
    if |cs| == 0 then ""
    else if |cs| == 1 then RenderClause(cs[0])
    else RenderClause(cs[0]) + "," + RenderClauses(cs[1..])
  }

  function Render(e: ModeExpr): string
  {
    match e
    case Absolute(ds) => RenderDigits(ds)
    case Symbolic(cs) => RenderClauses(cs)
  }

  type Expression = e: ModeExpr | WellFormed(e) ghost witness Absolute([0])

  // ---------------------------------------------------------------------------
  // Meaning
  // ---------------------------------------------------------------------------

  const SET_ID: bv32 := 0xC00          // 06000
  const STICKY: bv32 := 0x200          // 01000
  const S_IRWXU: bv32 := 0x1C0
  const S_IRWXG: bv32 := 0x038
  const S_IRWXO: bv32 := 0x007
  const READ_BITS: bv32 := 0x124       // 0444
  const WRITE_BITS: bv32 := 0x092      // 0222
  const EXEC_BITS: bv32 := 0x049       // 0111
  const MODE_BITS: bv32 := 0xFFF       // 07777

  // Bits selected by the who list; 0 means that no who is given.
  function WhoBits(ws: seq<Who>): bv32
  {
    (if WhoU in ws then 0x800 | S_IRWXU else 0) |
    (if WhoG in ws then 0x400 | S_IRWXG else 0) |
    (if WhoO in ws then STICKY | S_IRWXO else 0) |
    (if WhoA in ws then MODE_BITS else 0)
  }

  // The bits of the letters r, w, x, s and t. 'X' is read in RhsBits.
  function PermsBits(ps: seq<Perm>): bv32
  {
    (if PermR in ps then READ_BITS else 0) |
    (if PermW in ps then WRITE_BITS else 0) |
    (if PermX in ps then EXEC_BITS else 0) |
    (if PermS in ps then SET_ID else 0) |
    (if PermT in ps then STICKY else 0)
  }

  function SrcBits(s: CopySrc): bv32
  {
    match s
    case FromU => S_IRWXU
    case FromG => S_IRWXG
    case FromO => S_IRWXO
  }

  // u, g or o after an operator: the current bits of that class, repeated in all three classes.
  function CopyBits(s: CopySrc, cur: bv32): bv32
  {
    var v := SrcBits(s) & cur;
    v
    | (if v & READ_BITS != 0 then READ_BITS else 0)
    | (if v & WRITE_BITS != 0 then WRITE_BITS else 0)
    | (if v & EXEC_BITS != 0 then EXEC_BITS else 0)
  }

  // The bits that an action proposes before the who list or the umask limits them. 'X' stands for
  // execute bits only for a directory or if some execute bit is already set.
  function RhsBits(r: Rhs, cur: bv32, isDir: bool): bv32
    requires r.Octal? ==> OctalValue(r.digits) <= ALLM
  {
    match r
    case Perms(ps) =>
      PermsBits(ps) | (if PermCondX in ps && (isDir || cur & EXEC_BITS != 0) then EXEC_BITS else 0)
    case Copy(src) => CopyBits(src, cur)
    case Octal(ds) => OctalValue(ds) as bv32
  }

  // An octal right-hand side affects every mode bit, as if "a" were given.
  function ActionScope(who: seq<Who>, a: Action): bv32
  {
    if a.rhs.Octal? then MODE_BITS else WhoBits(who)
  }

  // The bits that an action names. A directory keeps its set-ID bits unless an action names them.
  function Mentioned(who: seq<Who>, a: Action): bv32
  {
    if a.rhs.Octal? then MODE_BITS
    else
      var named := if a.rhs.Perms? then PermsBits(a.rhs.perms) else SrcBits(a.rhs.src);
      if WhoBits(who) != 0 then WhoBits(who) & named else named
  }

  // One operator applied with the proposed bits of its right-hand side. Without a who list the umask
  // limits the change; with one, the who list does.
  function Limited(cur: bv32, umask: bv32, isDir: bool, who: seq<Who>, a: Action, proposed: bv32): bv32
  {
    var kept := if isDir then SET_ID & !Mentioned(who, a) else 0;
    var scope := ActionScope(who, a);
    var v := proposed & (if scope != 0 then scope else !umask) & !kept;
    match a.op
    case OpSet => (cur & ((if scope != 0 then !scope else 0) | kept)) | v
    case OpAdd => cur | v
    case OpRemove => cur & !v
  }

  function ApplyAction(cur: bv32, umask: bv32, isDir: bool, who: seq<Who>, a: Action): bv32
    requires a.rhs.Octal? ==> OctalValue(a.rhs.digits) <= ALLM
  {
    Limited(cur, umask, isDir, who, a, RhsBits(a.rhs, cur, isDir))
  }

  predicate ActionsBounded(as_: seq<Action>)
  {
    forall i :: 0 <= i < |as_| ==> as_[i].rhs.Octal? ==> OctalValue(as_[i].rhs.digits) <= ALLM
  }

  function ApplyActions(cur: bv32, umask: bv32, isDir: bool, who: seq<Who>, as_: seq<Action>): bv32
    requires ActionsBounded(as_)
    decreases |as_|
  {
    if |as_| == 0 then cur
    else ApplyActions(ApplyAction(cur, umask, isDir, who, as_[0]), umask, isDir, who, as_[1..])
  }

  function ApplyClauses(cur: bv32, umask: bv32, isDir: bool, cs: seq<Clause>): bv32
    requires forall c :: c in cs ==> ClauseWellFormed(c)
    decreases |cs|
  {
    if |cs| == 0 then cur
    else
      assert cs[0] in cs;
      assert ClauseWellFormed(cs[0]);
      assert forall i :: 0 <= i < |cs[0].actions| ==>
                           ActionWellFormed(cs[0].who, cs[0].actions[i], i == |cs[0].actions| - 1);
      ApplyClauses(ApplyActions(cur, umask, isDir, cs[0].who, cs[0].actions), umask, isDir, cs[1..])
  }

  // What chmod is asked to do with the permissions: copy those of the --reference file, or apply a MODE.
  datatype Change = Copied(mode: bv32) | Stated(expr: Expression)

  // The permissions that a file gets. `was` are its permissions. An octal MODE of fewer than five
  // digits does not clear the set-ID bits of a directory.
  function Adjusted(change: Change, was: bv32, isDir: bool, umask: bv32): bv32
  {
    match change
    case Copied(mode) => mode & MODE_BITS
    case Stated(Absolute(ds)) =>
      (OctalValue(ds) as bv32) | (if isDir && |ds| < 5 then was & SET_ID else 0)
    case Stated(Symbolic(cs)) => ApplyClauses(was, umask, isDir, cs)
  }
}
