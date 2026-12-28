include "MkfifoSchema.dfy"
include "../../../core/CliText.dfy"
include "../../../core/Emission.dfy"

// Observable behavior of GNU mkfifo (src/mkfifo.c). MODE follows gnulib lib/modechange.c (mode_compile,
// mode_adjust) as mkfifo uses it: mode_adjust (0666, false, umask, changes).
//
// A MODE string is valid iff some well-formed expression renders to it; its result is that expression's Meaning.
// No parsing algorithm appears here.
module MkfifoSpec {
  import BenchIO
  import C = IOContract
  import CliText
  import CliTypes
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened Emission
  import opened MkfifoSchema

  // ===========================================================================
  // MODE: abstract syntax, Render, Meaning
  // ===========================================================================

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

  // ---------------------------------------------------------------------------
  // Meaning
  // ---------------------------------------------------------------------------

  const S_ISUID: bv32 := 0x800
  const S_ISGID: bv32 := 0x400
  const S_ISVTX: bv32 := 0x200
  const S_IRWXU: bv32 := 0x1C0
  const S_IRWXG: bv32 := 0x038
  const S_IRWXO: bv32 := 0x007
  const READ_BITS: bv32 := 0x124   // 0444
  const WRITE_BITS: bv32 := 0x092  // 0222
  const EXEC_BITS: bv32 := 0x049   // 0111
  const PERMISSION_BITS: bv32 := 0x1FF  // 0777
  const MODE_BITS: bv32 := 0xFFF        // 07777
  const DefaultMode: bv32 := 0x1B6 // 0666 = a=rw

  function WhoMask(w: Who): bv32
  {
    match w
    case WhoU => S_ISUID | S_IRWXU
    case WhoG => S_ISGID | S_IRWXG
    case WhoO => S_ISVTX | S_IRWXO
    case WhoA => MODE_BITS
  }

  // Bits selected by the who list; 0 means "no who given".
  function WhoBits(ws: seq<Who>): bv32
    decreases |ws|
  {
    if |ws| == 0 then 0 else WhoMask(ws[0]) | WhoBits(ws[1..])
  }

  function PermBits(p: Perm): bv32
  {
    match p
    case PermR => READ_BITS
    case PermW => WRITE_BITS
    case PermX => EXEC_BITS
    case PermCondX => 0
    case PermS => S_ISUID | S_ISGID
    case PermT => S_ISVTX
  }

  function PermsBits(ps: seq<Perm>): bv32
    decreases |ps|
  {
    if |ps| == 0 then 0 else PermBits(ps[0]) | PermsBits(ps[1..])
  }

  function SrcBits(s: CopySrc): bv32
  {
    match s
    case FromU => S_IRWXU
    case FromG => S_IRWXG
    case FromO => S_IRWXO
  }

  // Copy: take the source class's current bits and repeat each kind (r, w, x)
  // in all three classes.
  function CopyBits(s: CopySrc, cur: bv32): bv32
  {
    var v := SrcBits(s) & cur;
    v
    | (if v & READ_BITS != 0 then READ_BITS else 0)
    | (if v & WRITE_BITS != 0 then WRITE_BITS else 0)
    | (if v & EXEC_BITS != 0 then EXEC_BITS else 0)
  }

  // The bits an action proposes before the who/umask mask. 'X' adds execute bits
  // only if some execute bit is already set (a FIFO is never a directory).
  function RhsBits(r: Rhs, cur: bv32): bv32
    requires r.Octal? ==> OctalValue(r.digits) <= ALLM
  {
    match r
    case Perms(ps) =>
      PermsBits(ps) | (if PermCondX in ps && cur & EXEC_BITS != 0 then EXEC_BITS else 0)
    case Copy(src) => CopyBits(src, cur)
    case Octal(ds) => OctalValue(ds) as bv32
  }

  // An octal right-hand side affects every mode bit, as if "a" were given.
  function ActionScope(who: seq<Who>, a: Action): bv32
  {
    if a.rhs.Octal? then MODE_BITS else WhoBits(who)
  }

  // Without a who list the umask restricts the change; with one, the who bits do.
  function ApplyAction(cur: bv32, umask: bv32, who: seq<Who>, a: Action): bv32
    requires a.rhs.Octal? ==> OctalValue(a.rhs.digits) <= ALLM
  {
    var scope := ActionScope(who, a);
    var v := RhsBits(a.rhs, cur) & (if scope != 0 then scope else !umask);
    match a.op
    case OpSet => (cur & (if scope != 0 then !scope else 0)) | v
    case OpAdd => cur | v
    case OpRemove => cur & !v
  }

  predicate ActionsBounded(as_: seq<Action>)
  {
    forall i :: 0 <= i < |as_| ==>
                  as_[i].rhs.Octal? ==> OctalValue(as_[i].rhs.digits) <= ALLM
  }

  function ApplyActions(cur: bv32, umask: bv32, who: seq<Who>, as_: seq<Action>): bv32
    requires ActionsBounded(as_)
    decreases |as_|
  {
    if |as_| == 0 then cur
    else ApplyActions(ApplyAction(cur, umask, who, as_[0]), umask, who, as_[1..])
  }

  function ApplyClauses(cur: bv32, umask: bv32, cs: seq<Clause>): bv32
    requires forall c :: c in cs ==> ClauseWellFormed(c)
    decreases |cs|
  {
    if |cs| == 0 then cur
    else
      assert cs[0] in cs;
      assert ClauseWellFormed(cs[0]);
      assert forall i :: 0 <= i < |cs[0].actions| ==>
                           ActionWellFormed(cs[0].who, cs[0].actions[i], i == |cs[0].actions| - 1);
      ApplyClauses(ApplyActions(cur, umask, cs[0].who, cs[0].actions), umask, cs[1..])
  }

  // mkfifo starts from a=rw (0666). A numeric mode is used exactly; the umask
  // only matters for symbolic actions without a who list.
  function Meaning(e: ModeExpr, umask: bv32): bv32
    requires WellFormed(e)
  {
    match e
    case Absolute(ds) => OctalValue(ds) as bv32
    case Symbolic(cs) => ApplyClauses(DefaultMode, umask, cs)
  }

  // ===========================================================================
  // Commands
  // ===========================================================================

  function HelpText(): Bytes
  {
    "Usage: mkfifo [OPTION]... NAME...\n"
    + "Create named pipes (FIFOs) with the given NAMEs.\n"
    + "\n"
    + "Mandatory arguments to long options are mandatory for short options too.\n"
    + "  -m, --mode=MODE\n"
    + "         set file permission bits to MODE, not a=rw - umask\n"
    + "  -Z\n"
    + "         set the SELinux security context to default type\n"
    + "      --context[=CTX]\n"
    + "         like -Z, or if CTX is specified then set the\n"
    + "         SELinux or SMACK security context to CTX\n"
    + "      --help\n"
    + "         display this help and exit\n"
    + "      --version\n"
    + "         output version information and exit\n"
    + "\n"
    + "Report bugs to: bug-coreutils@gnu.org\n"
    + "GNU coreutils home page: <https://www.gnu.org/software/coreutils/>\n"
    + "General help using GNU software: <https://www.gnu.org/gethelp/>\n"
    + "Report any translation bugs to <https://translationproject.org/team/>\n"
    + "Full documentation <https://www.gnu.org/software/coreutils/mkfifo>\n"
    + "or available locally via: info '(coreutils) mkfifo invocation'\n"
  }

  function VersionText(): Bytes
  {
    "mkfifo (GNU coreutils) 9.10.13-2cf49\n"
    + "Copyright (C) 2026 Free Software Foundation, Inc.\n"
    + "License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.\n"
    + "This is free software: you are free to change and redistribute it.\n"
    + "There is NO WARRANTY, to the extent permitted by law.\n"
    + "\n"
    + "Written by David MacKenzie.\n"
  }

  function MissingOperandText(): Bytes
  {
    "mkfifo: missing operand\n" + CliText.TryHelpText("mkfifo")
  }

  const InvalidModeText: Bytes := "mkfifo: invalid mode\n"

  const SpecialBitsText: Bytes := "mkfifo: mode must specify only file permission bits\n"

  // mkfifo() failed, or the FIFO was made and lchmod() failed.
  function CannotCreateText(quoted: Bytes, reason: string): Bytes
  {
    "mkfifo: cannot create fifo " + quoted + ": " + Utf8.Encode(reason) + "\n"
  }

  function CannotSetModeText(quoted: Bytes, reason: string): Bytes
  {
    "mkfifo: cannot set permissions of " + quoted + ": " + Utf8.Encode(reason) + "\n"
  }

  const OnWriteError := OutputFailure("mkfifo: write error", 1, AtExit)

  // The permission bits that every FIFO gets, or the diagnostic that rejects the MODE of -m.
  datatype ModeChoice = Accepted(bits: bv32) | Refused(message: Bytes)

  ghost predicate ModeDenotes(text: string, umask: bv32, mode: bv32)
  {
    exists e :: WellFormed(e) && Render(e) == text && mode == Meaning(e, umask)
  }

  // Without -m the bits are a=rw. A valid MODE is refused if it asks for set-ID or sticky bits.
  ghost predicate Chooses(permissions: CliTypes.OptionalString, umask: bv32, choice: ModeChoice)
  {
    match permissions
    case None => choice == Accepted(DefaultMode)
    case Some(text) =>
      || (choice == Refused(InvalidModeText) && forall e | WellFormed(e) :: Render(e) != text)
      || exists bits ::
           ModeDenotes(text, umask, bits) &&
           choice == if bits & !PERMISSION_BITS == 0 then Accepted(bits) else Refused(SpecialBitsText)
  }

  datatype Outcome =
    | Created
    | NotCreated(err: int)
    | ModeNotSet(err: int)  // the FIFO exists

  // One operand: mkfifo() with `bits`. With -m it is followed, if it succeeded, by lchmod() to the same bits,
  // which the umask does not affect.
  ghost predicate MakesFifo(
    before: FileSystem, after: FileSystem, path: string, setMode: bool, bits: bv32, now: int, umask: bv32,
    trusted: C.ValidFilesystemObservations, failures: C.ValidNativeFailureObservations, outcome: Outcome)
  {
    exists made: FileSystem, ok: bool, err: int ::
      C.CreateSpecialNodeSpec(before, now, trusted, umask, made, path, FifoNode, bits, 0, 0, ok, err) &&
      if !ok || !setMode then
        after == made && outcome == if ok then Created else NotCreated(err)
      else
        exists changed: bool, modeErr: int ::
          C.SetFileModeSpec(made, now, failures, after, path, false, bits, changed, modeErr) &&
          outcome == if changed then Created else ModeNotSet(modeErr)
  }

  // One MakesFifo step for each path, in order: step i takes states[i] to states[i + 1].
  ghost predicate Creations(
    paths: seq<string>, states: seq<FileSystem>, outcomes: seq<Outcome>, setMode: bool, bits: bv32,
    now: int, umask: bv32,
    trusted: C.ValidFilesystemObservations, failures: C.ValidNativeFailureObservations)
  {
    |states| == |paths| + 1 && |outcomes| == |paths| &&
    forall i | 0 <= i < |paths| ::
      MakesFifo(states[i], states[i + 1], paths[i], setMode, bits, now, umask, trusted, failures, outcomes[i])
  }

  ghost function OperandPart(path: string, outcome: Outcome): Part
  {
    match outcome
    case Created => Out([])
    case NotCreated(err) =>
      Diag(CannotCreateText(C.QuoteafPathResult(path), C.CLocaleErrnoTextResult(err)))
    case ModeNotSet(err) =>
      Diag(CannotSetModeText(C.QuoteafPathResult(path), C.CLocaleErrnoTextResult(err)))
  }

  ghost function RunReport(paths: seq<string>, outcomes: seq<Outcome>): Report
    requires |outcomes| == |paths|
  {
    Report(seq(|paths|, i requires 0 <= i < |paths| => OperandPart(paths[i], outcomes[i])),
           if forall i | 0 <= i < |outcomes| :: outcomes[i].Created? then 0 else 1)
  }

  // The file system effect of the run and what it prints. MODE is decided once, before any operand.
  twostate predicate PreparedSpec(raw: MkfifoCmdRaw, io: BenchIO.IO, report: Report)
    reads io.fsRegion
  {
    if raw.mode.ModeRun? && raw.operands != [] then
      exists choice: ModeChoice ::
        Chooses(raw.permissions, old(io.umask()), choice) &&
        match choice
        case Refused(message) => io.fs() == old(io.fs()) && report == Rejected(message, 1)
        case Accepted(bits) =>
          exists states: seq<FileSystem>, outcomes: seq<Outcome> ::
            Creations(raw.operands, states, outcomes, raw.permissions.Some?, bits, old(io.now()),
                      old(io.umask()), old(io.trustedFilesystem()), old(io.trustedNativeFailures())) &&
            states[0] == old(io.fs()) && states[|raw.operands|] == io.fs() &&
            report == RunReport(raw.operands, outcomes)
    else
      io.fs() == old(io.fs()) &&
      report == match raw.mode
                case ModeHelp => Printed(HelpText(), 0)
                case ModeVersion => Printed(VersionText(), 0)
                case ModeRun => Rejected(MissingOperandText(), 1)
  }

  twostate predicate Spec(raw: MkfifoCmdRaw, io: BenchIO.IO, exit: int)
    reads io.fsRegion, io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  }
}
