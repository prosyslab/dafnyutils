# Value, path and environment utilities

These notes explain the current implementations and their main specification
relations. See the [utility guide](utility-guide.md) for the shared architecture,
IO trust boundary and final entrypoint obligation. The descriptions concern the
implemented benchmark behavior, not all GNU options or a new verification run.
Unless stated otherwise, a stream write failure makes the final status 1.

## basename

### Implementation

[`LastComponent`](../bench/utils/basename/Impl/BasenameCore.dfy) scans backward past trailing slashes, then
backward to the preceding slash. Empty input gives an empty basename; an all-slash path gives `/`. `Prepare`
removes the suffix if something remains and makes one part of the report for each operand. Missing operands and
excess operands in single-name mode produce diagnostics and status 1.

### Proof idea

[`BasenameRelation`](../bench/core/PathNames.dfy) says that the path is a parent, the name and slashes.
The loop invariants of `LastComponent` give that split, so no lemma is needed.
[`OperandPart`](../bench/utils/basename/Spec/BasenameSpec.dfy) adds the suffix rule and the separator.

## date

### Implementation

[`Prepare`](../bench/utils/date/Impl/DateCore.dfy) finds the first refused
argument of `-I` or `--rfc-3339`, then makes the checks of the command line.
`FindSource` reads the time of the reference file, parses the date text against
the clock, or takes the clock. `Render` refuses a format with flags, widths or
modifiers and `%N` of the current time. `Show` converts epoch seconds into UTC
calendar fields. [`DateCalendar`](../bench/utils/date/Proof/DateCalendar.dfy) uses
400-year Gregorian eras and bounded year and month searches, and
[`DateFormat`](../bench/utils/date/Proof/DateFormat.dfy) partitions the format into
literals and directives. `Print` writes the report.

### Proof idea

[`DateSpec`](../bench/utils/date/Spec/DateSpec.dfy) states the run as one relation:
a refused argument, help or version, a command-line error, or the source of the
time (`SourceOf`) followed by the rendered report. What a date text means is left
to the pinned gnulib parser, whose answer is an observation.
[`Calendar` and `NumberText`](../bench/utils/date/Spec/DateModel.dfy) characterize
the epoch equation, leap-year and month bounds and positional decimal output, and
`Formatted` states the format and output partitions. Local lemmas prove the era
conversion and the rendering against these relations. `ReportImpliesSpec` closes
the entry, which ensures `Spec`. File times and the parser stay trusted
observations; calendar conversion and formatting are proof obligations of the
utility.

## dirname

### Implementation

[`DirectoryName`](../bench/utils/dirname/Impl/DirnameCore.dfy) scans backward past trailing slashes, past the
last component and past the slashes before it. Empty input and a path without a slash give `.`, and a path or
a prefix of slashes only gives `/`. `Prepare` makes one part of the report for each operand, ended by a newline
or, with `-z`, a NUL. Without operands it prints the usage diagnostic with status 1.

### Proof idea

[`DirnameRelation`](../bench/core/PathNames.dfy) says that the path is a parent, the last component and
slashes, and that the result is the parent without its trailing slashes. The loop invariants give that split,
so no lemma is needed. [`OperandPart`](../bench/utils/dirname/Spec/DirnameSpec.dfy) adds the terminator.

## echo

### Implementation

[`Prepare`](../bench/utils/echo/Impl/EchoCore.dfy) reads `POSIXLY_CORRECT`, takes the leading `-n`, `-e`
and `-E` words as options and collects their letters. `ReadUnit` reads one character or escape,
`Unescape` applies it along one operand, and `RenderOperands` joins the operands with spaces until a `\c`.
The arguments are not getopt options, so the entry plans the run from `argv` without the shared reader.

### Proof idea

[`PreparedSpec`](../bench/utils/echo/Spec/EchoSpec.dfy) relates the number of option words, their letters
and the printed operands. `EscapeUnit` says what one character or escape prints, `Unescaped` cuts an operand
into such units, and `OperandsText` joins the operands. The loops of Core keep the cuts and the pieces as
witnesses. [`EchoProof`](../bench/utils/echo/Proof/EchoProof.dfy) adds how the letters and the last `-e` or
`-E` grow with one more word or letter.

## expr

### Implementation

GNU `expr` reads its own arguments: `PlanArgv` passes them on, and only a lone `--help` or `--version`, which may
be shortened, is an option. [`ReadLevel`, `ReadSeries`, `ReadArgument` and
`ReadKeyword`](../bench/utils/expr/Impl/ExprCore.dfy) read the tokens once from the left and compute the value on
the way, as GNU does. A right side that `|` or `&` does not need, and everything after a failure or a regular
expression match, is only read, so that a syntax error is still found. Values are byte strings; arithmetic uses
integers of any size.

### Proof idea

[`Reads`](../bench/utils/expr/Spec/ExprSpec.dfy) says which `Term` the tokens stand for: at each level of
precedence an operand and the operators of that level, taken as far as they go, and for an argument a token, a
keyword with its arguments or a parenthesized expression. A syntax error is a last part of the term, which keeps
what was read before it. `Meaning` evaluates a term from the left, so the first failure in GNU's order wins, and
`Skipped` leaves only syntax errors of a part that is not evaluated. The Core methods return the term that they
read and prove that their value is its meaning.

## factor

### Implementation

[`ReadNumber`](../bench/utils/factor/Impl/FactorCore.dfy) reads a text after its spaces and one `+`: digits
only, or, from 2^128 on, any text, as GMP reads it. `PrimeFactors` divides by 2 and then by odd numbers up to
the square root of what is left; it does not start again at 2 after a factor. `PlainFactors` lists the factors
and `PowerFactors` (`-h`) writes one power for each run of equal factors. Without operands, `SplitInput` takes
the words of standard input, each up to its first NUL. Invalid texts do not stop later ones. The bytes of a
failed read are still factored; a diagnostic of any kind makes the status 1. The diagnostics come before the
output in the report, because GNU writes them at once while the lines wait in its buffer.

### Proof idea

[`Factored`](../bench/utils/factor/Spec/FactorSpec.dfy) states one line or one diagnostic for each text, and
`Factorization` states the primes: ascending, prime, with the number as their product. `Trial` in
[`FactorProof`](../bench/utils/factor/Proof/FactorProof.dfy) is the loop invariant of trial division: no number
below the current divisor divides what is left, so a divisor that is found is a prime, and so is what is left
once the divisor passes its square root. `Runs` collects the distinct primes of the runs for `-h`.

## false

### Implementation

[`Prepare`](../bench/utils/false/Impl/FalseCore.dfy) prints the help or version text if `--help` or
`--version` is the whole command line, and nothing otherwise. The status is 1 in every case. The arguments
are not options, so the entry plans the run from `argv` without the shared reader.

### Proof idea

[`PreparedSpec`](../bench/utils/false/Spec/FalseSpec.dfy) states the report for the three cases. `Prepare`
returns it directly, and a failed write of the text is covered by the shared
[`Emitted`](../bench/core/Emission.dfy).

## logname

### Implementation

[`Prepare`](../bench/utils/logname/Impl/LognameCore.dfy) prints the help or version text, rejects the first
operand, and otherwise asks `GetLoginName`. A successful lookup prints the name and a newline; a failed one
ends with `logname: no login name` and status 1. The name comes from the login-name contract, not from an
environment variable.

### Proof idea

[`PreparedSpec`](../bench/utils/logname/Spec/LognameSpec.dfy) states the report from the mode, the operands
and the property `loginName`. `GetLoginNameSpec` says that the lookup succeeds exactly when that property
exists, so `Prepare` needs no further lemma.

## pathchk

### Implementation

[`CheckName`](../bench/utils/pathchk/Impl/PathchkCore.dfy) checks one name. `-P` first looks for a component
that starts with `-`, and `-p` and `-P` refuse an empty name. `-p` then looks at the bytes and the lengths of
the name (`CheckPortable`). Without `-p`, `CheckHost` asks `GetFileStatus` for the name without following a
link. A missing name that is too long for the portable limits would need `pathconf`, which the model lacks,
so it is reported as not supported. `CheckNames` makes one diagnostic part for each name, empty if it
passes, and the status is 1 if one is not empty.

### Proof idea

[`NameLine`](../bench/utils/pathchk/Spec/PathchkSpec.dfy) states the diagnostic for one name, and
`PreparedSpec` asks for one part for each name, in operand order, from the status calls of the run. The loop
of `CheckNames` keeps this for the names done:
[`NameLineLater`](../bench/utils/pathchk/Proof/PathchkProof.dfy) keeps a line when more status calls are
made, and `ComponentUnique` shows that the long component that is found is the first one.

## printenv

### Implementation

[`Prepare`](../bench/utils/printenv/Impl/PrintenvCore.dfy) takes the environment block from
`GetEnvironment` in its order. Without operands `ListEntries` prints every entry. Otherwise
`SelectOperands` prints, operand by operand, the values of all entries that set the name, so a
name that the block holds twice prints both values. Each entry or value ends with a newline or,
with `-0`, a NUL. A name that is not set prints nothing and makes the status 1. Usage errors and
failed output give 2.

### Proof idea

[`PreparedSpec`](../bench/utils/printenv/Spec/PrintenvSpec.dfy) states both cases: `Listing`
joins every entry, and `Selection` joins for each operand the values of the entries that set its
name (`Sets`); the status is 1 if some operand is not set (`IsSet`). The loops of Core keep the
pieces as witnesses, so no lemma about the environment is needed.

## printf

### Implementation

GNU `printf` does not use `getopt_long`: `PlanArgv` passes the arguments on, and only a lone `--help` or
`--version` is an option. [`ReadFormat`](../bench/utils/printf/Impl/PrintfCore.dfy) reads the format once into
pieces: fixed bytes, or the next argument for `%s`. It stops at `\c`, at a wrong escape and at a directive other
than `%%` and `%s`. Every such stop is in the first pass, so `RunPasses` only prints the pieces again while
arguments are left. A format without `%s` prints once and warns about unused arguments. A directive that GNU
accepts and the benchmark leaves out gets its own diagnostic; one that GNU rejects gets GNU's.
`UniversalBytes` gives what `\u` and `\U` print in the C locale.

### Proof idea

[`PreparedSpec`](../bench/utils/printf/Spec/PrintfSpec.dfy) cuts the format into units (`FormatUnit`) and
states what follows the last one: the end of the format, or what `Stops` the run. `Directive` says where a
directive ends and whether GNU accepts it. The output is the pieces once for every pass, with the arguments
taken in order. The Core methods return these facts for what they read; `ReadFormat` keeps the cuts as a ghost
sequence. The only lemma of the proof shows that a longest run of bytes has one end.

## pwd

### Implementation

[`SelectDirectory`](../bench/utils/pwd/Impl/PwdCore.dfy) chooses logical or physical
mode from the last explicit mode option, or `POSIXLY_CORRECT` when neither is
present. Logical mode accepts `PWD` only if it is absolute, has no `.` or `..`
components, and its followed status has the same identity as the current
directory. Otherwise [`PhysicalDirectory`](../bench/utils/pwd/Impl/PwdRecoveryCore.dfy)
tries `GetCwd`, then recovers by ascending parents and finding the child's name
in each parent until reaching root. It retains failures from directory access,
search and close operations. Extra operands cause a warning. Successful output
is the directory plus newline; recovery or stream failures return 1, as does a
failed warning write.

### Proof idea

[`DirectorySelected`](../bench/utils/pwd/Spec/PwdDirectorySpec.dfy) states the
printed name, not the calls that find it. With `-L` it is an accepted `PWD`.
Otherwise it is what `GetCwd` returns or, after another error than a lack of
memory, the result of the search upwards: the names of a chain of directories
from the root to the working directory, or the failure that stops the chain at
some height with an errno that the system gives for that operation. Each level of
the chain needs the steps of GNU to succeed: opening `..`, entering it and
examining it, with `chdir("..")` and `stat(".")` only for a listing without a
descriptor, and then a listing that gives the name and closes without a failure.
The name is the first match, apart from entries that `lstat` cannot examine. A
failure at a step needs the earlier steps of that level to succeed; a failed read
counts only before the listing gave the entry, and a failed `closedir` only after
the listing was read up to the entry or to its end. The answers that count are
those to requests that fit the state (`Fits`) and that are about the directory of
the step (`Concerns`): the files and the name of the working directory are the
real ones, a listing that is read, described or closed is one of that directory,
`fstat` asks about its descriptor, and `fchdir` goes from it into a listing of its
parent. `pwd` changes no entry, so a listing request also carries the namespace
history of the start, and the listing that it reads was opened at it. Without
this, a request that no state can answer with success would prove a failure
without any call. The relation states no order of the calls and counts none, so
it does not exclude a program that repeats a failed call, or opens a second
listing, until one succeeds.
[`AscentPrepend` and `PathOfNames`](../bench/utils/pwd/Proof/PwdProof.dfy) preserve
the chain and its text during the ascent, and `Called` turns each directory call
into an answered operation. The specification also states that the file system
tree is unchanged; only the working directory of the process may move. Native
directory observations remain contractual inputs.

## readlink

### Implementation

[`Prepare`](../bench/utils/readlink/Impl/ReadlinkCore.dfy) reads the names in order with
`ReadLinkAtCwd`, which passes each name to the system unchanged; an empty name fails without a call.
`RenderName` makes one report part for each name: the text of the link with a newline or NUL, or a
diagnostic that is empty unless errors are reported. Errors are reported with `-v`, and always if
`POSIXLY_CORRECT` is set. `--no-newline` applies to one name and warns when there are several. `Print`
writes the report. The canonicalize modes are reported as unsupported by the shared command-line reader.

### Proof idea

[`PreparedSpec`](../bench/utils/readlink/Spec/ReadlinkSpec.dfy) states for each name a `ReadAnswer`, what
a read of it answers, and one `NamePart` for that answer. The loop of `Prepare` keeps
both statements for the names done so far.
[`ReportImpliesSpec`](../bench/utils/readlink/Proof/ReadlinkProof.dfy) closes `Spec`. The result is
tied to the native readlink contract, not merely to an arbitrary target text. The model answers a read by
its place in the run, so the relation leaves that place open: it counts no reads, and a program that reads a
name again may report either answer. A program cannot know an answer without reading, so it can leave a read
out only where every answer that the model permits prints the same.

## realpath

### Implementation

[`InterpretPhysical`, `InterpretStrip`, and `Relative`](../bench/utils/realpath/Impl/RealpathCore.dfy)
implement the physical traversal (the default and `-P`), the logical two passes of `-L`, and `-s`.
Physical traversal expands links before handling `..`; logical traversal normalizes lexical parents
before expanding links. After twenty expansions, cycle keys use the parent's device and inode and the
whole remaining path, which keeps cycles apart from repeated links with other suffixes. There is no
global limit of forty links. `-m` permits missing components; `-E` and `-e` apply the existence and
directory checks. `PrepareRelative` handles `--relative-to` and `--relative-base` before any operand,
then `Operands` makes one report part for each name, and `Print` writes the report. See the
[scope](../bench/utils/realpath/realpath.md#benchmark-scope).

### Proof idea

[`Meaning`, `PhysicalMeaning`, and `RelativePath`](../bench/utils/realpath/Spec/RealpathSpec.dfy)
give inductive path meanings and a longest-common-prefix relation. They bind each link reading and each
status query of a parent to the path it asks about, without a trusted canonicalization answer. `OperandPart`
states what one name prints, and `Operands` takes the names in order. The relation follows GNU's
traversal and its history of links, because with `-m` the place where a cycle is found decides the printed
path. The model answers a status query and a `getcwd` call by their place in the run, so the relation leaves
that place open: it counts no queries, and a program that asks again may use either answer. A program cannot
know an answer without the call, so it can leave one out only where every answer that the model permits prints
the same. Termination uses a finite measure: every new cycle key keeps a record of 24 bytes in a 64-bit
address space, so a full table ends with GNU's `memory exhausted`.
`RunCore` returns the report, and [`ReportImpliesSpec`](../bench/utils/realpath/Proof/RealpathProof.dfy)
closes `Spec`, with no new trusted primitive or host allocation assumption.

## seq

### Implementation

[`ReadOperand`](../bench/utils/seq/Impl/SeqCore.dfy) reads an operand as `strtold` does in the C locale:
white space, at most one sign, then a decimal numeral or one of the words that GNU also knows. A number is
an integer with a count of decimals. `ReportOperands` ends the run at the first operand that GNU rejects,
and otherwise at the first one that the [declared scope](../bench/utils/seq/seq.md) leaves out.
`PrintSequence` steps through the numbers until one is past `LAST` and builds the output, which `Print`
writes once. A leading negative number is an operand, and the first operand ends the options.

### Proof idea

[`Means`](../bench/utils/seq/Spec/SeqSpec.dfy) says which number, word or error an operand text spells;
`SpellingParts` shows that the scan of digit runs finds every numeral that the grammar allows.
`SequenceLength` fixes the count: every number before it is not past `LAST` and the next one is.
`TermText` gives each number with the decimals of `FIRST` or `INCREMENT`, and `EqualWidth` takes the width of
`-w` from `FIRST` and `LAST` as they are typed. The entry directly ensures `Spec`.

## true

### Implementation

[`Prepare`](../bench/utils/true/Impl/TrueCore.dfy) prints the help or version text if `--help` or
`--version` is the whole command line, and nothing otherwise. The status is 0, or 1 if the text cannot be
written. The arguments are not options, so the entry plans the run from `argv` without the shared reader.

### Proof idea

[`PreparedSpec`](../bench/utils/true/Spec/TrueSpec.dfy) states the report for the three cases. `Prepare`
returns it directly, and a failed write of the text is covered by the shared
[`Emitted`](../bench/core/Emission.dfy).
