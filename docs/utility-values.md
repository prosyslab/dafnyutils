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

[`Select` and `TimeOutput`](../bench/utils/date/Impl/DateCore.dfy) select an explicit
reference-file timestamp or a parsed instant, then convert epoch seconds into
UTC calendar fields locally. [`DateCalendar`](../bench/utils/date/Proof/DateCalendar.dfy)
uses 400-year Gregorian eras and bounded year/month searches. The renderer
partitions the format into literals and supported directives, including ISO
week dates and C-locale composite fields. GNU format modifiers, batch input,
clock mutation and non-UTC locales are outside
[the declared scope](../bench/utils/date/date.md).

### Proof idea

[`Calendar` and `NumberText`](../bench/utils/date/Spec/DateModel.dfy) characterize the
epoch equation, leap-year/month bounds and positional decimal output. Local
lemmas prove the era conversion and rendering against these relations.
[`DateSpec`](../bench/utils/date/Spec/DateSpec.dfy) requires exact directive meanings,
format/output partitions, timestamp selection and stream outcomes. The final
entry directly ensures `Spec`. File metadata and the existing gnulib date parser
remain trusted observations; calendar conversion and formatting are utility
proof obligations.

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

[`ParseOr` through `ParsePrimary`](../bench/utils/expr/Impl/ExprCore.dfy) form a
recursive-descent evaluator with precedence levels for Boolean operations,
comparisons, addition and multiplication. Primaries include parentheses,
literal quoting with `+`, `length`, `substr` and `index`. Arithmetic parses
signed decimal integers; division truncates toward zero. Comparisons use
integers when both operands are numeric and character-order comparison
otherwise. Regular-expression operations are explicitly unsupported.
`EvaluateArgs` prints a complete result followed by newline, with status 0 for
a true value and 1 for empty or numeric-zero values. Parse and evaluation errors
return 2; stream failures return 3.

### Proof idea

[`OrJudgment` and the other evaluation judgments](../bench/utils/expr/Spec/ExprSpec.dfy)
relate tokens, consumed positions and either a value or a diagnostic. Separate
relations define decimal values, arithmetic, comparison, substring bounds and
the first matching character index. The proof first connects numeric parsing
and rendering to these value relations, then proves each parser level respects
its judgment. [`EvaluateRefinement`](../bench/utils/expr/Proof/ExprProof.dfy) uses the
top-level judgment, full token consumption and `ValueTruth` to establish output
and status, including failures rather than just successful expressions.

## factor

### Implementation

[`FactorizeFrom`](../bench/utils/factor/Impl/FactorCore.dfy) tries 2 and then odd
divisors up to the square root of the remaining value. On division it records
the factor and restarts at 2; a remainder beyond the square bound is the last
factor. `RenderFactors` either lists factors or groups equal factors into
exponents. `ProcessToken` accepts nonnegative decimal integers with an optional
`+`; 0 and 1 have no listed factors. Operands are processed independently, or
stdin is split into tokens when there are no operands. Invalid tokens do not
prevent later results. Returned bytes from a failed stdin read are still
processed; any token or read error makes the status 1.

### Proof idea

[`PrimeFactorizationRelation`](../bench/utils/factor/Spec/FactorSpec.dfy) requires a
nonempty, nondecreasing sequence of primes whose product is the input, for
inputs above 1. [`FactorizeFromSatisfiesRelation`](../bench/utils/factor/Proof/FactorProof.dfy)
maintains the absence of smaller divisors. This makes a found divisor prime,
justifies the final remainder, and proves that prepending a factor preserves
product and order. Output partitions connect individual primes or maximal
equal-prime groups to their decimal text. Token and input partitions then
connect parsing, valid output, ordered diagnostics and aggregate error status
to `RunRelation`.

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

[`ClassifyFragment` and `RenderPass`](../bench/utils/printf/Impl/PrintfCore.dfy)
process the format a fragment at a time. The current conversion subset is
`%s` and `%%`, together with literal text and format escapes; other conversions
produce an unsupported-format diagnostic. Missing `%s` arguments are empty.
`RenderRepeatedFrom` repeats the format while arguments are consumed, warning
about excess arguments if a pass consumes none. `\c` stops successfully;
malformed supported escapes fail while retaining prior output. Unicode escapes
use the representation defined by `UnicodeBytes`, which emits ASCII directly
and textual universal-character escapes for larger values. Missing format,
format errors and stream failures return 1.

### Proof idea

[`FormatFragmentRelation` and `FormatDerivationRelation`](../bench/utils/printf/Spec/PrintfSpec.dfy)
describe legal fragments and a finite derivation of a completed or stopped pass.
`RepeatedPassesFromRelation` accounts for format reuse, argument consumption,
output concatenation and excess-argument warnings.
[`BuildFormatDerivation` and `BuildRepeatedDerivation`](../bench/utils/printf/Proof/PrintfProof.dfy)
construct those witnesses from the renderer. `EvaluateRefines` then relates
the result to command-level output and status, distinguishing successful
early stopping from a format error. The proof covers these defined conversions
and escape representations, not the full conversion list in GNU's help text.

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

[`Prepare`](../bench/utils/readlink/Impl/ReadlinkCore.dfy) processes operands in order,
calling `ReadLinkAtCwd` for each nonempty path. Success appends the link target;
failure records status 1 and emits a diagnostic only in verbose mode, then
continues. Empty paths fail without a native read. Output ends in newline or
NUL; no-newline mode applies to one operand and warns when there are several.
Canonicalization is explicitly unsupported. Missing operands, unsupported
canonicalization and stream failures also return 1.

### Proof idea

[`RunFilesWitnessRelation`](../bench/utils/readlink/Spec/ReadlinkSpec.dfy) requires
one observation and output/diagnostic fragment per operand. Each observation
uses the proper native-read offset, and `hadError` is exactly the existence
of a failed observation. Fragment boundaries require complete, ordered
concatenation. [`RunFilesSummaryImpliesRelation`](../bench/utils/readlink/Proof/ReadlinkProof.dfy)
constructs this witness from the processed-prefix summary.
[`OffsetSnoc`](../bench/utils/readlink/Proof/ReadlinkContextProof.dfy) supports the
context accounting, including empty operands that make no native call.
The result is tied to the native readlink contract, not merely to an arbitrary
target string.

## realpath

### Implementation

[`InterpretPhysical`, `InterpretStrip`, and `Relative`](../bench/utils/realpath/Impl/RealpathCore.dfy)
implement the pinned GNU default physical traversal, explicit `-P`, logical
two-pass `-L`, and strip `-s` modes. Physical traversal expands links before
handling `..`; logical traversal normalizes lexical parents before expanding
links. After twenty expansions, cycle keys use parent device/inode identity
and the entire remaining raw path, preserving the difference between cycles
and repeated links with different suffixes. There is no global forty-link cap.
`-m` permits missing components and retains a repeated link component;
`-E`/`-e` apply the specified existence/directory checks and cycle errors.
Relative-directory preparation precedes operands; ordered results and diagnostics
preserve quiet/NUL behavior and fatal-error prefixes. See the
[full traversal scope](../bench/utils/realpath/realpath.md).

### Proof idea

[`Meaning`, `PhysicalMeaning`, and `RelativePath`](../bench/utils/realpath/Spec/RealpathSpec.dfy)
give inductive path denotations and a maximal-common-prefix relation. They bind
raw readlink results, ordinal-sensitive parent status observations and exact
output partitions, without a trusted canonicalization answer. A utility-local
finite-record measure and structural descent establish termination: every new
cycle key retains a native record, whose 24-byte size and the fixed 64-bit
address space give a physical storage bound. Exhausting that representation
produces GNU's global memory-fatal result, not an arbitrary traversal limit;
earlier host allocation-failure timing remains outside the enough-memory
environment. `RunCore` directly ensures `Spec`, with no new trusted primitive
or termination waiver.

## seq

### Implementation

[`ParseDecimal` and `ParseNumbers`](../bench/utils/seq/Impl/SeqCore.dfy) parse one
to three decimal operands, including signs, decimal points and exponents,
and supply default first value and increment. Numbers use an integer value
and decimal scale. `RenderSequence` rescales them to a common scale, computes
the finite term count, generates the arithmetic progression, then renders
fixed-point text. Equal-width mode zero-pads to the widest rendered item;
items use the selected separator and the last item ends in newline. The first
term can preserve negative zero. Invalid operands and a zero increment return
1; an empty progression is successful.

### Proof idea

[`DecimalValueRelation`](../bench/utils/seq/Spec/SeqSpec.dfy) characterizes syntax
and positional numeric value using witnesses for the exponent and decimal
point. Parsing proofs establish both successful values and rejection when
no value witness exists. `SequenceItemsRelation` defines each term by
`firstValue + i * stepValue`, the prescribed term count, fixed rendering and
maximum width. [`SequenceOutputRelation`](../bench/utils/seq/Proof/SeqProof.dfy)
connects generated values and padding to those indexed properties, then
supplies fragment boundaries for the separators and final newline. The
command-level bridge also preserves operand-error selection and status.

## true

### Implementation

[`Prepare`](../bench/utils/true/Impl/TrueCore.dfy) prints the help or version text if `--help` or
`--version` is the whole command line, and nothing otherwise. The status is 0, or 1 if the text cannot be
written. The arguments are not options, so the entry plans the run from `argv` without the shared reader.

### Proof idea

[`PreparedSpec`](../bench/utils/true/Spec/TrueSpec.dfy) states the report for the three cases. `Prepare`
returns it directly, and a failed write of the text is covered by the shared
[`Emitted`](../bench/core/Emission.dfy).
