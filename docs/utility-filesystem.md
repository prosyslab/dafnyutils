# Filesystem utility implementations and proofs

This chapter of the [utility guide](utility-guide.md) explains the filesystem
utilities. The linked symbols identify the implementation and the principal
relations to read alongside it; the guide explains their shared IO trust boundary.

## chmod

### Implementation

In [`ChmodCore`](../bench/utils/chmod/Impl/ChmodCore.dfy), `Prepare` checks the command line in GNU's
order, `Choose` takes the change from `--reference` or MODE, `Run` looks up `/` for `--preserve-root`
and `WalkOperands` walks the operands. `Visit` handles one entry: it takes its status, `Apply` changes
the mode and takes the status again where the lines depend on it, and `Enter` lists a directory through
a handle. As in GNU's `fts`, a name below an operand is reached from the handle of its directory, so
paths of 4096 bytes or more work. With `-L` it is reached by its whole path, and the directory is closed
before its names are visited. The limits for deep trees are listed in
[`chmod.md`](../bench/utils/chmod/chmod.md). [`ChmodModeCore`](../bench/utils/chmod/Impl/ChmodModeCore.dfy)
reads MODE into a syntax tree and computes the permissions.

### Proof idea

[`PreparedSpec`](../bench/utils/chmod/Spec/ChmodSpec.dfy) states the run as one tree of visits for
each operand. `Visited`, `Entered` and `Members` say which calls a tree holds, `Examined` and
`Applied` bind the calls on one entry to the status and mode contracts and to its lines, `Opened`,
`Listed` and `Closed` bind the calls on a directory, and `Linked` connects the states. A state is
the file system and the working context; the calls leave the numbering of the status observations
open, so the relation does not count them.
[`ChmodModeSpec`](../bench/utils/chmod/Spec/ChmodModeSpec.dfy) defines MODE as a syntax tree, its
text and its effect on the permissions;
[`ChmodModeProof`](../bench/utils/chmod/Proof/ChmodModeProof.dfy) shows that the parser accepts
exactly those texts. The recursion ends because every directory adds its identity to the set of its
ancestors and a mode change adds no identity
([`ChmodProof`](../bench/utils/chmod/Proof/ChmodProof.dfy)).

## cp

### Implementation

[`Run`](../bench/utils/cp/Impl/CpCore.dfy) takes the operands as GNU's `do_copy` does, and `Copy`
takes one source as `copy_internal` does: it looks at the source and the destination, decides
whether the two are the same file, whether the destination is skipped, backed up or removed, and
then copies data, makes a link, or makes a directory and copies its entries. A directory is listed
completely and closed before anything below it is copied, as gnulib's `savedir` does, and its
entries are taken in the order of their inode numbers. A memory of copied files links later names
of a file, and finds a directory that is copied into itself. `MakeParents` and `Reprotect` carry
`--parents`. The recursion is bounded by the number of directories above a source.

### Proof idea

[`PreparedSpec`](../bench/utils/cp/Spec/CpSpec.dfy) states the run. `Configure` gives the settings
that GNU derives from the options and the environment, and `Ran` the operands. `Copied` states one
source: `SameFileCheck` and `Prepared` say what happens to an existing destination, `Delivered` and
`Tabulated` which of the copies are made, `Entries` the copies of the entries of a directory one
after another, and `Reprotected` the permissions that `--parents` gives back. Each call is bound to
its contract in the shared IO model, so partial effects of a failed run are stated too. Each method
of the Core ensures the relation of the same step; `CpProof` holds the lemmas about backup numbers
and about the chains of copies.

## du

### Implementation

[DuCore.Prepare](../bench/utils/du/Impl/DuCore.dfy) first takes every SIZE of
`--block-size` in command-line order and ends the run at the first one that GNU
refuses. `ListFiles` then asks for the status of each operand without following a
final symbolic link, so no file is read. It remembers the device and inode
numbers of the files that it has seen and lists each file once. Directory
operands are reported as unsupported.

### Proof idea

[DuSpec.SizeOf](../bench/utils/du/Spec/DuSpec.dfy) says how GNU takes a SIZE: as a
word, or as a number and a suffix, as `strtoumax` and gnulib read them.
`DuProof.SizeUnique` shows that a SIZE has one reading, and `VerdictSaturates`
lets the Core stop counting at 2^64.
[DuSpec.Listed](../bench/utils/du/Spec/DuSpec.dfy) requires for every operand the
name under which du looks at it, the answer of some status call on that name and
the one write that the operand causes.

## link

### Implementation

[`Prepare`](../bench/utils/link/Impl/LinkCore.dfy) handles information and operand errors, then makes one
`CreateHardLink` call from the first pathname to the second. Success prints nothing. Failure puts the source,
the target and the native error into the diagnostic.

### Proof idea

[`LinkResult`](../bench/utils/link/Spec/LinkSpec.dfy) relates the initial and final filesystems by
`CreateHardLinkSpec`. The postcondition of the call gives this relation directly, and its error selects the
diagnostic and the exit status. The operation's inode and link-count effects come from its IO contract.

## ln

### Implementation

[`Prepare`](../bench/utils/ln/Impl/LnCore.dfy) handles help, version and a missing operand. With two operands,
`LinkAsCore` first makes the link at the second operand, as GNU does, and links into that operand only if the call
fails because the name exists, is no directory or is invalid, and the name is a directory or a link to one. With one
operand, or three or more, `LinkAll` links each source into the directory in order; three or more operands need the
last one to be a directory. `LinkInsideCore` names a link after the last component of its source (`BaseOf`,
`PrefixOf`), and `Diagnose` picks the line for a refused call. For a hard link it looks at the source after the
failure. Symbolic links store the source text.

### Proof idea

[`PreparedSpec`](../bench/utils/ln/Spec/LnSpec.dfy) states the run as a sequence of `Creation` values, one for each
link, with the file system before and after, the errno and the diagnostic. `Links` chooses the form by the number of
operands, `LinkInside` and `LinkAs` bind each creation to the link contract, and `Diagnosed` to its line. The run
report has one diagnostic part for each creation and status 1 if any of them is not empty. Core proves these
relations directly, and [`ReportImpliesSpec`](../bench/utils/ln/Proof/LnProof.dfy) only joins the report with the
shared [`Emitted`](../bench/core/Emission.dfy).

## ls

### Implementation

[LsCore.Prepare](../bench/utils/ls/Impl/LsCore.dfy) first judges the values of
`--block-size` and `--time` in command-line order and ends the run at the first one
that GNU refuses. `ListRun` settles the time style, the field, the sort order and the
units from the options and the environment. `ListOperands` looks at every operand,
sorts them and lists those that are not directories; `ListDirectory` then opens a
directory, reads its names to the end, asks for a status where the display or the
order needs one, sorts, and renders. With `-R` it lists the subdirectories in the same
way and keeps the identities of the directories above, so that a cycle is reported
and the recursion ends. Names are resolved by the calls that start at the working
directory itself (`GetFileStatusAtCwd`, `OpenDirAtCwd`, `ReadLinkAtCwd`), so `ls`
also works in a removed one.

### Proof idea

[LsSpec.Listed](../bench/utils/ls/Spec/LsSpec.dfy) relates a directory name to the
report of its listing: the names that the reads gave, one status answer for each
name that needs one, an order of these entries, and one write for each line.
`Listing` does the same for the operands, and `Child` connects a directory to the
listings below it. The answers of the calls are those of the IO contracts for the
live directory calls, made from a state that differs from the one at the start only
in what opening directories has added, so the relation does not count calls.
[LsProof](../bench/utils/ls/Proof/LsProof.dfy) shows that opening, reading and closing
one directory keeps that state, that the order of entries is a strict order, which
makes the merge sort of the Core correct, and that a SIZE has one reading. [LsCalendar](../bench/utils/ls/Proof/LsCalendar.dfy) turns seconds into the
calendar date that [LsTime](../bench/utils/ls/Spec/LsTime.dfy) states.

## mkdir

### Implementation

[`CreateAll`](../bench/utils/mkdir/Impl/MkdirCore.dfy) calls `CreateDirectory` once for each
operand, in order, with mode `0777`; the IO contract applies the umask. `Create` makes the part
of the report for one operand: the diagnostic of a failed call or, with `--verbose`, the name of
the created directory. A later failure keeps the directories that were created before it.
`Prepare` handles help, version and a missing operand.

### Proof idea

[`Creations`](../bench/utils/mkdir/Spec/MkdirSpec.dfy) connects the file systems before and
after each call by the directory-creation contract, and `RunReport` states one part for each
operand and the status.
[`ExtendCreations`](../bench/utils/mkdir/Proof/MkdirProof.dfy) adds one call to the chain as the
loop goes on.

## mkfifo

### Implementation

[`Choose`](../bench/utils/mkfifo/Impl/MkfifoCore.dfy) decides the permission bits before any
operand: `0666` without `-m`, else the value of the octal or symbolic MODE, which
[`ParseMode` and `ComputeMeaning`](../bench/utils/mkfifo/Impl/MkfifoModeCore.dfy) parse and
evaluate with loops. A MODE that sets other bits than permissions is refused. `CreateAll` then
calls `MakeFifo` for each operand, which creates the FIFO and, with `-m`, sets its permissions.
A failure does not end the run and keeps earlier effects, including a FIFO whose permission
change fails. Security-context options remain outside the
[documented scope](../bench/utils/mkfifo/mkfifo.md).

### Proof idea

[`ModeDenotes`](../bench/utils/mkfifo/Spec/MkfifoSpec.dfy) describes valid MODE strings through
abstract expressions, their `Render` text and their `Meaning`, and `Chooses` says which bits or
which diagnostic a MODE gives.
[`ParseModeOfRender` and `ParseModeRenders`](../bench/utils/mkfifo/Proof/MkfifoModeProof.dfy)
connect the parser to that grammar in both directions. `Creations` requires connected file
systems and one outcome for each operand, and `OperandPart` says what an outcome prints.
[`ExtendCreations`](../bench/utils/mkfifo/Proof/MkfifoProof.dfy) adds one operand to the chain.

## mv

### Implementation

[`Run`](../bench/utils/mv/Impl/MvCore.dfy) checks the operands in GNU's order. With two operands and no `-t` or
`-T`, `MoveTwo` first renames to a free name (`RenameNew`, which looks at both names and then renames) and only then
asks whether the second operand is a directory. `MoveInto` moves the sources into a directory one after another and
keeps what each one did; a later source is checked against it. GNU keeps that directory open, so `Reach` first
chooses the path that stands for it: the operand where `GoesDown` finds no symbolic link and no `..` in it, and
otherwise its physical path; messages name the files with the operand. `Handle` takes one source after the first
rename: it looks at both names, and for an existing destination `Replace` decides whether the two are one file
(`Judge`), whether `-n` or `-u` leaves it, and whether `-b` moves it aside (`BackUp`, `MoveAside`; a numbered backup
lists the directory). `Place` renames the source, or links the destination to where an earlier hard link of it went
(`HardLink`, which replaces through a free temporary name). Before a backup, `Crosses` asks with a rename that cannot
succeed whether the source is on another file system, so that nothing changes in that unsupported case; where only
the rename after the backup finds two file systems, `Restore` brings the backup back.

### Proof idea

[`PreparedSpec`](../bench/utils/mv/Spec/MvSpec.dfy) states the run as a sequence of `Outcome` values, one for each
source, over successive file systems. `Reaches` states which path stands for the target directory and `Shown` how a
message names a file in it. `Step` is one source: `RenamedNew` for the first rename and `Handled` for what
follows, split into the cases above, each bound to the contract of one rename, link or unlink call. What a later
source depends on is in the history of outcomes (`JustCreated`, `Remembered`). Core has one method for each of these
relations and proves it directly; [`MvProof`](../bench/utils/mv/Proof/MvProof.dfy) has the facts about decimal
numbers, path splitting and the report, and `ReportImpliesSpec` joins the report with the shared
[`Emitted`](../bench/core/Emission.dfy).

## rm

### Implementation

[`RemoveOperands`](../bench/utils/rm/Impl/RmCore.dfy) removes the operands one after another.
`Remove` takes the status of a name without following a link and either unlinks it or handles the
directory: it refuses it, removes it as it is, or lists it and lets `Empty` remove every listed
name before the directory itself. `ReadDirectory` reads a listing to its end and closes it before
anything below is removed. `Excise` makes the unlink or rmdir call and builds its line. A command-line
error reaches `Prepare` as a mode of the command, because GNU looks for a file that was read as an
option before it prints (`FindHint`).

### Proof idea

[`PreparedSpec`](../bench/utils/rm/Spec/RmSpec.dfy) states the run as one tree of removals for each
operand. `Visited`, `Entered` and `Emptied` say which calls a tree holds, `Listing` which names a
directory gave, `Excision` binds a call to the removal contract and its line, and `Linked` connects
the file systems. A node records whether it failed and whether the directories above it have to
stay: GNU keeps them after a failed removal or a mount point, but not after a traversal failure.
The recursion ends because every directory adds its identity to the set of its ancestors, and
removals add no identity (`RemovalKeys` in [`RmProof`](../bench/utils/rm/Proof/RmProof.dfy)).

## rmdir

### Implementation

[`RemoveOperand`](../bench/utils/rmdir/Impl/RmdirCore.dfy) removes an operand and, with `-p`,
then the parents that the text of its path names, for as long as the removals succeed. `Remove`
makes one call: with `--verbose` it announces the removal, and for a failure that
`--ignore-fail-on-non-empty` does not hide it builds GNU's diagnostic. `IgnoreFailure` lists the
directory for the errors that leave this open, and `FailureDiagnostic` finds out for a path with
a trailing slash whether it names a link that is not followed. `RemoveAll` joins the calls of all
operands.

### Proof idea

[`PreparedSpec`](../bench/utils/rmdir/Spec/RmdirSpec.dfy) states the run as a sequence of calls,
split into one chain for each operand. `OperandRemovals` says which calls a chain holds, `Linked`
connects the file systems, and `Called` binds each call to the removal contract and its
diagnostic. [`Done` and `DoneExtend`](../bench/utils/rmdir/Proof/RmdirProof.dfy) keep these
facts as the operands are done, and `DoneImpliesPrepared` gives `PreparedSpec`. Listing a
directory leaves the handle map as it was. An ignored failure does not make the run fail, but it
ends the chain.

## stat

### Implementation

[StatCore.Format](../bench/utils/stat/Impl/StatCore.dfy#L218) cuts the bytes of the format into
pieces once and looks for the first directive that GNU refuses or that the benchmark leaves out. A
left-out directive refuses the run. Otherwise
[ListFiles](../bench/utils/stat/Impl/StatCore.dfy#L151) requests one status per operand with the chosen
symlink-following policy, prints the pieces with its fields, and collects the parts of one report: a
newline after each FILE, a diagnostic for a FILE without a status, and at a refused directive the pieces
before it and GNU's diagnostic, which ends the run.

### Proof idea

[StatSpec.CutAt](../bench/utils/stat/Spec/StatSpec.dfy#L199) says that the format is a row of pieces,
each a literal byte or a directive as long as GNU reads it, and
[FileParts](../bench/utils/stat/Spec/StatSpec.dfy#L307) says what one FILE adds for the answer of some
status call on it. [Listed](../bench/utils/stat/Spec/StatSpec.dfy#L321) puts these answers in operand
order and says how far the run gets. The loops of Core keep these statements for the operands done, so
[StatProof.ReportImpliesSpec](../bench/utils/stat/Proof/StatProof.dfy) only has to connect the report to
its emission.

## touch

### Implementation

[`ScanChecks`](../bench/utils/touch/Impl/TouchCore.dfy) judges the `-t` texts and `--time` words in order, as
GNU does while it reads options. `FindSource` then takes the time source: `-t`, the reference file with or
without `-d`, `-d`, or the clock. `ReadDate` asks the pinned gnulib parser. `RunSource` checks the operands
and `TouchFiles` handles them in order. `TouchStdout` sets the times of standard output for `-`. `TouchPath`
opens the file, creating it unless `-c` or `-h` is given, sets the times by name, and names the failure after
the open if the open explains it and after the time call otherwise. A failure does not stop the run.

### Proof idea

[`SourceOf`](../bench/utils/touch/Spec/TouchSpec.dfy) relates the options to the time source, with
`DateReading` and `StampReading` as the parser's answers. `PathDone` states one file as the open, the time
call and the diagnostic, `StdoutDone` states the standard output, and `FilesDone` chains the files through
the file system and the times of standard output.
[`ExtendChain`](../bench/utils/touch/Proof/TouchProof.dfy) adds one file to that chain as the loop goes on.
The native date parser and the timestamp calls are trusted observations.

## truncate

### Implementation

[`ScanSizes`](../bench/utils/truncate/Impl/TruncateCore.dfy) reads the `--size` texts and judges them
in order, as GNU does while it reads options. `EndsEarly` judges them on its own, because a release
withholds Core. `Prepare` then handles help, version and the checks of the command line. With
`--reference`, `ResizeByReference` reads the status of the reference file first and refuses one that
is not a regular file. `Open` opens or creates each file, or skips a missing one with `--no-create`,
and `SetSize` reads the status if the size is in blocks or relative to the file, computes the new size
and truncates. A truncation that is refused with
`EACCES` is no failure if the status of the file then shows that size, as when a new file that its owner
may not write is to have size 0. A size relative to a FIFO ends in GNU's `cannot get the size of`. A failure
does not stop the run.

### Proof idea

[`ReadSize`](../bench/utils/truncate/Spec/TruncateSpec.dfy) gives the modifier, sign and value of one
size text, and `VerdictAt` says which texts GNU refuses. `WantedSize` is the arithmetic of the six
modifiers. `FileDone` states one file as the open, the status and the truncate call with their results
(`Truncated` adds the status that is read after a refused truncation), and `FilesDone` chains the files
through the file system.
[`ExtendChain`](../bench/utils/truncate/Proof/TruncateProof.dfy) adds one file to that chain as the
loop goes on. Opening comes before sizing, so a later failure keeps a file that was created.

## unlink

### Implementation

[`Prepare`](../bench/utils/unlink/Impl/UnlinkCore.dfy) handles help, version and a wrong number
of operands, and otherwise calls `UnlinkPath` once. Success prints nothing; a failure prints the
quoted path and the errno text with status 1.

### Proof idea

[`PreparedSpec`](../bench/utils/unlink/Spec/UnlinkSpec.dfy) ties the report and the file system
to the outcome of that one call (`UnlinkResult`, from `UnlinkPathSpec`). `Prepare` proves it
directly, and [`ReportImpliesSpec`](../bench/utils/unlink/Proof/UnlinkProof.dfy) only joins it
with the shared [`Emitted`](../bench/core/Emission.dfy). Inode removal and hard-link semantics
are in the IO contract.
