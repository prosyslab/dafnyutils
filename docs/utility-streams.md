# Stream utility implementations and proofs

This companion to the [utility guide](utility-guide.md) explains the algorithms
and central specifications for the stream utilities. Each section describes the
repository's modeled behavior; the guide explains the shared entrypoint and IO
trust boundary. These are source-reading notes, not a new verification result.

## base64

### Implementation

[`Prepare`](../bench/utils/base64/Impl/Base64Core.dfy) refuses the first bad `-w` value, then answers `--help`,
`--version` or a second operand, and otherwise lets `Run` read the input and `Convert` it. Encoding cuts the data
into groups of three bytes, writes four alphabet characters for each and cuts the text into lines. Decoding keeps
the bytes that GNU reads (no newlines; with `-i` only alphabet characters and `=`), decodes quartet after quartet
and writes what the first characters that are no quartet still give. After a failed read only the filled input
buffers of 4096 bytes and their whole quartets are decoded.

### Proof idea

[`Encoded`, `Wrapped` and `Decoded`](../bench/utils/base64/Spec/Base64Spec.dfy) say that the data or the text is a
concatenation of groups, lines or quartets and that the output is the concatenation of what each of them gives.
The loops of the core build both sequences side by side, so the methods prove these predicates directly. The
report has the converted bytes and at most one diagnostic;
[`ReportImpliesSpec`](../bench/utils/base64/Proof/Base64Proof.dfy) is then immediate.

## cat

### Implementation

[`TakeInputs`](../bench/utils/cat/Impl/CatCore.dfy) reads the operands in order, except one that is also
the output file. `Render` walks once over the concatenated data and keeps the number of numbered lines, so line
numbers and squeezed lines continue from one operand to the next. `RenderInputs` makes one part of the report
for each operand: its data, then the diagnostic of a failed read. Without options that change the text,
`Render` returns the data itself.

### Proof idea

[`PrintedByte`](../bench/utils/cat/Spec/CatSpec.dfy) says what is printed for one byte position of the whole
input: nothing for a squeezed line, a line number before a numbered line, and the visible form of the byte. The
line number is the number of numbered positions up to this one. The proof keeps this set in the loop invariant
([`NumberedBeforeNext`](../bench/utils/cat/Proof/CatProof.dfy)) and shows that the texts around operand `i`
add up to the whole input (`DataAround`).

## comm

### Implementation

[`Run`](../bench/utils/comm/Impl/CommCore.dfy) reads FILE1, splits it into lines, and reads FILE2
unless the read of FILE1 failed before it gave a line.
[`Walk`](../bench/utils/comm/Impl/CommCore.dfy) merges the two lists: each step takes the lower of the two
next lines, or both, writes the row, and compares the lines that GNU compares at this step, which gives the
places of the two warnings.
[`Merge`](../bench/utils/comm/Impl/CommCore.dfy) joins the rows between these places into single writes,
so a long input gives a report of a few parts. A failed read ends the run with the diagnostic of the file. A
failed close keeps all rows, as GNU closes the files after the merge, and drops the total line.

### Proof idea

[`CommSpec.Merged`](../bench/utils/comm/Spec/CommSpec.dfy) says that there is one column choice for each
row, and that each choice takes the lines that are next after the rows before it
([`Takes`](../bench/utils/comm/Spec/CommSpec.dfy)). [`Warning1At`](../bench/utils/comm/Spec/CommSpec.dfy)
names the first row after which the check of a file fails.
[`Compared`](../bench/utils/comm/Spec/CommSpec.dfy) builds the report from the rows, these two places and
the reads, and tells a failed read ([`ReadingFails`](../bench/utils/comm/Spec/CommSpec.dfy)) from a failed
close ([`ClosingFails`](../bench/utils/comm/Spec/CommSpec.dfy)). `Walk` keeps these three predicates for the
rows so far; `AddRow`, `AddWarning1` and `AddWarning2` extend them by one row.

## csplit

### Implementation

[`Prepare`](../bench/utils/csplit/Impl/CsplitCore.dfy) checks the `-n` values, the operand count and
the line-number patterns, and reads them all before it touches a file. `Run` finds out whether the
input is one of the outputs, reads the input completely and splits it. `WritePieces` writes the pieces
in order and stops at the first failure; `RemoveCreated` then removes the files that the run created,
the newest first. The status of a name against the identity of the input decides two cases that GNU
reaches because it reads while it writes: if `xx00` is the input, GNU truncates it before it reads, so
the data is empty. If the input is a later output, GNU truncates it when it creates that output and gets
no more of it. `LastBuffer` follows GNU's buffers to the one that reaches the end of the data; if the
piece of that output starts before it, GNU loses data and the utility refuses the run.
This slice covers line numbers, not regular expressions or repeat counts.

### Proof idea

[`PreparedSpec`](../bench/utils/csplit/Spec/CsplitSpec.dfy) relates the arguments, the files and the input
to one report of everything that the run prints. `PatternsRead` describes the accepted patterns and the
diagnostic of the first other one, and `Warned` the warnings for a repeated number. `Split` cuts the data
where lines start, by newline counts, and `Written` and `Removed` chain the file system through the writes
and removals. `Buffer` says where the buffers of GNU start and how far it has read with each, which `Loses`
needs for an input that is also an output. `Printing` gives the order of counts and diagnostics, which
decides the reason that a full standard output gets. The
[proof](../bench/utils/csplit/Proof/CsplitProof.dfy) has the facts about numerals, line starts and cuts that
the loops of the core use.

## cut

### Implementation

[`ParseList`](../bench/utils/cut/Impl/CutCore.dfy) reads the LIST from left to right, keeps a range for each item and
stops at the first thing that is wrong. `SplitLines` cuts the data at the line terminator, and `CutLine` copies the
bytes of a line whose position is in a range, or in none with `--complement`, with the output delimiter between the
ranges.

### Proof idea

[`CutSpec`](../bench/utils/cut/Spec/CutSpec.dfy) says for each position of the LIST whether GNU refuses it there, and
the first such position gives the message. A position is named if some item of the LIST holds it in its range, and a
line gives for each of its bytes nothing, the byte, or the delimiter and the byte. The reader keeps these facts for
the part that it has read, and [`Holds`](../bench/utils/cut/Proof/CutProof.dfy) relates its ranges to the items.

## dd

### Implementation

[`DdCore`](../bench/utils/dd/Impl/DdCore.dfy) receives the operand texts from the shared
command-line reader. `ReadOperand` reads one operand as GNU does: its name, its number with suffixes
and `x` factors, or its list of symbols. `Scan` stops at the first operand that GNU refuses and then
looks for conflicts. After that `FindRefusal` names the first operand that the benchmark leaves out.
`Configure` takes the block sizes and the count from the last operand that gives each and collects
the symbols of every `conv=` and `iflag=`. `Copy` moves standard input to standard output: one
bounded read for each input block, or reads until the block is full with `iflag=fullblock`; then
padding, case conversion and byte swapping, and the writes. A failed write ends the input. A closed
standard input or output is also reported when GNU would fail to close it. With a byte count and a
closed standard input the run ends before the copy, where GNU fails to set the flags of its input.

### Proof idea

[`DdSpec`](../bench/utils/dd/Spec/DdSpec.dfy) states the operand syntax as relations on texts
(`Parts`, `FactorOf`, `NumberRead`, `OperandRead`, `Configured`) instead of running a second
parser, so an operand that is read differently fails to verify. The lemmas of
[`DdProof`](../bench/utils/dd/Proof/DdProof.dfy) show that a text has one division at a
separator and therefore one reading. `Copied` relates each output byte to its source position
and constrains the blocks read (`InputPartition`) and the writes (`OutputPartition`), including
the prefix that a failed write committed and the choice between GNU's two write diagnostics.
The shared `ReadStdinChunk` contract supplies one bounded read, with no trusted padding,
conversion or block counting.

## expand

### Implementation

[`Prepare`](../bench/utils/expand/Impl/ExpandCore.dfy) reads the tab lists of the options
first (`ReadTabLists`, `ReadTabList`, one pass over each list) and ends at the first list that
GNU refuses. Then it handles help and version, and then the checks that GNU makes after the
options. `ReadInputs` reads the inputs and `Render` converts them in order as one stream:
`ExpandData` keeps the display column and, for `-i`, whether the open line has had only
blanks, also across operands. A converted tab becomes spaces up to `NextStop`, a backspace
goes back one column but not below zero, and a newline starts a new line. A failed read keeps
the text converted from the bytes that were read and adds a diagnostic.

### Proof idea

[`ExpandSpec`](../bench/utils/expand/Spec/ExpandSpec.dfy) states a tab list by the entries
and messages at its positions (`EntriesBefore`, `Findings`), the tab stops by `StopsOf` and
`NextStop`, and the output by `Expanded`, in which each byte is written according to the
column of the open line before it (`Written`, `Column`). The Core loops keep these relations
as invariants. `Scanned`, `ListEntriesNext` and `ExpandedNext` of
[`ExpandProof`](../bench/utils/expand/Proof/ExpandProof.dfy) say what one more character,
list and input byte add.

## fold

### Implementation

[`Prepare`](../bench/utils/fold/Impl/FoldCore.dfy) reads the widths in order (`ParseWidth`),
ends at the first that GNU refuses and then handles help and version. `Render` folds each
input by itself. `TextBefore` takes the bytes before the first `0xff` byte, which GNU takes
for the end of an input, and `FoldText` cuts them into screen lines with `NextScreen`.
`NextScreen` goes on until a byte would pass the width, keeps at least one byte and with `-s`
folds after the last blank that fits; the bytes behind that blank are measured again on the
next screen line. With `-b` every byte takes one column; otherwise `Step` has the rules for
tab, carriage return, backspace and NUL, and the width that a backspace goes back carries over
to the next input. A failed read keeps the folded text of the bytes that were read.

### Proof idea

[`FoldSpec`](../bench/utils/fold/Spec/FoldSpec.dfy) states the result as a cut of the text
into screen lines (`ScreenLines`). Each `ScreenLine` takes the longest start of the rest of
its input line that fits (`LongestFit`), or with `-s` the start up to the last blank in it
(`FirstCount`), with the columns given by `Measure`. `Folded` puts a newline behind every
screen line that does not end an input line, except behind the last one. `NextScreen` proves
one screen line and `FoldText` the cut;
[`FoldProof`](../bench/utils/fold/Proof/FoldProof.dfy) holds the facts about joining screen
lines.

## head

### Implementation

[`Prepare`](../bench/utils/head/Impl/HeadCore.dfy) reads the old first argument and the counts with loops, then
reads all operands in order (`ReadInputs`) and makes two writes for each one (`Render`): its header with the
selected data, and its diagnostic. A count of zero, or "all but" the largest count, only opens a file. For "all
but the last" GNU first asks for the status of standard input, so a closed one is reported by that call.
`Select` takes a byte prefix, or cuts the data after the end of a record that `RecordEnds` found in one pass.

### Proof idea

[`HeadSpec`](../bench/utils/head/Spec/HeadSpec.dfy) says what is printed as one relation: `CountValue` gives the
number that a count text stands for, `Selected` cuts the data of an input after the wanted number of records
(`RecordsOf`) or bytes, and `RunReport` puts the headers, data and diagnostics of the operands together. The
loops establish these relations directly. [`HeadProof`](../bench/utils/head/Proof/HeadProof.dfy) only adds the
arithmetic of clamping a count and the split of a concatenation at a record.

## join

### Implementation

[`ScanArgs`](../bench/utils/join/Impl/JoinArgsCore.dfy) goes through the arguments once, keeps what they have set
and returns the first refusal. [`ReadLines`](../bench/utils/join/Impl/JoinDataCore.dfy) splits a file into lines and
fields, and `MakeTiles` groups the lines with one key. [`MergeFiles`](../bench/utils/join/Impl/JoinPlanCore.dfy)
finds for each file the line that GNU warns about and the read that ends the run, collects the output of the blocks
and cuts it where the warnings come.

### Proof idea

The arguments are a sequence in command-line order, and
[`JoinArgsSpec`](../bench/utils/join/Spec/JoinArgsSpec.dfy) says for each position what GNU refuses there, which
earlier operand it takes as the value of `-o`, `-j1` or `-j2`, and which two operands are the files. The data is
described in [`JoinDataSpec`](../bench/utils/join/Spec/JoinDataSpec.dfy): the lines are the data cut at the
delimiter, the fields the line cut at blanks or at the `-t` byte, and the blocks cover both files with whole runs of
lines that share a key. [`JoinSpec`](../bench/utils/join/Spec/JoinSpec.dfy) orders the reads of GNU by stages: the
first lines, the header, then the lines behind each block. A warning, a failed read and a fatal disorder are
properties of one read, and the report holds the output printed before each of them. The loops of the scanner and of
the plan keep these relations for a prefix of the arguments and of the lines.

## nl

### Implementation

[`Prepare`](../bench/utils/nl/Impl/NlCore.dfy) first ends the run if the command line has a bad value or
option: it prints all of them, as GNU reads on after each. Otherwise it reads all inputs, splits each into
lines and rejects the run if one of them is a logical page delimiter. `NumberInputs` numbers the lines of
all inputs with one counter and prints the lines of an input before its read error.

### Proof idea

The [specification](../bench/utils/nl/Spec/NlSpec.dfy) describes each input as a list of lines
(`InputLines`): `LinesOf` joins them back to the data, and after a failed read an unterminated last line is
dropped. `OutputLine` is what one line gives: its number is one more than the count of numbered lines before
it (`NextNumber`). `Numbered` is the output of one input, and `NumberedReport` puts its read error after it.
The bad values and command-line errors stay in the command in their order, and `Complaint` says which line
each one gives. The implementation keeps the next number in a variable; `NextNumberSnoc` in
[NlProof](../bench/utils/nl/Proof/NlProof.dfy) shows that it is the number that the specification counts.

## paste

### Implementation

[`Prepare`](../bench/utils/paste/Impl/PasteCore.dfy) splits the delimiter list into tokens and ends the run,
before any input is read, if the list ends in an unfinished backslash. It then looks up what is behind standard
input. In parallel mode it takes the FILE operands in order and stops at the first one that cannot be opened;
standard input is not read in that case, nor if it is closed while the operands name both a file and `-`. A
FILE operand beside `-` that a status call shows to be the pipe or terminal of standard input is only opened;
every other one is read. Then it reads standard input once for each `-` operand and each such name, in operand
order, gives the lines of the `-` operands to them in turn and builds one output line for each line of the
longest input. With `-s` it reads one operand after another and builds one output line for each operand that
could be opened.

### Proof idea

The [specification](../bench/utils/paste/Spec/PasteSpec.dfy) describes the inputs as line lists. `LinesOf`
fixes the lines of some data by joining them back with their terminators, `Share` says which lines of standard
input belong to one `-` operand and `Row` is one output line: a line of every input with the delimiters between
them, which start again after the last one (`Joined`). `MergedReport` puts the read error of an input before
the output line at which the input ends, because that order decides the last line after a failed write.
`ParallelRun` and `SerialRun` say which inputs are read and what a closed standard input changes;
`NamesStdinStream` says when a FILE operand is standard input under another name and `InOperandOrder` which
read each operand gets. The implementation builds each list with a loop whose invariant is the definition for
the elements done so far.

## sum

### Implementation

[`Prepare`](../bench/utils/sum/Impl/SumCore.dfy) reads the operands in order (`ReadInputs`), and `Render`
makes one write for each: the line with the checksum, the block count and the name, or the diagnostic of a
failed read. `BsdChecksumOf` (the default, `-r`) and `SysvChecksumOf` (`-s`) compute the checksum. If standard
input was an operand and was never open, a last diagnostic says so, as GNU finds out when it closes it.

### Proof idea

[`PreparedSpec`](../bench/utils/sum/Spec/SumSpec.dfy) ties the report to the reads in order (`InputsRead`)
and to `RunReport`. `SysvChecksum` is the byte total folded into 16 bits, and `BsdChecksum` asks for the
sequence of rotated partial sums; the loops keep these as invariants. `sum` writes line by line, so its
failed write is of the kind `ByLine`.

## tail

### Implementation

[`Prepare`](../bench/utils/tail/Impl/TailCore.dfy) reads the old first argument and the counts with loops.
`ReadInputs` reads the operands up to the first one that ends the run, and `Render` makes two writes for each:
its header with the selected data, and its diagnostic. GNU ends the run at a failed read while it copies the
rest of an input, so counting bytes from the start ends it at any failed read, and from the end at a directory.
GNU does so at a directory only if it can seek to its end; [tail.md](../bench/utils/tail/tail.md) names the
difference. A count that can print nothing opens no file.
`Select` takes a byte range, or cuts the data after the end of a record that `RecordEnds` found in one pass.

### Proof idea

[`TailSpec`](../bench/utils/tail/Spec/TailSpec.dfy) says what is printed as one relation: `CountValue` gives the
number that a count text stands for, `FromStart` whether a `+` was given, `Selected` cuts the data of an input
after the left-out records (`RecordsOf`) or bytes, `EndsRun` names the failure that stops the run, and
`RunReport` puts the headers, data and diagnostics of the operands together. The loops establish these
relations directly. [`TailProof`](../bench/utils/tail/Proof/TailProof.dfy) only adds the arithmetic of clamping
a count and the split of a concatenation at a record.

## tee

### Implementation

[`Prepare`](../bench/utils/tee/Impl/TeeCore.dfy) reads standard input once and writes or, with
`-a`, appends the bytes that it got to each operand in order (`WriteOutputs`). A failed file
does not stop the others, and a failed read does not stop the writes. `ErrorLines` sorts the
diagnostics of the failed outputs by the step that failed, opening, writing or closing, which
decides where GNU prints them. `PrintCopy` writes the bytes to standard output and then the
diagnostics. The files are written before, so a failed stream does not undo them. `RunCore`
handles help and version with `PrintText`.

### Proof idea

[`PreparedSpec`](../bench/utils/tee/Spec/TeeSpec.dfy) connects the file systems before and
after each write by the write or append contract (`FileWritten`) and states the diagnostics of
each step (`OutputErrors`). `Copied` states the two streams: the open errors, the line of a
failed standard output and then the other diagnostics. The Core loops keep these facts as
invariants, and `OutputErrorsNext` of
[`TeeProof`](../bench/utils/tee/Proof/TeeProof.dfy) adds one output to the diagnostics.

## tr

### Implementation

[`ReadOperands`](../bench/utils/tr/Impl/TrCore.dfy) reads STRING1 and then
STRING2 as GNU does. `Unquote` replaces the escapes of an operand and collects
their warnings, and `ReadConstructs` expands the ranges; `LeftOutAt` of the
specification recognizes the bracket constructs that are not modeled, and a
reversed range ends the reading. `Filter` deletes or translates with a table of 256 bytes and then
squeezes. `Prepare` checks the operand count first and reads standard input only
when both sets are accepted.

### Proof idea

[`PreparedSpec`](../bench/utils/tr/Spec/TrSpec.dfy) states the warnings and sets
with `OperandsRead`: `Unquoted` cuts an operand into escapes, and `Constructs`
cuts the result into ranges and single bytes. The output is stated by relations.
`Deleted` and `Squeezed` name the places of the input that stay, `Image` gives
the byte of STRING2 for the last place of a byte in STRING1, and `Filtered`
joins them. The loop invariants in
[`TrProof`](../bench/utils/tr/Proof/TrProof.dfy) keep these witnesses: the
cuts of each pass, the table after each place of STRING1, and the kept places.

## tsort

### Implementation

[`Tokenize` and `BuildGraph`](../bench/utils/tsort/Impl/TsortGraphBuildCore.dfy) split
input into pairs, register every distinct name, and retain duplicate edges in
reverse input order. [`SortGraph`](../bench/utils/tsort/Impl/TsortCore.dfy) starts
with zero-indegree vertices in byte order and uses a FIFO queue for vertices
released later. Each emitted vertex is one write to standard output.
When the queue is empty but vertices remain,
[`BreakStalledCycle`](../bench/utils/tsort/Impl/TsortCycleCore.dfy) selects GNU's cycle,
removes one edge occurrence, writes the loop to standard error and resumes the sort.

### Proof idea

[`SortCertificate`](../bench/utils/tsort/Spec/TsortSpec.dfy) says which sequences of
emitted names and cut loops GNU produces: it relates vertex ranks, edge-removal
ranks, release order and selected cycles.
[`SortReport`](../bench/utils/tsort/Spec/TsortSpec.dfy) asks for one part for each
of these events and one for a failed close. The queue, step and cycle models that
the proof needs are in [`Proof/`](../bench/utils/tsort/Proof/); they record a
finite sequence of emission and cut events while the core runs, and
[`Certificate`](../bench/utils/tsort/Proof/TsortProof.dfy) turns that sequence into
the certificate. A failed open or read and an odd number of tokens are reports with
one diagnostic.

## uniq

### Implementation

[`SplitLines`](../bench/utils/uniq/Impl/UniqCore.dfy) cuts the data at newlines and drops the unfinished last
line if the read failed. `Key` leaves out the fields of `-N` and folds ASCII case for `-i`, `Heads` collects
the lines whose key differs from the one before, and `Filter` writes one text for each group. After a failed
read, `-c`, `-d` and `-u` do not write the last group, as GNU had not reached its end.

### Proof idea

[`Filtered`](../bench/utils/uniq/Spec/UniqSpec.dfy) takes the lines, one key for each line, the group heads and
one text for each group as witnesses, and the output is the texts joined. The loops keep these witnesses in
their invariants. The only lemmas are about one more line at the end of the data
([`TerminatedAppend`](../bench/utils/uniq/Proof/UniqProof.dfy)) and about the field ends passed by one step of
the field loop (`OneMoreField`).

## wc

### Implementation

[`Prepare`](../bench/utils/wc/Impl/WcCore.dfy) handles help and version. Otherwise
`ReadInputs` reads every input in order, `WidthOf` takes the number width from the status of
every input, and `Render` makes the line of counts and the diagnostic of each input, the total
line for several operands and the diagnostic of closing a standard input that was never open.
`CountData` goes once over the bytes of an input and counts newlines, word starts, bytes and
the widest line. A character is a byte, and `Separator` and `NextColumn` say which bytes end a
word and how they move the column. Without a selected count wc shows lines, words and bytes.
An input that cannot be opened has only a diagnostic; one whose read or close fails later also
has a line with the counts of the bytes that were read. wc ends at the first line of counts
that it cannot write.

### Proof idea

[`PreparedSpec`](../bench/utils/wc/Spec/WcSpec.dfy) ties the report to the reads in order
(`InputsRead`), to the number width (`NumberWidth` over `StatusOf`) and to `RunReport`.
`Counted` gives the counts of one input as the sizes of the sets of newline and word-start
positions and the largest of the columns, `InputWrites` its line and diagnostic, and `Totals`
the total line. The Core loops keep these relations as invariants; `CountNext` and `SumNext`
of [`WcProof`](../bench/utils/wc/Proof/WcProof.dfy) add one byte to the sets and one value to
a sum.
