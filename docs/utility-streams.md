# Stream utility implementations and proofs

This companion to the [utility guide](utility-guide.md) explains the algorithms
and central specifications for the stream utilities. Each section describes the
repository's modeled behavior; the guide explains the shared entrypoint and IO
trust boundary. These are source-reading notes, not a new verification result.

## base64

### Implementation

[`TransformMethod`](../bench/utils/base64/Impl/Base64Core.dfy) either encodes groups of
three bytes into four alphabet characters with padding, then wraps the encoded
text, or filters the input and decodes groups of four characters. Without
ignore-garbage mode the filter removes newlines; with it, only alphabet characters
and `=` survive. Terminal decoding can return bytes together with an invalid-input
status. `TransformAfterReadMethod` treats an interrupted decode specially: it uses
completed input buffers and complete quartets, so a read failure does not imply
that every available partial byte is decoded.

### Proof idea

[`EncodeRelation`, `WrappedRelation`, and `DecodeRelation`](../bench/utils/base64/Spec/Base64Spec.dfy)
describe block arithmetic, line fragments, and valid blocks followed by a terminal
fragment. `KeptInputRelation` requires an ordered selection containing exactly the
bytes permitted by the filter. These relations specify both output and success,
including partial terminal output. In
[`TransformRelationImpliesSpec`](../bench/utils/base64/Proof/Base64Proof.dfy), separate
encoding, wrapping, filtering, and decoding refinements establish the appropriate
branch. The interrupted-read bridge adds the buffer-prefix restriction before
the input observation and command relations are composed.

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

[`CommRenderCore`](../bench/utils/comm/Impl/CommRenderCore.dfy) splits both inputs into
newline- or NUL-delimited records and compares records lexicographically by byte.
Its merge consumes the smaller leading record, or both equal records, and renders
the first-only, second-only, or common column. Suppressed columns change the
prefix delimiters; an optional totals row counts all three categories.
[`Prepare`](../bench/utils/comm/Impl/CommCore.dfy) reads the operands in order, rejects
unsorted successful inputs with no comparison output, and has a separate plan for
read failures that can preserve output from complete records before the failure.

### Proof idea

[`RecordPartition`, `BytesLess`, and `OutputRelation`](../bench/utils/comm/Spec/CommRenderSpec.dfy)
specify record boundaries, the first differing byte or proper-prefix ordering,
and the resulting merge fragments. A merge witness accounts for every consumed
record and its category count.
[`MergeWitnessForCore` and `OutputRelationForCore`](../bench/utils/comm/Proof/CommProof.dfy)
build those witnesses from the recursive merge and connect the comparison result
to byte ordering. Sortedness and failed-read lemmas establish the alternatives in
[`SpecCmd`](../bench/utils/comm/Spec/CommSpec.dfy), including its early-abort and partial
output cases.

## csplit

### Implementation

[`AnalyzeNumbers` and `SplitPlanFor`](../bench/utils/csplit/Impl/CsplitCore.dfy) validate
numeric line patterns and locate the corresponding byte cuts. The resulting
pieces are written in order to generated `xx` names, with byte counts on stdout
for successful writes. `WritePieces` stops on a write failure and attempts cleanup
while recursion unwinds; an out-of-range split similarly writes its planned
pieces before issuing the terminal diagnostic and cleaning up. Cleanup is an IO
operation that can itself fail, so failure does not promise restoration of the
original filesystem. This slice covers numeric patterns rather than regular
expressions or repeat syntax.

### Proof idea

[`LineCutRelation` and `PiecePartitionRelation`](../bench/utils/csplit/Spec/CsplitSpec.dfy)
describe cuts by newline counts and require pieces to partition the input.
`SplitPlanRelation` identifies the first out-of-range cut. `WriteTraceRelation`
adds ordered write attempts, byte-count output, and cleanup observations through
intermediate filesystem states, retaining partial-write effects.
[`SplitPlanRefines` and `WriteTraceSummaryRefines`](../bench/utils/csplit/Proof/CsplitProof.dfy)
connect the computed cuts and recursive writes to these witnesses. Separate
read-failure reasoning restricts partial stdin processing to complete input
records before the write/cleanup relation is applied.

## cut

### Implementation

[`CutData`](../bench/utils/cut/Impl/CutCore.dfy) divides input into newline- or
NUL-delimited records. It scans each record's one-based positions, retains those
in the range union or its complement, and optionally inserts output delimiters at
the specified selection-group boundaries. Every output record receives a record
terminator, including an unterminated final input record. The modeled byte and
character modes share byte semantics; field selection and locale-dependent
multibyte handling are outside this slice.

### Proof idea

[`SelectedIndexSequence`](../bench/utils/cut/Spec/CutSpec.dfy) requires strictly
increasing indices that contain every selected position and no others.
`RecordSelectionWitnessRelation` relates each retained byte and any preceding
output delimiter to its fragment. `DataSelectionRelation` combines that relation
with an input record partition and terminated output fragments. Much of the
selection argument lives beside the implementation in
[`SelectRecordSatisfiesRelation` and `DataSelectionSatisfiesRelation`](../bench/utils/cut/Impl/CutCore.dfy).
[`OutputPieceRefines` and `InputTraceCoreRefines`](../bench/utils/cut/Proof/CutProof.dfy)
then connect those results to ordered input reads, including partial stdin data
on a stream failure.

## dd

### Implementation

[`ReadBlock`, `FlushFull`, and `RunCore`](../bench/utils/dd/Impl/DdCore.dfy) copy finite
stdin to stdout with explicit `status=none`. A single bounded native read may
return a short prefix; full-block mode accumulates these reads locally. The
implementation applies ASCII case conversion, NUL padding and adjacent-byte
swapping, retaining an odd byte across input records. Separate input and output
block sizes and count limits determine when it reads and flushes. A failed
output stops further input consumption. File descriptors, seeking and timed
statistics are outside [this stream slice](../bench/utils/dd/dd.md).

### Proof idea

[`Transformed`, `InputPartition`, and `OutputPartition`](../bench/utils/dd/Spec/DdSpec.dfy)
relate each output byte to its source position and constrain input records,
native observations and output boundaries. They distinguish intermediate full
blocks from the final flush, including committed prefixes and GNU's diagnostic
choice on failure. Local append lemmas preserve those relations as blocks are
read and written. The final `RunCore` postcondition establishes `Spec`; the
shared `ReadStdinChunk` contract supplies only one bounded read, with no trusted
padding, conversion or block-count policy.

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

[`RenderData`](../bench/utils/head/Impl/HeadCore.dfy) selects a byte prefix or a record
prefix, either keeping the requested count or removing that many units from the
end. `Prepare` processes operands in order, adds headers according to the command
and earlier header-producing reads, and collects diagnostics while continuing to
later operands. `OutputPiece` preserves selectable data from stream failures and
file close failures; an ordinary failed file read contributes no output.

### Proof idea

[`RecordCountRelation` and `RecordSelectionRelation`](../bench/utils/head/Spec/HeadRecordSpec.dfy)
count delimiters plus a possible unterminated final record, then choose a cut
whose prefix has exactly the required number of records. Byte selection is a
direct length-bounded prefix relation in
[`HeadSpec`](../bench/utils/head/Spec/HeadSpec.dfy). The input trace specifies read
outcomes, headers, stdout/error fragments, and failure status in operand order.
[`RecordSelectionRelation` and `CoreInputTraceWitnessRelation`](../bench/utils/head/Proof/HeadProof.dfy)
connect the recursive record selection and accumulated operand results to those
cut and trace witnesses.

## join

### Implementation

[`Records`, `Tiles`, and `Render`](../bench/utils/join/Impl/JoinDataCore.dfy) split binary
input into records and fields, compare join keys and group equal-key runs. Each
matched pair of runs emits its Cartesian product in GNU order; unmatched runs
follow `-a`/`-v`, and field lists, filler, headers and NUL delimiters control the
rendered rows. [`JoinPlanCore`](../bench/utils/join/Impl/JoinPlanCore.dfy) accounts for
read-ahead when locating order warnings and the first fatal order error, so
previous output and diagnostic order remain observable.

### Proof idea

[`RecordCuts`, `Fields`, `Tiles`, and `PrintedRow`](../bench/utils/join/Spec/JoinDataSpec.dfy)
constrain exact input partitions, maximal key-match rectangles and every output
field. Row coordinates prescribe Cartesian ordering; output partitions prevent
missing or extra rows. `ReadLayout`, `FirstWarning`, and `FirstFatal` constrain
the warning/error positions independently of the implementation's scans.
The local algorithms construct these witnesses before the IO proof composes
reads and writes into the principal `Spec` contract. Key comparison, field
selection and warning policy add no native trust.

## nl

### Implementation

[`Prepare`](../bench/utils/nl/Impl/NlCore.dfy) normalizes each nonempty input by adding a
missing final newline, combines the inputs, and splits them into lines. It rejects
logical-page delimiter lines before rendering. `RenderLinesMethod` starts at one,
numbers lines selected by the body style, increments only for numbered lines,
and prefixes unnumbered lines with spaces. Number format and separator determine
the visible prefix. Regex body styles and logical-page processing are explicitly
unsupported in this slice.

### Proof idea

[`LinePartitionRelation`, `LineNumberRelation`, and `OutputWitnessRelation`](../bench/utils/nl/Spec/NlSpec.dfy)
describe the combined input's line partition, successive numbering values, and
one rendered fragment per line. `NormalizedInputRelation` separately captures
the newline added at each input boundary.
[`OutputWitnessRefines` and `InputTraceRefines`](../bench/utils/nl/Proof/NlProof.dfy)
connect the line-rendering witnesses and ordered read observations to these
relations. `PreparedSpecFromTrace` distinguishes normal rendering from the
delimiter-rejection branch, which retains input diagnostics but emits no numbered
output. The entrypoint passes the Core's ghost trace witnesses into that proof.

## paste

### Implementation

[`RenderParallel` and `RenderSerial`](../bench/utils/paste/Impl/PasteCore.dfy) render a
table of input records in two ways: parallel mode joins equal-index records from
all operands, substituting empty fields when an input is shorter; serial mode
joins each input's records into one output record. Delimiter escapes are decoded
and the delimiter list cycles between fields. Repeated stdin operands in parallel
mode receive alternating records from the combined stdin data via
`SelectStdinLines`. A blocking file-read failure suppresses parallel output;
serial mode can still render other readable entries. Other read errors can leave
partial records available and produce a failing status.

### Proof idea

[`EntriesForOutputRelation`](../bench/utils/paste/Spec/PasteSpec.dfy) specifies how
records are assigned to operands, including the stdin distribution.
`Output` is the canonical concatenation of the parallel or serial records:
fields, cyclic delimiters, missing fields, and record terminators determine the
exact bytes. `Join` supplies the common cyclic-delimiter rule. `LinesRelation`
fixes records by reconstructing the original bytes, with the trailing terminator
determined by the input. Stdin record assignment uses the preceding and total
`StdinCount`, without a position list. Delimiter decoding uses a partition into
literal and escape tokens;
`DelimiterValue` fixes either the decoded list or the trailing-backslash error.
`VisibleErrors` selects the first blocking diagnostic in parallel mode, or
concatenates diagnostics in operand order. `InputRelation` describes remaining
stdin by the number of stdin operands and combines their observed read data.
[`EntriesForOutputRefines` and `OutputRefines`](../bench/utils/paste/Proof/PasteProof.dfy)
establish the record assignments and exact output equality. Assembly witnesses
for delimiters and diagnostics remain in the proof module. `LinesRelationEquivalent`
proves equivalence with the former line-partition contract. Rendering proofs
connect Core directly to the canonical concatenations. `InputRefinement` relates
the implementation's stdin states and data partitions to the input relation,
preserving partial reads and failures.

## tail

### Implementation

[`RenderData`](../bench/utils/tail/Impl/TailCore.dfy) selects a suffix containing the
last requested bytes or records, or drops the units preceding a requested
one-based start position. [`RecordCuts`](../bench/utils/tail/Impl/TailRecordCore.dfy)
builds the record boundary list used to choose that suffix. The operand loop adds
headers and diagnostics, retains data from stream and file-close failures, and
handles zero-length trailing selections and directory-error headers separately.
This is finite input selection; follow mode and waiting for future writes are
outside the modeled slice.

### Proof idea

[`DropFirstRecordsRelation` and `TakeLastRecordsRelation`](../bench/utils/tail/Spec/TailRecordSpec.dfy)
describe a complete record partition and the boundary where the retained suffix
begins. [`RenderDataRelation`](../bench/utils/tail/Spec/TailSpec.dfy) selects the byte or
record relation and accounts for the one-based start convention. The input trace
then relates observations, header counts, fragments, and status.
[`RecordCutsGiveRelation`, `RenderDataGivesRelation`, and `BuildPrefixWitness`](../bench/utils/tail/Proof/TailProof.dfy)
connect the computed boundaries and operand accumulators to these partition and
trace properties, including failure-dependent output.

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

[`DecodeSet`](../bench/utils/tr/Impl/TrCore.dfy) expands the supported literals,
escapes, and ascending byte ranges, rejecting unsupported set constructs.
`Command` separately collects escape warnings. `DeleteAndTranslate` removes
selected bytes or translates them;
translation uses the last occurrence in set one and repeats the final byte of a
shorter set two. `SqueezeFrom` then removes adjacent repetitions belonging to the
squeeze set. `Prepare` applies this pipeline to stdin bytes even when a read
failure returned partial data, preserving the transformed output and adding a
read diagnostic.

### Proof idea

[`TranslationRelation`](../bench/utils/tr/Spec/TrSpec.dfy) specifies the last matching
set position and its clamped replacement index. `Transform` fixes the exact
output: `Select` takes the ordered image of undeleted source positions,
`TranslateByte` fixes each replacement, and `Squeezed` retains the starts of
repeated runs and bytes outside the squeeze set. `PreparedSpec` equates stdout
directly to this function's result. The retained-index and squeeze relations live
in [`TrProof`](../bench/utils/tr/Proof/TrProof.dfy); `SelectInOrder`,
`DeleteTranslateCanonical`, and `SqueezeCanonical` connect their witnesses to the
sequence functions. `CoreOutputRefines` proves exact byte equality.
Separate set-decoding and command proofs account for validation, expansion, and
warnings before the transformation is applied.

## tsort

### Implementation

[`Tokenize` and `BuildGraph`](../bench/utils/tsort/Impl/TsortGraphBuildCore.dfy) split
input into pairs, register every distinct name, and retain duplicate edges in
reverse input order. [`SortGraph`](../bench/utils/tsort/Impl/TsortCore.dfy) starts
with zero-indegree vertices in byte order and uses a FIFO queue for vertices
released later.
When the queue is empty but vertices remain,
[`BreakStalledCycle`](../bench/utils/tsort/Impl/TsortCycleCore.dfy) selects GNU's cycle,
removes one edge occurrence, and resumes the sort. Cycles produce diagnostics
and failure status while preserving emitted vertices.

### Proof idea

[`SortCertificate` and `EventText`](../bench/utils/tsort/Spec/TsortSpec.dfy) relate
vertex ranks, edge-removal ranks, release order, and selected cycles to exact
output and diagnostic fragments. The step and cycle lemmas record a finite
sequence of emission and edge-cut events.
[`Certificate` and `Finish`](../bench/utils/tsort/Proof/TsortProof.dfy) connect that
sequence to `GraphResult`. Input and stream relations then account for odd-token
rejection, read/close failures, and committed output prefixes. The fully proved
[`PreparedRun`](../bench/utils/tsort/Proof/TsortProof.dfy) bridge assembles these
read and result relations before the final
[`RunCore`](../bench/utils/tsort/Impl/Tsort.dfy) contract. The
[task specification](../bench/utils/tsort/tsort.md) records the CLI and native IO
trust boundary.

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
