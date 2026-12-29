include "TsortSchema.dfy"
include "TsortGraphBuildSpec.dfy"
include "TsortSortSpec.dfy"
include "../../../core/CliText.dfy"
include "../../../core/Emission.dfy"
include "../../../core/InputFiles.dfy"
include "../../../core/StringEscaping.dfy"

module TsortSpec {
  import BenchIO
  import C = IOContract
  import CliText
  import Errnos
  import Quote = StringEscaping
  import Utf8 = Utf8Semantics
  import Graph = TsortGraphBuildSpec
  import SortSpec = TsortSortSpec
  import opened BenchWorld
  import opened Emission
  import opened InputFiles
  import opened TsortSchema

  // What happens while sorting: a name is written, or a loop is printed and one of its relations is taken away.
  datatype Event = Emit(vertex: Bytes) | Cut(cycle: seq<Bytes>, edge: (Bytes, nat))

  function HelpText(): Bytes
  {
    @"Usage: tsort [OPTION] [FILE]
Write totally ordered list consistent with the partial ordering in FILE.

With no FILE, or when FILE is -, read standard input.

      --help
         display this help and exit
      --version
         output version information and exit

Report bugs to: bug-coreutils@gnu.org
GNU coreutils home page: <https://www.gnu.org/software/coreutils/>
General help using GNU software: <https://www.gnu.org/gethelp/>
Report any translation bugs to <https://translationproject.org/team/>
Full documentation <https://www.gnu.org/software/coreutils/tsort>
or available locally via: info '(coreutils) tsort invocation'
"
  }

  function VersionText(): Bytes
  {
    @"tsort (GNU coreutils) 9.10.13-2cf49
Copyright (C) 2026 Free Software Foundation, Inc.
License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.
This is free software: you are free to change and redistribute it.
There is NO WARRANTY, to the extent permitted by law.

Written by Mark Kettenis.
"
  }

  const OnWriteError := OutputFailure("tsort: write error", 1, AtExit)

  function ExtraOperandText(operand: string): Bytes
  {
    "tsort: extra operand " + Quote.SpecLocaleQuoteBytes(Utf8.Encode(operand)) + "\n" + CliText.TryHelpText("tsort")
  }

  // The name of the input in diagnostics. Standard input is "-".
  function InputName(input: Input): Bytes
  {
    Quote.SpecQuoteFBytes(if input.File? then Utf8.Encode(input.path) else "-")
  }

  // GNU opens a named file as the new standard input. If standard input was closed, every failed open reports EBADF.
  function ErrorNumber(input: Input, error: IOError, stdinClosed: bool): int
  {
    if stdinClosed && input.File? && !C.IOErrorIsReadFailure(error) then Errnos.EBADF else C.IOErrorErrno(error)
  }

  // A named file that does not open or close has no "read error".
  function InputErrorText(input: Input, error: IOError, reason: string): Bytes
  {
    var named := input.File? &&
                 (!C.IOErrorIsReadFailure(error) || (error.ReadFailure? && error.readStage == CloseFailed));
    "tsort: " + InputName(input) + (if named then ": " else ": read error: ") + Utf8.Encode(reason) + "\n"
  }

  function OddTokensText(input: Input): Bytes
  {
    "tsort: " + InputName(input) + ": input contains an odd number of tokens\n"
  }

  function IsSpace(byte: RawByte): bool { byte in [' ', '\t', '\n'] }

  // A token ends at its first NUL byte.
  ghost opaque predicate TokenName(raw: Bytes, name: Bytes) {
    |raw| > 0 && exists stop: nat :: stop <= |raw| &&
                                     (forall i: nat | i < stop :: raw[i] != '\0') &&
                                     (stop == |raw| || raw[stop] == '\0') && name == raw[..stop]
  }

  // The tokens are those of the runs of bytes between blanks, tabs and newlines, in their order.
  ghost predicate Tokenization(
    data: Bytes,
    tokens: seq<Bytes>,
    starts: seq<nat>,
    ends: seq<nat>
  ) {
    |tokens| == |starts| == |ends| &&
    (forall k: nat | k < |tokens| ::
       starts[k] < ends[k] <= |data| &&
       (forall i: nat | starts[k] <= i < ends[k] :: !IsSpace(data[i])) &&
       TokenName(data[starts[k]..ends[k]], tokens[k])) &&
    (forall k: nat | 0 < k < |tokens| :: ends[k - 1] < starts[k]) &&
    (forall i: nat | i < |data| :: !IsSpace(data[i]) <==>
                                   exists k: nat :: k < |tokens| && starts[k] <= i < ends[k])
  }

  // The names of a loop, one in each line.
  function CycleLines(names: seq<Bytes>): Bytes
  {
    if |names| == 0 then [] else "tsort: " + names[0] + "\n" + CycleLines(names[1..])
  }

  // Every name with the names that follow it in a pair, the one of the latest pair first.
  ghost predicate InputGraph(tokens: seq<Bytes>, graph: map<Bytes, seq<Bytes>>) {
    |tokens| % 2 == 0 && graph.Keys == (set token | token in tokens) &&
    (forall source | source in graph ::
       exists positions: seq<nat> :: Graph.OutgoingEdges(tokens, source, graph[source], positions))
  }

  // The order of the names that starts after `anchor` and wraps around.
  ghost predicate CyclicLe(anchor: Bytes, first: Bytes, second: Bytes) {
    var firstAfter := !SortSpec.BytesLe(first, anchor);
    var secondAfter := !SortSpec.BytesLe(second, anchor);
    (firstAfter && !secondAfter) || (firstAfter == secondAfter && SortSpec.BytesLe(first, second))
  }

  // A relation from `source` to `target` that is still there at `time`.
  ghost predicate ActiveRelation(
    graph: map<Bytes, seq<Bytes>>,
    removed: map<(Bytes, nat), nat>,
    source: Bytes,
    target: Bytes,
    time: nat
  ) {
    exists p: nat :: source in graph && p < |graph[source]| && (source, p) in removed &&
                     graph[source][p] == target && removed[(source, p)] >= time
  }

  // `walk` starts at the least name that is left and goes to one predecessor after another until a name
  // repeats; the loop is the part from the repeated name on, in the direction of the relations.
  ghost predicate SelectedCycleFields(
    graph: map<Bytes, seq<Bytes>>,
    ranks: map<Bytes, nat>,
    removed: map<(Bytes, nat), nat>,
    time: nat,
    cycle: seq<Bytes>,
    walk: seq<Bytes>,
    begin: nat
  ) {
    |walk| >= 3 && 1 <= begin < |walk| - 1 &&
    (forall v | v in walk :: v in graph && v in ranks && ranks[v] > time) &&
    (forall v | v in graph && v in ranks && ranks[v] > time :: SortSpec.BytesLe(walk[0], v)) &&
    (forall i: nat, j: nat | 1 <= i < j < |walk| - 1 :: walk[i] != walk[j]) &&
    walk[|walk| - 1] == walk[begin] &&
    (forall i: nat | 0 < i < |walk| ::
       ActiveRelation(graph, removed, walk[i], walk[i - 1], time) &&
       (forall source | source in graph && source in ranks && ranks[source] > time &&
                        ActiveRelation(graph, removed, source, walk[i - 1], time) ::
          CyclicLe(walk[i - 1], walk[i], source))) &&
    |cycle| == |walk| - 1 - begin &&
    (forall i: nat | i < |cycle| :: cycle[i] == walk[|walk| - 2 - i])
  }

  ghost predicate SelectedCycle(
    graph: map<Bytes, seq<Bytes>>,
    ranks: map<Bytes, nat>,
    removed: map<(Bytes, nat), nat>,
    time: nat,
    cycle: seq<Bytes>
  ) {
    exists walk: seq<Bytes>, begin: nat ::
      SelectedCycleFields(graph, ranks, removed, time, cycle, walk, begin)
  }

  // `v` can be written once the last relation that leads to it is gone, at `release[v]`; `position[v]` is the last
  // place among the relations that were taken away then.
  ghost opaque predicate VertexRelease(
    graph: map<Bytes, seq<Bytes>>,
    ranks: map<Bytes, nat>,
    removed: map<(Bytes, nat), nat>,
    release: map<Bytes, nat>,
    position: map<Bytes, nat>,
    v: Bytes
  )
    requires v in graph && ranks.Keys == graph.Keys && removed.Keys == SortSpec.Edges(graph)
    requires release.Keys == graph.Keys == position.Keys
  {
    release[v] <= ranks[v] &&
    (forall edge | edge in SortSpec.Edges(graph) && graph[edge.0][edge.1] == v :: removed[edge] < release[v]) &&
    (release[v] == 0 || exists edge ::
       edge in SortSpec.Edges(graph) && graph[edge.0][edge.1] == v &&
       removed[edge] + 1 == release[v]) &&
    (release[v] == 0 || (
       (exists edge ::
          edge in SortSpec.Edges(graph) && graph[edge.0][edge.1] == v &&
          removed[edge] + 1 == release[v] && position[v] == edge.1) &&
       (forall edge | edge in SortSpec.Edges(graph) && graph[edge.0][edge.1] == v &&
                      removed[edge] + 1 == release[v] :: edge.1 <= position[v])))
  }

  // `events` is a run of GNU's sort: every name is written once, when no relation leads to it any more, in the
  // order in which the names became free. A loop is cut only when no name is free.
  ghost opaque predicate SortCertificate(
    graph: map<Bytes, seq<Bytes>>,
    events: seq<Event>,
    ranks: map<Bytes, nat>,
    removed: map<(Bytes, nat), nat>,
    release: map<Bytes, nat>,
    position: map<Bytes, nat>
  ) {
    ranks.Keys == graph.Keys && removed.Keys == SortSpec.Edges(graph) &&
    release.Keys == graph.Keys && position.Keys == graph.Keys &&
    (forall v | v in graph :: ranks[v] < |events| && events[ranks[v]] == Emit(v)) &&
    (forall i: nat | i < |events| && events[i].Emit? ::
       events[i].vertex in graph && ranks[events[i].vertex] == i) &&
    (forall edge: (Bytes, nat) | edge in SortSpec.Edges(graph) ::
       removed[edge] == ranks[edge.0] ||
       (removed[edge] < ranks[edge.0] && removed[edge] < |events| &&
        events[removed[edge]].Cut? && events[removed[edge]].edge == edge)) &&
    (forall edge: (Bytes, nat) | edge in SortSpec.Edges(graph) ::
       graph[edge.0][edge.1] in graph &&
       removed[edge] < ranks[graph[edge.0][edge.1]]) &&
    (forall v | v in graph :: VertexRelease(graph, ranks, removed, release, position, v)) &&
    (forall u: Bytes, v: Bytes | u in graph && v in graph && ranks[u] < ranks[v] ::
       release[u] < release[v] || (release[u] == release[v] &&
                                   (if release[u] == 0 then SortSpec.BytesLe(u, v) else position[u] < position[v]))) &&
    (forall i: nat | i < |events| && events[i].Cut? ::
       var event := events[i];
       event.edge in SortSpec.Edges(graph) && removed[event.edge] == i &&
       |event.cycle| > 0 && event.edge.0 == event.cycle[|event.cycle| - 1] &&
       graph[event.edge.0][event.edge.1] == event.cycle[0] &&
       (forall p: nat | p < event.edge.1 && graph[event.edge.0][p] == event.cycle[0] ::
          removed[(event.edge.0, p)] < i) &&
       (forall v | v in graph && ranks[v] > i :: release[v] > i) &&
       SelectedCycle(graph, ranks, removed, i, event.cycle))
  }

  // The write for one event.
  function EventPart(input: Input, event: Event): Part
  {
    match event
    case Emit(vertex) => Out(vertex + "\n")
    case Cut(cycle, _) => Diag("tsort: " + InputName(input) + ": input contains a loop:\n" + CycleLines(cycle))
  }

  // The names of the input in their order, with a report of every loop. `closing` is the diagnostic of a failed
  // close, which comes after them. A loop or a failed close makes the run fail.
  ghost predicate SortReport(tokens: seq<Bytes>, input: Input, closing: Bytes, report: Report)
  {
    exists graph: map<Bytes, seq<Bytes>>, events: seq<Event>, ranks: map<Bytes, nat>,
      removed: map<(Bytes, nat), nat>, release: map<Bytes, nat>, position: map<Bytes, nat> ::
      InputGraph(tokens, graph) &&
      SortCertificate(graph, events, ranks, removed, release, position) &&
      |report.parts| == |events| + 1 &&
      (forall i: nat | i < |events| :: report.parts[i] == EventPart(input, events[i])) &&
      report.parts[|events|] == Diag(closing) &&
      report.exit == if closing != [] || exists i: nat | i < |events| :: events[i].Cut? then 1 else 0
  }

  // The report after `input` was read with `result`. Only a failed close lets the data be sorted.
  ghost predicate InputReport(input: Input, result: IOResult<Bytes>, stdinClosed: bool, report: Report)
  {
    var errorText :=
      if result.Ok? then []
      else
        InputErrorText(
          input, result.e, C.CLocaleErrnoTextResult(ErrorNumber(input, result.e, stdinClosed)));
    if result.Err? && C.ReadResultStage(result) != CloseFailed then report == Rejected(errorText, 1)
    else
      exists tokens: seq<Bytes>, starts: seq<nat>, ends: seq<nat> ::
        Tokenization(C.ReadResultData(result), tokens, starts, ends) &&
        if |tokens| % 2 != 0 then report == Rejected(OddTokensText(input), 1)
        else SortReport(tokens, input, errorText, report)
  }

  // --help or --version decides first, then a second operand.
  twostate predicate PreparedSpec(raw: TsortCmdRaw, io: BenchIO.IO, report: Report)
    reads io.stdinRegion
  {
    if !raw.mode.ModeRun? || |raw.operands| > 1 then
      io.stdin().bytes == old(io.stdin()).bytes &&
      report == match raw.mode
                case ModeHelp => Printed(HelpText(), 0)
                case ModeVersion => Printed(VersionText(), 0)
                case ModeRun => Rejected(ExtraOperandText(raw.operands[1]), 1)
    else
      var input := InputsOf(raw.operands)[0];
      var stdinFile := C.ObservedStandardFileResultFields(
                         old(io.stdin()), old(io.stdout()), old(io.stderr()), old(io.trustedStreams()), StandardInput);
      exists result: IOResult<Bytes>, after: InputState ::
        InputRead(input, old(io.fs()), old(io.trustedStreams()), old(io.stdin()), after, result) &&
        io.stdin().bytes == after.bytes &&
        InputReport(input, result, stdinFile.Err? && C.IOErrorErrno(stdinFile.e) == Errnos.EBADF, report)
  }

  twostate predicate Spec(raw: TsortCmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdinRegion, io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  }
}
