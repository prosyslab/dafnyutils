include "../../../core/CliText.dfy"
include "../../../core/Decimal.dfy"
include "../../../core/Emission.dfy"
include "../../../core/InputFiles.dfy"
include "../../../core/Sequences.dfy"
include "../../../core/StringEscaping.dfy"
include "UniqSchema.dfy"

module UniqSpec {
  import opened BenchWorld
  import BenchIO
  import C = IOContract
  import CliText
  import Decimal
  import Quote = StringEscaping
  import Utf8 = Utf8Semantics
  import opened Emission
  import opened InputFiles
  import opened Sequences
  import opened UniqSchema

  function HelpText(): Bytes
  {
    "Usage: uniq [OPTION]... [INPUT [OUTPUT]]\n"
    + "Filter adjacent matching lines from INPUT (or standard input),\n"
    + "writing to OUTPUT (or standard output).\n"
    + "\n"
    + "With no options, matching lines are merged to the first occurrence.\n"
    + "\n"
    + "Mandatory arguments to long options are mandatory for short options too.\n"
    + "  -c, --count\n"
    + "         prefix lines by the number of occurrences\n"
    + "  -d, --repeated\n"
    + "         only print duplicate lines, one for each group\n"
    + "  -D\n"
    + "         print all duplicate lines\n"
    + "      --all-repeated[=METHOD]\n"
    + "         like -D, but allow separating groups with an empty line;\n"
    + "         METHOD={none(default),prepend,separate}\n"
    + "  -f, --skip-fields=N\n"
    + "         avoid comparing the first N fields\n"
    + "      --group[=METHOD]\n"
    + "         show all items, separating groups with an empty line;\n"
    + "         METHOD={separate(default),prepend,append,both}\n"
    + "  -i, --ignore-case\n"
    + "         ignore differences in case when comparing\n"
    + "  -s, --skip-chars=N\n"
    + "         avoid comparing the first N characters\n"
    + "  -u, --unique\n"
    + "         only print unique lines\n"
    + "  -z, --zero-terminated\n"
    + "         line delimiter is NUL, not newline\n"
    + "  -w, --check-chars=N\n"
    + "         compare no more than N characters in lines\n"
    + "      --help\n"
    + "         display this help and exit\n"
    + "      --version\n"
    + "         output version information and exit\n"
    + "\n"
    + "A field is a run of blanks (usually spaces and/or TABs), then non-blank\n"
    + "characters.  Fields are skipped before chars.\n"
    + "\n"
    + "'uniq' does not detect repeated lines unless they are adjacent.\n"
    + "You may want to sort the input first, or use 'sort -u' without 'uniq'.\n"
    + "\n"
    + "Report bugs to: bug-coreutils@gnu.org\n"
    + "GNU coreutils home page: <https://www.gnu.org/software/coreutils/>\n"
    + "General help using GNU software: <https://www.gnu.org/gethelp/>\n"
    + "Report any translation bugs to <https://translationproject.org/team/>\n"
    + "Full documentation <https://www.gnu.org/software/coreutils/uniq>\n"
    + "or available locally via: info '(coreutils) uniq invocation'\n"
  }

  function VersionText(): Bytes
  {
    "uniq (GNU coreutils) 9.10.13-2cf49\n"
    + "Copyright (C) 2026 Free Software Foundation, Inc.\n"
    + "License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.\n"
    + "This is free software: you are free to change and redistribute it.\n"
    + "There is NO WARRANTY, to the extent permitted by law.\n"
    + "\n"
    + "Written by Richard M. Stallman and David MacKenzie.\n"
  }

  const OnWriteError := OutputFailure("uniq: write error", 1, AtExit)

  // `operand` as GNU quotes it in a diagnostic.
  function Quoted(operand: string): Bytes
  {
    Quote.SpecLocaleQuoteBytes(Utf8.Encode(operand))
  }

  // GNU names a file that does not open. Every later failure, and every failure of standard input, is a
  // read error.
  function InputErrorText(input: Input, error: IOError, reason: string): Bytes
  {
    var name := Utf8.Encode(if input.File? then input.path else "-");
    var line := if input.File? && !C.IOErrorIsReadFailure(error) then Quote.SpecQuoteFBytes(name)
                else "error reading " + Quote.SpecQuoteAfBytes(name);
    "uniq: " + line + ": " + Utf8.Encode(reason) + "\n"
  }

  // Each line with its newline, one after another.
  function Terminated(lines: seq<Bytes>): Bytes
  {
    Concat<RawByte>(seq(|lines|, i requires 0 <= i < |lines| => lines[i] + "\n"))
  }

  // The lines of the data that was read. A newline ends a line, and text after the last one is a line too,
  // unless the read failed there.
  ghost predicate LinesRead(data: Bytes, failed: bool, lines: seq<Bytes>)
  {
    exists ended: seq<Bytes>, rest: Bytes ::
      (forall line <- ended :: '\n' !in line) && '\n' !in rest &&
      data == Terminated(ended) + rest &&
      lines == ended + (if rest == [] || failed then [] else [rest])
  }

  predicate IsBlank(ch: RawByte)
  {
    ch == ' ' || ch == '\t'
  }

  // A field is a run of blanks and then a run of other bytes. One ends at position `at`.
  predicate FieldEnd(line: Bytes, at: nat)
  {
    0 < at <= |line| && !IsBlank(line[at - 1]) && (at == |line| || IsBlank(line[at]))
  }

  ghost function FieldEnds(line: Bytes, upTo: nat): set<nat>
  {
    set at: nat | at <= upTo && FieldEnd(line, at)
  }

  // With -N a comparison starts where field N ends. Nothing is compared if the line has fewer fields.
  ghost predicate ComparisonStartsAt(line: Bytes, fields: nat, start: nat)
  {
    start <= |line| &&
    (if fields == 0 then start == 0
     else
       (FieldEnd(line, start) && |FieldEnds(line, start)| == fields) ||
       (start == |line| && |FieldEnds(line, start)| < fields))
  }

  function LowerAscii(ch: RawByte): RawByte
  {
    if 'A' <= ch <= 'Z' then (ch as int - 'A' as int + 'a' as int) as char else ch
  }

  // `key` is what -N and -i leave of `line` for the comparison with its neighbors.
  ghost predicate ComparisonKey(raw: UniqCmdRaw, line: Bytes, key: Bytes)
  {
    exists start: nat | ComparisonStartsAt(line, raw.skipFields, start) ::
      var text := line[start..];
      key == if raw.seenIgnoreCase then seq(|text|, i requires 0 <= i < |text| => LowerAscii(text[i])) else text
  }

  // `heads` lists, in order, the lines that start a group: the first line and every line whose key differs
  // from the key before it.
  ghost predicate GroupHeads(keys: seq<Bytes>, heads: seq<nat>)
  {
    (forall k, l | 0 <= k < l < |heads| :: heads[k] < heads[l]) &&
    (forall head <- heads :: head < |keys|) &&
    (forall i: nat | i < |keys| :: i in heads <==> i == 0 || keys[i - 1] != keys[i])
  }

  // -c puts the number of lines of a group before it, right aligned in seven columns.
  function CountColumn(count: nat): Bytes
  {
    var digits := Utf8.Encode(Decimal.NatText(count));
    seq(if |digits| < 7 then 7 - |digits| else 0, _ => ' ') + digits + " "
  }

  // What is written for a group of `count` lines that starts with the line `head`.
  function GroupText(raw: UniqCmdRaw, head: Bytes, count: nat): Bytes
  {
    if (count == 1 && !raw.seenRepeated) || (count > 1 && !raw.seenUnique) then
      (if raw.seenCount then CountColumn(count) else []) + head + "\n"
    else []
  }

  // `text` is written for group `k`, whose lines reach to the next head.
  ghost predicate GroupWritten(raw: UniqCmdRaw, lines: seq<Bytes>, heads: seq<nat>, k: nat, text: Bytes)
  {
    k < |heads| &&
    var end := if k + 1 < |heads| then heads[k + 1] else |lines|;
    heads[k] < end <= |lines| && text == GroupText(raw, lines[heads[k]], end - heads[k])
  }

  // Reading stopped before the end of the input. If only closing the input failed, all of it was read.
  predicate StoppedShort(result: IOResult<Bytes>)
  {
    result.Err? && C.ReadResultStage(result) != CloseFailed
  }

  // GNU writes a group when it ends, so a failed read loses the last group. Without -c, -d and -u it writes
  // the first line of a group at once, and nothing is lost.
  function GroupsWritten(raw: UniqCmdRaw, failed: bool, groups: nat): nat
  {
    if failed && (raw.seenCount || raw.seenRepeated || raw.seenUnique) && groups > 0 then groups - 1 else groups
  }

  ghost predicate Filtered(raw: UniqCmdRaw, data: Bytes, failed: bool, output: Bytes)
  {
    exists lines: seq<Bytes>, keys: seq<Bytes>, heads: seq<nat>, texts: seq<Bytes> ::
      LinesRead(data, failed, lines) &&
      |keys| == |lines| && (forall i | 0 <= i < |lines| :: ComparisonKey(raw, lines[i], keys[i])) &&
      GroupHeads(keys, heads) &&
      |texts| == GroupsWritten(raw, failed, |heads|) &&
      (forall k | 0 <= k < |texts| :: GroupWritten(raw, lines, heads, k, texts[k])) &&
      output == Concat(texts)
  }

  // The report after `input` was read with `result`: the groups, then the diagnostic if reading or closing the
  // input failed.
  ghost predicate InputReport(raw: UniqCmdRaw, input: Input, result: IOResult<Bytes>, report: Report)
  {
    exists output: Bytes ::
      Filtered(raw, C.ReadResultData(result), StoppedShort(result), output) &&
      report == match result
                case Ok(_) => Printed(output, 0)
                case Err(error) => Report([Out(output), Diag(InputErrorText(input, error, ErrorReason(error)))], 1)
  }

  // Only a run without a command-line problem reads input.
  twostate predicate PreparedSpec(raw: UniqCmdRaw, io: BenchIO.IO, report: Report)
    reads io.stdinRegion
  {
    var files := Operands(raw.operands, raw.operandsAmongOptions, false);
    var skips := Operands(raw.operands, raw.operandsAmongOptions, true);
    if |files| > 2 || !raw.mode.ModeRun? || skips != [] || (|files| == 2 && files[1] != "-") then
      io.stdin().bytes == old(io.stdin()).bytes &&
      report ==
      if |files| > 2 then
        Rejected("uniq: extra operand " + Quoted(files[2]) + "\n" + CliText.TryHelpText("uniq"), 1)
      else if raw.mode.ModeHelp? then Printed(HelpText(), 0)
      else if raw.mode.ModeVersion? then Printed(VersionText(), 0)
      else if skips != [] then Rejected(CliText.NotSupportedText("uniq", "operand " + Quoted(skips[0])), 1)
      else Rejected(CliText.NotSupportedText("uniq", "output file " + Quoted(files[1])), 1)
    else
      var input := if files == [] || files[0] == "-" then Stdin else File(files[0]);
      exists result: IOResult<Bytes>, after: InputState ::
        InputRead(input, old(io.fs()), old(io.trustedStreams()), old(io.stdin()), after, result) &&
        io.stdin().bytes == after.bytes &&
        InputReport(raw, input, result, report)
  }

  twostate predicate Spec(raw: UniqCmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdinRegion, io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  }
}
