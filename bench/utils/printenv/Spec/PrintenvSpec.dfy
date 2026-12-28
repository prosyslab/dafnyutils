include "PrintenvSchema.dfy"
include "../../../core/CliText.dfy"
include "../../../core/Emission.dfy"
include "../../../core/Sequences.dfy"

module PrintenvSpec {
  import BenchIO
  import C = IOContract
  import CliText
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened Emission
  import opened PrintenvSchema
  import opened Sequences

  function HelpText(): Bytes
  {
    "Usage: printenv [OPTION] [VARIABLE]...\n"
    + "Print the values of the specified environment VARIABLE(s).\n"
    + "If no VARIABLE is specified, print name and value pairs for them all.\n"
    + "\n"
    + "  -0, --null\n"
    + "         end each output line with NUL, not newline\n"
    + "      --help\n"
    + "         display this help and exit\n"
    + "      --version\n"
    + "         output version information and exit\n"
    + "\n"
    + "Your shell may have its own version of printenv, which usually supersedes\n"
    + "the version described here.  Please refer to your shell's documentation\n"
    + "for details about the options it supports.\n"
    + "\n"
    + "Report bugs to: bug-coreutils@gnu.org\n"
    + "GNU coreutils home page: <https://www.gnu.org/software/coreutils/>\n"
    + "General help using GNU software: <https://www.gnu.org/gethelp/>\n"
    + "Report any translation bugs to <https://translationproject.org/team/>\n"
    + "Full documentation <https://www.gnu.org/software/coreutils/printenv>\n"
    + "or available locally via: info '(coreutils) printenv invocation'\n"
  }

  function VersionText(): Bytes
  {
    "printenv (GNU coreutils) 9.10.13-2cf49\n"
    + "Copyright (C) 2026 Free Software Foundation, Inc.\n"
    + "License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.\n"
    + "This is free software: you are free to change and redistribute it.\n"
    + "There is NO WARRANTY, to the extent permitted by law.\n"
    + "\n"
    + "Written by David MacKenzie and Richard Mlynarik.\n"
  }

  // The exit status of usage errors and of failed output.
  const FailureExit := 2

  const OnWriteError := OutputFailure("printenv: write error", FailureExit, AtExit)

  function Terminator(nullTerminated: bool): Bytes
  {
    if nullTerminated then [(0 as char)] else "\n"
  }

  // Each entry of the block, ended.
  ghost function ListedEntries(entries: seq<string>, end: Bytes): seq<Bytes>
  {
    seq<Bytes>(|entries|, i requires 0 <= i < |entries| => Utf8.Encode(entries[i]) + end)
  }

  // Every entry of the block in its order.
  ghost function Listing(entries: seq<string>, end: Bytes): Bytes
  {
    Concat(ListedEntries(entries, end))
  }

  // The entry sets the operand `name`. GNU skips a name with '=', and the empty name matches no entry.
  predicate Sets(entry: string, name: string)
  {
    name != "" && '=' !in name && C.SetsVariable(entry, name)
  }

  // For each entry of the block, its value if it sets `name`.
  ghost function ValuesByEntry(entries: seq<string>, name: string, end: Bytes): seq<Bytes>
  {
    seq<Bytes>(|entries|, i requires 0 <= i < |entries| =>
      if Sets(entries[i], name) then Utf8.Encode(entries[i][|name| + 1..]) + end else [])
  }

  // The values of the entries that set `name`, in the order of the block, each one ended.
  ghost function Values(entries: seq<string>, name: string, end: Bytes): Bytes
  {
    Concat(ValuesByEntry(entries, name, end))
  }

  // What each operand selects.
  ghost function ValuesByOperand(entries: seq<string>, names: seq<string>, end: Bytes): seq<Bytes>
  {
    seq<Bytes>(|names|, k requires 0 <= k < |names| => Values(entries, names[k], end))
  }

  // The output for the operands, in their order.
  ghost function Selection(entries: seq<string>, names: seq<string>, end: Bytes): Bytes
  {
    Concat(ValuesByOperand(entries, names, end))
  }

  ghost predicate IsSet(entries: seq<string>, name: string)
  {
    exists i :: 0 <= i < |entries| && Sets(entries[i], name)
  }

  twostate predicate PreparedSpec(raw: PrintenvCmdRaw, io: BenchIO.IO, report: Report)
  {
    match raw.mode
    case ModeHelp => report == Printed(HelpText(), 0)
    case ModeVersion => report == Printed(VersionText(), 0)
    case ModeUsage => report == Rejected(CliText.TryHelpText("printenv"), FailureExit)
    case ModeRun =>
      var entries := old(io.environ());
      var end := Terminator(raw.nullTerminated);
      report ==
      if raw.operands == [] then Printed(Listing(entries, end), 0)
      else Printed(Selection(entries, raw.operands, end),
                   if forall k | 0 <= k < |raw.operands| :: IsSet(entries, raw.operands[k]) then 0 else 1)
  }

  twostate predicate Spec(raw: PrintenvCmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  }
}
