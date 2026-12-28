include "LognameSchema.dfy"
include "../../../core/CliText.dfy"
include "../../../core/Emission.dfy"

module LognameSpec {
  import BenchIO
  import C = IOContract
  import CliText
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened Emission
  import opened LognameSchema

  function HelpText(): Bytes
  {
    "Usage: logname [OPTION]\n"
    + "Print the user's login name.\n"
    + "\n"
    + "      --help\n"
    + "         display this help and exit\n"
    + "      --version\n"
    + "         output version information and exit\n"
    + "\n"
    + "Report bugs to: bug-coreutils@gnu.org\n"
    + "GNU coreutils home page: <https://www.gnu.org/software/coreutils/>\n"
    + "General help using GNU software: <https://www.gnu.org/gethelp/>\n"
    + "Report any translation bugs to <https://translationproject.org/team/>\n"
    + "Full documentation <https://www.gnu.org/software/coreutils/logname>\n"
    + "or available locally via: info '(coreutils) logname invocation'\n"
  }

  function VersionText(): Bytes
  {
    "logname (GNU coreutils) 9.10.13-2cf49\n"
    + "Copyright (C) 2026 Free Software Foundation, Inc.\n"
    + "License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.\n"
    + "This is free software: you are free to change and redistribute it.\n"
    + "There is NO WARRANTY, to the extent permitted by law.\n"
    + "\n"
    + "Written by David MacKenzie.\n"
  }

  const OnWriteError := OutputFailure("logname: write error", 1, AtExit)

  ghost function ExtraOperandText(operand: string): Bytes
  {
    "logname: extra operand " + C.QuoteArgumentResult(Utf8.Encode(operand)) + "\n" +
    CliText.TryHelpText("logname")
  }

  function NoLoginNameText(): Bytes
  {
    "logname: no login name\n"
  }

  // `props` holds "loginName" if the system knows the name of the user who logged in.
  ghost predicate PreparedSpec(raw: LognameCmdRaw, props: map<string, string>, report: Report)
  {
    match raw.mode
    case ModeHelp => report == Printed(HelpText(), 0)
    case ModeVersion => report == Printed(VersionText(), 0)
    case ModeRun =>
      if raw.operands != [] then report == Rejected(ExtraOperandText(raw.operands[0]), 1)
      else if "loginName" in props then report == Printed(Utf8.Encode(props["loginName"]) + "\n", 0)
      else report == Rejected(NoLoginNameText(), 1)
  }

  twostate predicate Spec(raw: LognameCmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, old(io.props()), report) && Emitted(io, report, OnWriteError, exit)
  }
}
