include "UnlinkSchema.dfy"
include "../../../core/CliText.dfy"
include "../../../core/Emission.dfy"

module UnlinkSpec {
  import BenchIO
  import C = IOContract
  import CliText
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened Emission
  import opened UnlinkSchema

  function HelpText(): Bytes
  {
    "Usage: unlink FILE\n"
    + "  or:  unlink OPTION\n"
    + "Call the unlink function to remove the specified FILE.\n"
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
    + "Full documentation <https://www.gnu.org/software/coreutils/unlink>\n"
    + "or available locally via: info '(coreutils) unlink invocation'\n"
  }

  function VersionText(): Bytes
  {
    "unlink (GNU coreutils) 9.10.13-2cf49\n"
    + "Copyright (C) 2026 Free Software Foundation, Inc.\n"
    + "License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.\n"
    + "This is free software: you are free to change and redistribute it.\n"
    + "There is NO WARRANTY, to the extent permitted by law.\n"
    + "\n"
    + "Written by Michael Stone.\n"
  }

  function MissingOperandText(): Bytes
  {
    "unlink: missing operand\n" + CliText.TryHelpText("unlink")
  }

  function ExtraOperandText(quotedOperand: Bytes): Bytes
  {
    "unlink: extra operand " + quotedOperand + "\n" + CliText.TryHelpText("unlink")
  }

  function CannotUnlinkText(quotedPath: Bytes, reason: string): Bytes
  {
    "unlink: cannot unlink " + quotedPath + ": " + Utf8.Encode(reason) + "\n"
  }

  const OnWriteError := OutputFailure("unlink: write error", 1, AtExit)

  twostate predicate UnlinkResult(io: BenchIO.IO, path: Path, err: int)
    reads io.fsRegion
  {
    C.UnlinkPathSpec(old(io.fs()), old(io.now()), old(io.trustedFilesystem()), io.fs(), path, err == 0, err)
  }

  // The file system effect of the run and what it prints.
  twostate predicate PreparedSpec(raw: UnlinkCmdRaw, io: BenchIO.IO, report: Report)
    reads io.fsRegion
  {
    if raw.mode.ModeRun? && |raw.operands| == 1 then
      var path := raw.operands[0];
      exists err: int ::
        UnlinkResult(io, path, err) &&
        report == (if err == 0 then Printed([], 0)
                   else Rejected(CannotUnlinkText(C.QuoteafPathResult(path), C.CLocaleErrnoTextResult(err)), 1))
    else
      io.fs() == old(io.fs()) &&
      report == match raw.mode
                case ModeHelp => Printed(HelpText(), 0)
                case ModeVersion => Printed(VersionText(), 0)
                case ModeRun =>
                  Rejected(if raw.operands == [] then MissingOperandText()
                           else ExtraOperandText(C.QuoteArgumentResult(Utf8.Encode(raw.operands[1]))), 1)
  }

  twostate predicate Spec(raw: UnlinkCmdRaw, io: BenchIO.IO, exit: int)
    reads io.fsRegion, io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  }
}
