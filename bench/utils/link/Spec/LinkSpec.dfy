include "LinkSchema.dfy"
include "../../../core/CliText.dfy"
include "../../../core/Emission.dfy"

module LinkSpec {
  import BenchIO
  import C = IOContract
  import CliText
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened Emission
  import opened LinkSchema

  function HelpText(): Bytes
  {
    "Usage: link FILE1 FILE2\n"
    + "  or:  link OPTION\n"
    + "Call the link function to create a link named FILE2 to an existing FILE1.\n"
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
    + "Full documentation <https://www.gnu.org/software/coreutils/link>\n"
    + "or available locally via: info '(coreutils) link invocation'\n"
  }

  function VersionText(): Bytes
  {
    "link (GNU coreutils) 9.10.13-2cf49\n"
    + "Copyright (C) 2026 Free Software Foundation, Inc.\n"
    + "License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.\n"
    + "This is free software: you are free to change and redistribute it.\n"
    + "There is NO WARRANTY, to the extent permitted by law.\n"
    + "\n"
    + "Written by Michael Stone.\n"
  }

  function MissingOperandText(): Bytes
  {
    "link: missing operand\n" + CliText.TryHelpText("link")
  }

  function MissingOperandAfterText(quotedSource: Bytes): Bytes
  {
    "link: missing operand after " + quotedSource + "\n" + CliText.TryHelpText("link")
  }

  function ExtraOperandText(quotedOperand: Bytes): Bytes
  {
    "link: extra operand " + quotedOperand + "\n" + CliText.TryHelpText("link")
  }

  function CannotCreateLinkText(quotedTarget: Bytes, quotedSource: Bytes, reason: string): Bytes
  {
    "link: cannot create link " + quotedTarget + " to " + quotedSource + ": " + Utf8.Encode(reason) + "\n"
  }

  const OnWriteError := OutputFailure("link: write error", 1, AtExit)

  twostate predicate LinkResult(io: BenchIO.IO, source: Path, target: Path, err: int)
    reads io.fsRegion
  {
    C.CreateHardLinkSpec(old(io.fs()), old(io.now()), old(io.trustedFilesystem()), io.fs(), source, target, err == 0, err)
  }

  // The file system effect of the run and what it prints.
  twostate predicate PreparedSpec(raw: LinkCmdRaw, io: BenchIO.IO, report: Report)
    reads io.fsRegion
  {
    if raw.mode.ModeRun? && |raw.operands| == 2 then
      var source, target := raw.operands[0], raw.operands[1];
      exists err: int ::
        LinkResult(io, source, target, err) &&
        report == (if err == 0 then Printed([], 0)
                   else Rejected(CannotCreateLinkText(C.QuoteafPathResult(target), C.QuoteafPathResult(source),
                                                      C.CLocaleErrnoTextResult(err)), 1))
    else
      io.fs() == old(io.fs()) &&
      report == match raw.mode
                case ModeHelp => Printed(HelpText(), 0)
                case ModeVersion => Printed(VersionText(), 0)
                case ModeRun =>
                  Rejected(if raw.operands == [] then MissingOperandText()
                           else if |raw.operands| == 1 then
                             MissingOperandAfterText(C.QuoteArgumentResult(Utf8.Encode(raw.operands[0])))
                           else ExtraOperandText(C.QuoteArgumentResult(Utf8.Encode(raw.operands[2]))), 1)
  }

  twostate predicate Spec(raw: LinkCmdRaw, io: BenchIO.IO, exit: int)
    reads io.fsRegion, io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  }
}
