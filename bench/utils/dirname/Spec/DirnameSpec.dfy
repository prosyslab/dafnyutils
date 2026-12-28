include "DirnameSchema.dfy"
include "../../../core/CliText.dfy"
include "../../../core/Emission.dfy"
include "../../../core/PathNames.dfy"

module DirnameSpec {
  import BenchIO
  import CliText
  import PathNames
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened Emission
  import opened DirnameSchema

  function HelpText(): Bytes
  {
    "Usage: dirname [OPTION] NAME...\n"
    + "Output each NAME with its last non-slash component and trailing slashes\n"
    + "removed; if NAME contains no /'s, output '.' (meaning the current directory).\n"
    + "\n"
    + "  -z, --zero\n"
    + "         end each output line with NUL, not newline\n"
    + "      --help\n"
    + "         display this help and exit\n"
    + "      --version\n"
    + "         output version information and exit\n"
    + "\n"
    + "Examples:\n"
    + "  dirname /usr/bin/          -> \"/usr\"\n"
    + "  dirname dir1/str dir2/str  -> \"dir1\" followed by \"dir2\"\n"
    + "  dirname stdio.h            -> \".\"\n"
    + "\n"
    + "Report bugs to: bug-coreutils@gnu.org\n"
    + "GNU coreutils home page: <https://www.gnu.org/software/coreutils/>\n"
    + "General help using GNU software: <https://www.gnu.org/gethelp/>\n"
    + "Report any translation bugs to <https://translationproject.org/team/>\n"
    + "Full documentation <https://www.gnu.org/software/coreutils/dirname>\n"
    + "or available locally via: info '(coreutils) dirname invocation'\n"
  }

  function VersionText(): Bytes
  {
    "dirname (GNU coreutils) 9.10.13-2cf49\n"
    + "Copyright (C) 2026 Free Software Foundation, Inc.\n"
    + "License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.\n"
    + "This is free software: you are free to change and redistribute it.\n"
    + "There is NO WARRANTY, to the extent permitted by law.\n"
    + "\n"
    + "Written by David MacKenzie and Jim Meyering.\n"
  }

  function MissingOperandText(): Bytes
  {
    "dirname: missing operand\n" + CliText.TryHelpText("dirname")
  }

  const OnWriteError := OutputFailure("dirname: write error", 1, AtExit)

  // What is printed for one operand.
  ghost predicate OperandPart(path: string, terminator: string, part: Part)
  {
    exists dir: string ::
      PathNames.DirnameRelation(path, dir) && part == Out(Utf8.Encode(dir + terminator))
  }

  ghost predicate PreparedSpec(raw: DirnameCmdRaw, report: Report)
  {
    match raw.mode
    case ModeHelp => report == Printed(HelpText(), 0)
    case ModeVersion => report == Printed(VersionText(), 0)
    case ModeRun =>
      if raw.operands == [] then report == Rejected(MissingOperandText(), 1)
      else
        report.exit == 0 && |report.parts| == |raw.operands| &&
        forall i | 0 <= i < |raw.operands| ::
          OperandPart(raw.operands[i], if raw.zeroTerminated then "\0" else "\n", report.parts[i])
  }

  twostate predicate Spec(raw: DirnameCmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, report) && Emitted(io, report, OnWriteError, exit)
  }
}
