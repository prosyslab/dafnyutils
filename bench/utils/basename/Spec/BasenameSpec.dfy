include "BasenameSchema.dfy"
include "../../../core/CliText.dfy"
include "../../../core/Emission.dfy"
include "../../../core/PathNames.dfy"
include "../../../core/StringEscaping.dfy"

module BasenameSpec {
  import BenchIO
  import CliText
  import PathNames
  import StringEscaping
  import Utf8 = Utf8Semantics
  import opened BasenameSchema
  import opened BenchWorld
  import opened Emission

  function HelpText(): Bytes
  {
    "Usage: basename NAME [SUFFIX]\n"
    + "  or:  basename OPTION... NAME...\n"
    + "Print NAME with any leading directory components removed.\n"
    + "If specified, also remove a trailing SUFFIX.\n"
    + "\n"
    + "Mandatory arguments to long options are mandatory for short options too.\n"
    + "  -a, --multiple\n"
    + "         support multiple arguments and treat each as a NAME\n"
    + "  -s, --suffix=SUFFIX\n"
    + "         remove a trailing SUFFIX; implies -a\n"
    + "  -z, --zero\n"
    + "         end each output line with NUL, not newline\n"
    + "      --help\n"
    + "         display this help and exit\n"
    + "      --version\n"
    + "         output version information and exit\n"
    + "\n"
    + "Examples:\n"
    + "  basename /usr/bin/sort          -> \"sort\"\n"
    + "  basename include/stdio.h .h     -> \"stdio\"\n"
    + "  basename -s .h include/stdio.h  -> \"stdio\"\n"
    + "  basename -a any/str1 any/str2   -> \"str1\" followed by \"str2\"\n"
    + "\n"
    + "Report bugs to: bug-coreutils@gnu.org\n"
    + "GNU coreutils home page: <https://www.gnu.org/software/coreutils/>\n"
    + "General help using GNU software: <https://www.gnu.org/gethelp/>\n"
    + "Report any translation bugs to <https://translationproject.org/team/>\n"
    + "Full documentation <https://www.gnu.org/software/coreutils/basename>\n"
    + "or available locally via: info '(coreutils) basename invocation'\n"
  }

  function VersionText(): Bytes
  {
    "basename (GNU coreutils) 9.10.13-2cf49\n"
    + "Copyright (C) 2026 Free Software Foundation, Inc.\n"
    + "License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.\n"
    + "This is free software: you are free to change and redistribute it.\n"
    + "There is NO WARRANTY, to the extent permitted by law.\n"
    + "\n"
    + "Written by David MacKenzie.\n"
  }

  function MissingOperandText(): Bytes
  {
    "basename: missing operand\n" + CliText.TryHelpText("basename")
  }

  function ExtraOperandText(operand: string): Bytes
  {
    "basename: extra operand " + StringEscaping.SpecLocaleQuoteBytes(Utf8.Encode(operand)) + "\n" +
    CliText.TryHelpText("basename")
  }

  const OnWriteError := OutputFailure("basename: write error", 1, AtExit)

  // `suffix` is removed from the end of `name`, unless nothing would remain.
  function WithoutSuffix(name: string, suffix: string): string
  {
    if |suffix| < |name| && name[|name| - |suffix|..] == suffix then name[..|name| - |suffix|] else name
  }

  // What is printed for one operand.
  ghost predicate OperandPart(path: string, suffix: string, terminator: string, part: Part)
  {
    exists base: string ::
      PathNames.BasenameRelation(path, base) &&
      part == Out(Utf8.Encode(WithoutSuffix(base, suffix) + terminator))
  }

  ghost predicate PreparedSpec(raw: BasenameCmdRaw, report: Report)
  {
    var operands := raw.operands;
    match raw.mode
    case ModeHelp => report == Printed(HelpText(), 0)
    case ModeVersion => report == Printed(VersionText(), 0)
    case ModeRun =>
      if operands == [] then report == Rejected(MissingOperandText(), 1)
      else if !raw.multiple && |operands| > 2 then report == Rejected(ExtraOperandText(operands[2]), 1)
      else
        // Without -a and -s, the second operand is the suffix.
        var paths, suffix := if raw.multiple then operands else operands[..1],
                             if raw.multiple then raw.suffix else if |operands| == 2 then operands[1] else "";
        report.exit == 0 && |report.parts| == |paths| &&
        forall i | 0 <= i < |paths| ::
          OperandPart(paths[i], suffix, if raw.zeroTerminated then "\0" else "\n", report.parts[i])
  }

  twostate predicate Spec(raw: BasenameCmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, report) && Emitted(io, report, OnWriteError, exit)
  }
}
