include "TrueSchema.dfy"
include "../../../core/Emission.dfy"

module TrueSpec {
  import BenchIO
  import opened BenchWorld
  import opened Emission
  import opened TrueSchema

  function HelpText(): Bytes
  {
    "Usage: true [ignored command line arguments]\n"
    + "  or:  true OPTION\n"
    + "Exit with a status code indicating success.\n"
    + "\n"
    + "      --help\n"
    + "         display this help and exit\n"
    + "      --version\n"
    + "         output version information and exit\n"
    + "\n"
    + "Your shell may have its own version of true, which usually supersedes\n"
    + "the version described here.  Please refer to your shell's documentation\n"
    + "for details about the options it supports.\n"
    + "\n"
    + "Report bugs to: bug-coreutils@gnu.org\n"
    + "GNU coreutils home page: <https://www.gnu.org/software/coreutils/>\n"
    + "General help using GNU software: <https://www.gnu.org/gethelp/>\n"
    + "Report any translation bugs to <https://translationproject.org/team/>\n"
    + "Full documentation <https://www.gnu.org/software/coreutils/true>\n"
    + "or available locally via: info '(coreutils) true invocation'\n"
  }

  function VersionText(): Bytes
  {
    "true (GNU coreutils) 9.10.13-2cf49\n"
    + "Copyright (C) 2026 Free Software Foundation, Inc.\n"
    + "License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.\n"
    + "This is free software: you are free to change and redistribute it.\n"
    + "There is NO WARRANTY, to the extent permitted by law.\n"
    + "\n"
    + "Written by Jim Meyering.\n"
  }

  const OnWriteError := OutputFailure("true: write error", 1, AtExit)

  // --help and --version count only as the whole command line. Every other argument is ignored.
  ghost predicate PreparedSpec(raw: TrueCmdRaw, report: Report)
  {
    report ==
    if raw.arguments == ["--help"] then Printed(HelpText(), 0)
    else if raw.arguments == ["--version"] then Printed(VersionText(), 0)
    else Report([], 0)
  }

  twostate predicate Spec(raw: TrueCmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, report) && Emitted(io, report, OnWriteError, exit)
  }
}
