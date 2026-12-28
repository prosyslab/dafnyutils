include "FalseSchema.dfy"
include "../../../core/Emission.dfy"

module FalseSpec {
  import BenchIO
  import opened BenchWorld
  import opened Emission
  import opened FalseSchema

  function HelpText(): Bytes
  {
    "Usage: false [ignored command line arguments]\n"
    + "  or:  false OPTION\n"
    + "Exit with a status code indicating failure.\n"
    + "\n"
    + "      --help\n"
    + "         display this help and exit\n"
    + "      --version\n"
    + "         output version information and exit\n"
    + "\n"
    + "Your shell may have its own version of false, which usually supersedes\n"
    + "the version described here.  Please refer to your shell's documentation\n"
    + "for details about the options it supports.\n"
    + "\n"
    + "Report bugs to: bug-coreutils@gnu.org\n"
    + "GNU coreutils home page: <https://www.gnu.org/software/coreutils/>\n"
    + "General help using GNU software: <https://www.gnu.org/gethelp/>\n"
    + "Report any translation bugs to <https://translationproject.org/team/>\n"
    + "Full documentation <https://www.gnu.org/software/coreutils/false>\n"
    + "or available locally via: info '(coreutils) false invocation'\n"
  }

  function VersionText(): Bytes
  {
    "false (GNU coreutils) 9.10.13-2cf49\n"
    + "Copyright (C) 2026 Free Software Foundation, Inc.\n"
    + "License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.\n"
    + "This is free software: you are free to change and redistribute it.\n"
    + "There is NO WARRANTY, to the extent permitted by law.\n"
    + "\n"
    + "Written by Jim Meyering.\n"
  }

  const OnWriteError := OutputFailure("false: write error", 1, AtExit)

  // --help and --version count only as the whole command line. Every other argument is ignored.
  ghost predicate PreparedSpec(raw: FalseCmdRaw, report: Report)
  {
    report ==
    if raw.arguments == ["--help"] then Printed(HelpText(), 1)
    else if raw.arguments == ["--version"] then Printed(VersionText(), 1)
    else Report([], 1)
  }

  twostate predicate Spec(raw: FalseCmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, report) && Emitted(io, report, OnWriteError, exit)
  }
}
