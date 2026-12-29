include "PwdSchema.dfy"
include "PwdDirectorySpec.dfy"
include "../../../core/Emission.dfy"

module PwdSpec {
  import BenchIO
  import Utf8 = Utf8Semantics
  import Directory = PwdDirectorySpec
  import opened BenchWorld
  import opened Emission
  import opened PwdSchema

  function HelpText(): Bytes
  {
    "Usage: pwd [OPTION]...\n"
    + "Print the full filename of the current working directory.\n"
    + "\n"
    + "  -L, --logical\n"
    + "         use PWD from environment, even if it contains symlinks\n"
    + "  -P, --physical\n"
    + "         resolve all symlinks\n"
    + "      --help\n"
    + "         display this help and exit\n"
    + "      --version\n"
    + "         output version information and exit\n"
    + "\n"
    + "If no option is specified, -P is assumed.\n"
    + "\n"
    + "Your shell may have its own version of pwd, which usually supersedes\n"
    + "the version described here.  Please refer to your shell's documentation\n"
    + "for details about the options it supports.\n"
    + "\n"
    + "Report bugs to: bug-coreutils@gnu.org\n"
    + "GNU coreutils home page: <https://www.gnu.org/software/coreutils/>\n"
    + "General help using GNU software: <https://www.gnu.org/gethelp/>\n"
    + "Report any translation bugs to <https://translationproject.org/team/>\n"
    + "Full documentation <https://www.gnu.org/software/coreutils/pwd>\n"
    + "or available locally via: info '(coreutils) pwd invocation'\n"
  }

  function VersionText(): Bytes
  {
    "pwd (GNU coreutils) 9.10.13-2cf49\n"
    + "Copyright (C) 2026 Free Software Foundation, Inc.\n"
    + "License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.\n"
    + "This is free software: you are free to change and redistribute it.\n"
    + "There is NO WARRANTY, to the extent permitted by law.\n"
    + "\n"
    + "Written by Jim Meyering.\n"
  }

  const IgnoringText: Bytes := "pwd: ignoring non-option arguments\n"

  const OnWriteError := OutputFailure("pwd: write error", 1, AtExit)

  // The last of -L and -P decides. Without either, POSIXLY_CORRECT selects -L.
  predicate UsesLogical(paths: PathChoice, env: map<string, string>)
  {
    paths.ChoseLogical? || (paths.NoChoice? && "POSIXLY_CORRECT" in env)
  }

  ghost function RunReport(operands: seq<string>, outcome: Directory.DirectoryOutcome): Report
  {
    var warning := if operands == [] then [] else [Diag(IgnoringText)];
    match outcome
    case DirectoryRecovered(directory) => Report(warning + [Out(Utf8.Encode(directory) + "\n")], 0)
    case DirectoryFailed(failure) => Report(warning + [Diag(Directory.DiagnosticText(failure))], 1)
  }

  ghost function MachineOf(io: BenchIO.IO): Directory.Machine
    reads io.fsRegion, io.directoryStateRegion, io.trustedNativeFailuresRegion
  {
    Directory.Machine(io.fs(), io.directoryTopology(), io.directoryPosition(), io.directoryObservations(),
                      io.statusObservations(), io.trustedNativeFailures(), io.namespaceHistory())
  }

  twostate predicate PreparedSpec(raw: PwdCmdRaw, io: BenchIO.IO, report: Report)
    reads io.fsRegion, io.directoryStateRegion, io.envRegion, io.trustedNativeFailuresRegion
  {
    match raw.mode
    case ModeHelp => io.fs() == old(io.fs()) && report == Printed(HelpText(), 0)
    case ModeVersion => io.fs() == old(io.fs()) && report == Printed(VersionText(), 0)
    case ModeRun =>
      // The search changes at most the working directory of pwd itself.
      io.fs().namespace == old(io.fs()).namespace && io.fs().inodes == old(io.fs()).inodes &&
      var env := old(io.env());
      exists outcome: Directory.DirectoryOutcome ::
        Directory.DirectorySelected(old(MachineOf(io)), UsesLogical(raw.paths, env), env, outcome) &&
        report == RunReport(raw.operands, outcome)
  }

  twostate predicate Spec(raw: PwdCmdRaw, io: BenchIO.IO, exit: int)
    reads io.fsRegion, io.directoryStateRegion, io.envRegion, io.trustedNativeFailuresRegion,
          io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  }
}
