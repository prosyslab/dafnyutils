include "MkdirSchema.dfy"
include "../../../core/CliText.dfy"
include "../../../core/Emission.dfy"

module MkdirSpec {
  import BenchIO
  import C = IOContract
  import CliText
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened Emission
  import opened MkdirSchema

  function HelpText(): Bytes
  {
    "Usage: mkdir [OPTION]... DIRECTORY...\n"
    + "Create the DIRECTORY(ies), if they do not already exist.\n"
    + "\n"
    + "Mandatory arguments to long options are mandatory for short options too.\n"
    + "  -m, --mode=MODE\n"
    + "         set file mode (as in chmod), not a=rwx - umask\n"
    + "  -p, --parents\n"
    + "         no error if existing, make parent directories as needed,\n"
    + "         with their file modes unaffected by any -m option\n"
    + "  -v, --verbose\n"
    + "         print a message for each created directory\n"
    + "  -Z\n"
    + "         set SELinux security context of each created directory\n"
    + "         to the default type\n"
    + "      --context[=CTX]\n"
    + "         like -Z, or if CTX is specified then set the\n"
    + "         SELinux or SMACK security context to CTX\n"
    + "      --help\n"
    + "         display this help and exit\n"
    + "      --version\n"
    + "         output version information and exit\n"
    + "\n"
    + "Report bugs to: bug-coreutils@gnu.org\n"
    + "GNU coreutils home page: <https://www.gnu.org/software/coreutils/>\n"
    + "General help using GNU software: <https://www.gnu.org/gethelp/>\n"
    + "Report any translation bugs to <https://translationproject.org/team/>\n"
    + "Full documentation <https://www.gnu.org/software/coreutils/mkdir>\n"
    + "or available locally via: info '(coreutils) mkdir invocation'\n"
  }

  function VersionText(): Bytes
  {
    "mkdir (GNU coreutils) 9.10.13-2cf49\n"
    + "Copyright (C) 2026 Free Software Foundation, Inc.\n"
    + "License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.\n"
    + "This is free software: you are free to change and redistribute it.\n"
    + "There is NO WARRANTY, to the extent permitted by law.\n"
    + "\n"
    + "Written by David MacKenzie.\n"
  }

  function MissingOperandText(): Bytes
  {
    "mkdir: missing operand\n" + CliText.TryHelpText("mkdir")
  }

  // The line that --verbose prints for a directory that was created.
  function CreatedText(quoted: Bytes): Bytes
  {
    "mkdir: created directory " + quoted + "\n"
  }

  function CannotCreateText(quoted: Bytes, reason: string): Bytes
  {
    "mkdir: cannot create directory " + quoted + ": " + Utf8.Encode(reason) + "\n"
  }

  const OnWriteError := OutputFailure("mkdir: write error", 1, AtExit)

  // mkdir asks for rwxrwxrwx. The system applies the umask.
  const RequestedMode := 511 as bv32

  // One call for each path, in order: call i takes the file system states[i] to states[i + 1] and ends with
  // errs[i], which is 0 for success.
  ghost predicate Creations(
    paths: seq<string>, states: seq<FileSystem>, errs: seq<int>,
    now: int, umask: bv32, trusted: C.ValidFilesystemObservations)
  {
    |states| == |paths| + 1 && |errs| == |paths| &&
    forall i | 0 <= i < |paths| ::
      C.CreateDirectorySpec(states[i], now, trusted, umask, states[i + 1], paths[i], RequestedMode,
                            errs[i] == 0, errs[i])
  }

  // What one operand prints: the diagnostic of a failed call, or with --verbose the name of the directory.
  ghost function OperandPart(verbose: bool, path: string, err: int): Part
  {
    if err != 0 then
      Diag(CannotCreateText(C.QuoteArgumentResult(Utf8.Encode(path)), C.CLocaleErrnoTextResult(err)))
    else
      Out(if verbose then CreatedText(C.QuoteafPathResult(path)) else [])
  }

  ghost function RunReport(verbose: bool, paths: seq<string>, errs: seq<int>): Report
    requires |errs| == |paths|
  {
    Report(seq(|paths|, i requires 0 <= i < |paths| => OperandPart(verbose, paths[i], errs[i])),
           if forall i | 0 <= i < |errs| :: errs[i] == 0 then 0 else 1)
  }

  // The file system effect of the run and what it prints.
  twostate predicate PreparedSpec(raw: MkdirCmdRaw, io: BenchIO.IO, report: Report)
    reads io.fsRegion
  {
    if raw.mode.ModeRun? && raw.operands != [] then
      exists states: seq<FileSystem>, errs: seq<int> ::
        Creations(raw.operands, states, errs, old(io.now()), old(io.umask()), old(io.trustedFilesystem())) &&
        states[0] == old(io.fs()) && states[|raw.operands|] == io.fs() &&
        report == RunReport(raw.verbose, raw.operands, errs)
    else
      io.fs() == old(io.fs()) &&
      report == match raw.mode
                case ModeHelp => Printed(HelpText(), 0)
                case ModeVersion => Printed(VersionText(), 0)
                case ModeRun => Rejected(MissingOperandText(), 1)
  }

  twostate predicate Spec(raw: MkdirCmdRaw, io: BenchIO.IO, exit: int)
    reads io.fsRegion, io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  }
}
