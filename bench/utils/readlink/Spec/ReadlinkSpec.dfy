include "ReadlinkSchema.dfy"
include "../../../core/CliText.dfy"
include "../../../core/Emission.dfy"
include "../../../core/StringEscaping.dfy"

module ReadlinkSpec {
  import BenchIO
  import C = IOContract
  import CliText
  import R = Results
  import SE = StringEscaping
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened Emission
  import opened ReadlinkSchema

  function HelpText(): Bytes
  {
    "Usage: readlink [OPTION]... FILE...\n"
    + "Print value of a symbolic link or canonical file name\n"
    + "\n"
    + "  -f, --canonicalize\n"
    + "         canonicalize by following every symlink\n"
    + "         in every component of the given name recursively;\n"
    + "         all but the last component must exist\n"
    + "  -e, --canonicalize-existing\n"
    + "         canonicalize by following every symlink\n"
    + "         in every component of the given name recursively;\n"
    + "         all components must exist\n"
    + "  -m, --canonicalize-missing\n"
    + "         canonicalize by following every symlink\n"
    + "         in every component of the given name recursively,\n"
    + "         without requirements on components existence\n"
    + "  -n, --no-newline\n"
    + "         do not output the trailing delimiter\n"
    + "  -q, --quiet\n"
    + "  -s, --silent\n"
    + "         suppress most error messages\n"
    + "         (on by default if POSIXLY_CORRECT is not set)\n"
    + "  -v, --verbose\n"
    + "         report error messages\n"
    + "         (on by default if POSIXLY_CORRECT is set)\n"
    + "  -z, --zero\n"
    + "         end each output line with NUL, not newline\n"
    + "      --help\n"
    + "         display this help and exit\n"
    + "      --version\n"
    + "         output version information and exit\n"
    + "\n"
    + "Report bugs to: bug-coreutils@gnu.org\n"
    + "GNU coreutils home page: <https://www.gnu.org/software/coreutils/>\n"
    + "General help using GNU software: <https://www.gnu.org/gethelp/>\n"
    + "Report any translation bugs to <https://translationproject.org/team/>\n"
    + "Full documentation <https://www.gnu.org/software/coreutils/readlink>\n"
    + "or available locally via: info '(coreutils) readlink invocation'\n"
  }

  function VersionText(): Bytes
  {
    "readlink (GNU coreutils) 9.10.13-2cf49\n"
    + "Copyright (C) 2026 Free Software Foundation, Inc.\n"
    + "License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.\n"
    + "This is free software: you are free to change and redistribute it.\n"
    + "There is NO WARRANTY, to the extent permitted by law.\n"
    + "\n"
    + "Written by Dmitry V. Levin.\n"
  }


  function MissingOperandText(): Bytes
  {
    "readlink: missing operand\n" + CliText.TryHelpText("readlink")
  }

  function NoNewlineWarningText(): Bytes
  {
    "readlink: ignoring --no-newline with multiple arguments\n"
  }

  function PathErrorText(path: string, reason: string): Bytes
  {
    "readlink: " + SE.SpecQuoteFBytes(Utf8.Encode(path)) + ": " + Utf8.Encode(reason) + "\n"
  }

  const OnWriteError := OutputFailure("readlink: write error", 1, AtNextOutput)

  // --no-newline is ignored with a warning if there is more than one name.
  function Warnings(raw: ReadlinkCmdRaw): seq<Part>
  {
    if raw.noNewline && |raw.operands| > 1 then [Diag(NoNewlineWarningText())] else []
  }

  function Delimiter(raw: ReadlinkCmdRaw): Bytes
  {
    if raw.noNewline && |raw.operands| == 1 then [] else if raw.zero then ['\0'] else "\n"
  }

  // The part that one name prints: the text of the link, or a diagnostic if `verbose`.
  ghost function NamePart(raw: ReadlinkCmdRaw, verbose: bool, path: string, result: IOResult<Path>): Part
  {
    match result
    case Ok(target) => Out(Utf8.Encode(target) + Delimiter(raw))
    case Err(error) => Diag(if verbose then PathErrorText(path, ErrorReason(error)) else [])
  }

  // What one of the reads of the run answered for `path`, from the working directory `start`. The count of
  // calls in the context only tells the reads apart: which one it was is not stated. An empty name is not read.
  ghost predicate ReadAnswer(
    fs: FileSystem, failures: NativeFailureRequest -> int, start: CwdContext, path: string, result: IOResult<Path>)
  {
    if path == "" then result == R.Err(NoSuchFile)
    else exists ordinal: nat :: C.ReadLinkAtCwdSpec(fs, start.(ordinal := ordinal), failures, path, result)
  }

  // Without -q, -s or -v, errors are reported only if POSIXLY_CORRECT is set, which also overrides -q and -s.
  twostate predicate PreparedSpec(raw: ReadlinkCmdRaw, io: BenchIO.IO, report: Report)
    reads io.directoryStateRegion, io.fsRegion, io.envRegion, io.trustedNativeFailuresRegion
  {
    io.directoryModel() == old(io.directoryModel()) &&
    // The working directory stays: reads change no more than the count of calls.
    io.cwdContext() == old(io.cwdContext()).(ordinal := io.cwdContext().ordinal) &&
    if !raw.mode.ModeRun? then
      report == Printed(if raw.mode.ModeHelp? then HelpText() else VersionText(), 0)
    else if raw.operands == [] then
      report == Rejected(MissingOperandText(), 1)
    else
      var verbose := raw.verbose || "POSIXLY_CORRECT" in old(io.env());
      exists results: seq<IOResult<Path>>, names: seq<Part> ::
        var count := |raw.operands|;
        |results| == count && |names| == count &&
        (forall i: nat | i < count ::
           ReadAnswer(old(io.fs()), old(io.trustedNativeFailures()), old(io.cwdContext()), raw.operands[i],
                      results[i]) &&
           names[i] == NamePart(raw, verbose, raw.operands[i], results[i])) &&
        report == Report(Warnings(raw) + names, if forall i: nat | i < count :: results[i].Ok? then 0 else 1)
  }

  twostate predicate Spec(raw: ReadlinkCmdRaw, io: BenchIO.IO, exit: int)
    reads io.stdoutRegion, io.stderrRegion, io.directoryStateRegion, io.fsRegion, io.envRegion,
          io.trustedNativeFailuresRegion
  {
    exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  }
}
