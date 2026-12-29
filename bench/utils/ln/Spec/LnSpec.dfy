include "LnSchema.dfy"
include "../../../core/CliText.dfy"
include "../../../core/Emission.dfy"
include "../../../core/PathNames.dfy"
include "../../../core/StringEscaping.dfy"

module LnSpec {
  import BenchIO
  import C = IOContract
  import Errno = Errnos
  import CliText
  import Utf8 = Utf8Semantics
  import PathNames
  import Quote = StringEscaping
  import opened BenchWorld
  import opened Emission
  import opened LnSchema

  function HelpText(): Bytes
  {
    "Usage: ln [OPTION]... [-T] TARGET LINK_NAME\n"
    + "  or:  ln [OPTION]... TARGET\n"
    + "  or:  ln [OPTION]... TARGET... DIRECTORY\n"
    + "  or:  ln [OPTION]... -t DIRECTORY TARGET...\n"
    + "In the 1st form, create a link to TARGET with the name LINK_NAME.\n"
    + "In the 2nd form, create a link to TARGET in the current directory.\n"
    + "In the 3rd and 4th forms, create links to each TARGET in DIRECTORY.\n"
    + "Create hard links by default, symbolic links with --symbolic.\n"
    + "By default, each destination (name of new link) should not already exist.\n"
    + "When creating hard links, each TARGET must exist.  Symbolic links\n"
    + "can hold arbitrary text; if later resolved, a relative link is\n"
    + "interpreted in relation to its parent directory.\n"
    + "\n"
    + "Mandatory arguments to long options are mandatory for short options too.\n"
    + "      --backup[=CONTROL]\n"
    + "         make a backup of each existing destination file\n"
    + "  -b\n"
    + "         like --backup but does not accept an argument\n"
    + "  -d, -F, --directory\n"
    + "         allow the superuser to attempt to hard link directories,\n"
    + "         if supported by the system\n"
    + "  -f, --force\n"
    + "         remove existing destination files\n"
    + "  -i, --interactive\n"
    + "         prompt whether to remove destinations\n"
    + "  -L, --logical\n"
    + "         dereference TARGETs that are symbolic links\n"
    + "  -n, --no-dereference\n"
    + "         treat LINK_NAME as a normal file\n"
    + "         if it is a symbolic link to a directory\n"
    + "  -P, --physical\n"
    + "         make hard links directly to symbolic links\n"
    + "  -r, --relative\n"
    + "         with -s, create links relative to link location\n"
    + "  -s, --symbolic\n"
    + "         make symbolic links instead of hard links\n"
    + "  -S, --suffix=SUFFIX\n"
    + "         override the usual backup suffix\n"
    + "  -t, --target-directory=DIRECTORY\n"
    + "         specify the DIRECTORY in which to create the links\n"
    + "  -T, --no-target-directory\n"
    + "         treat LINK_NAME as a normal file always\n"
    + "  -v, --verbose\n"
    + "         print name of each linked file\n"
    + "      --help\n"
    + "         display this help and exit\n"
    + "      --version\n"
    + "         output version information and exit\n"
    + "\n"
    + "The backup suffix is '~', unless set with --suffix or SIMPLE_BACKUP_SUFFIX.\n"
    + "The version control method may be selected via the --backup option or through\n"
    + "the VERSION_CONTROL environment variable.  Here are the values:\n"
    + "\n"
    + "  none, off       never make backups (even if --backup is given)\n"
    + "  numbered, t     make numbered backups\n"
    + "  existing, nil   numbered if numbered backups exist, simple otherwise\n"
    + "  simple, never   always make simple backups\n"
    + "\n"
    + "Using -s ignores -L and -P.  Otherwise, the last option specified controls\n"
    + "behavior when a TARGET is a symbolic link, defaulting to -P.\n"
    + "\n"
    + "Report bugs to: bug-coreutils@gnu.org\n"
    + "GNU coreutils home page: <https://www.gnu.org/software/coreutils/>\n"
    + "General help using GNU software: <https://www.gnu.org/gethelp/>\n"
    + "Report any translation bugs to <https://translationproject.org/team/>\n"
    + "Full documentation <https://www.gnu.org/software/coreutils/ln>\n"
    + "or available locally via: info '(coreutils) ln invocation'\n"
  }

  function VersionText(): Bytes
  {
    "ln (GNU coreutils) 9.10.13-2cf49\n"
    + "Copyright (C) 2026 Free Software Foundation, Inc.\n"
    + "License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.\n"
    + "This is free software: you are free to change and redistribute it.\n"
    + "There is NO WARRANTY, to the extent permitted by law.\n"
    + "\n"
    + "Written by Mike Parker and David MacKenzie.\n"
  }

  function MissingOperandText(): Bytes
  {
    "ln: missing file operand\n" + CliText.TryHelpText("ln")
  }

  // The last operand of three or more has to be a directory.
  function TargetText(quoted: Bytes, reason: string): Bytes
  {
    "ln: target " + quoted + ": " + Utf8.Encode(reason) + "\n"
  }

  function AccessText(quotedSource: Bytes, reason: string): Bytes
  {
    "ln: failed to access " + quotedSource + ": " + Utf8.Encode(reason) + "\n"
  }

  // `quotedSource` is quoted only where the shell needs it (GNU quotef).
  function DirectoryLinkText(quotedSource: Bytes): Bytes
  {
    "ln: " + quotedSource + ": hard link not allowed for directory\n"
  }

  // The line for a symbolic link `name` to `source` that the system refused with `err`.
  function SymlinkText(name: string, source: string, err: int, reason: string): Bytes
  {
    "ln: failed to create symbolic link " + Quote.SpecQuoteAfBytes(Utf8.Encode(name))
    + (if err != Errno.ENAMETOOLONG && source != "" then []
       else " -> " + Quote.SpecQuoteAfBytes(Utf8.Encode(source)))
    + ": " + Utf8.Encode(reason) + "\n"
  }

  // The line for a hard link `name` to `source` that the system refused with `err`.
  function HardLinkText(name: string, source: string, err: int, reason: string): Bytes
  {
    "ln: failed to create hard link "
    + (if err == Errno.EMLINK then "to " + Quote.SpecQuoteAfBytes(Utf8.Encode(source))
       else if err == Errno.EEXIST || err == Errno.ENOSPC || err == Errno.EDQUOT || err == Errno.EROFS then
         Quote.SpecQuoteAfBytes(Utf8.Encode(name))
       else Quote.SpecQuoteAfBytes(Utf8.Encode(name)) + " => " + Quote.SpecQuoteAfBytes(Utf8.Encode(source)))
    + ": " + Utf8.Encode(reason) + "\n"
  }

  const OnWriteError := OutputFailure("ln: write error", 1, AtExit)

  // The last component of `source` without the slashes that end it; empty if `source` is empty or all slashes.
  ghost predicate LinkBase(source: string, base: string)
  {
    if PathNames.SlashesOnly(source) then base == ""
    else exists parent: string, trailing: string :: PathNames.LastComponentSplit(source, parent, base, trailing)
  }

  // What a link in `directory` is called before its last component: the directory with one slash after it. A
  // directory that is all slashes is kept as it is.
  ghost predicate DirectoryPrefix(directory: string, prefix: string)
  {
    if PathNames.SlashesOnly(directory) then prefix == directory
    else exists trimmed: string :: PathNames.WithoutTrailingSlashes(directory, trimmed) && prefix == trimmed + "/"
  }

  // One link that a run tries to make: the file system before and after, the errno (0 for success) and the
  // diagnostic, which is empty for a success.
  datatype Creation = Creation(before: FileSystem, after: FileSystem, err: int, note: Bytes)

  // The system call that makes `name` a link to `source`. A symbolic link holds `source` as it was typed. A hard
  // link to a symbolic link is a link to the symbolic link itself (-P, the default).
  ghost predicate SystemLink(
    symbolic: bool, now: int, credentials: ProcessCredentials,
    trusted: TrustedFilesystemRequest -> TrustedFilesystemResult, failures: NativeFailureRequest -> int,
    source: Path, name: Path, call: Creation)
  {
    if symbolic then
      C.CreateSymlinkSpec(call.before, now, credentials, failures, call.after, name, source, call.err == 0, call.err)
    else C.CreateHardLinkSpec(call.before, now, trusted, call.after, source, name, call.err == 0, call.err, false)
  }

  // The diagnostic for the result of a link. After a refused hard link GNU looks at the source, without following
  // a final symbolic link: a missing source and a directory have their own lines.
  ghost predicate Diagnosed(
    symbolic: bool, failures: NativeFailureRequest -> int, source: Path, name: Path, call: Creation)
  {
    var reason := C.CLocaleErrnoTextResult(call.err);
    if call.err == 0 then call.note == []
    else if symbolic then call.note == SymlinkText(name, source, call.err, reason)
    else exists ok: bool, isDir: bool, statErr: int ::
           C.IsDirectorySpec(call.after, failures, source, false, ok, isDir, statErr) &&
           call.note ==
           if !ok then
             AccessText(Quote.SpecQuoteAfBytes(Utf8.Encode(source)), C.CLocaleErrnoTextResult(statErr))
           else if isDir then DirectoryLinkText(Quote.SpecQuoteFBytes(Utf8.Encode(source)))
           else HardLinkText(name, source, call.err, reason)
  }

  // A link to `source` inside `directory`, named after the last component of `source`. GNU passes that component
  // to the system, so a source without one fails like a link with an empty name.
  ghost predicate LinkInside(
    symbolic: bool, now: int, credentials: ProcessCredentials,
    trusted: TrustedFilesystemRequest -> TrustedFilesystemResult, failures: NativeFailureRequest -> int,
    directory: Path, source: Path, call: Creation)
  {
    exists base: string, prefix: string ::
      LinkBase(source, base) && DirectoryPrefix(directory, prefix) &&
      (if base == "" then call.after == call.before && call.err == Errno.ENOENT
       else SystemLink(symbolic, now, credentials, trusted, failures, source, prefix + base, call)) &&
      Diagnosed(symbolic, failures, source, prefix + base, call)
  }

  // Whether the link `name` goes inside `name` after the direct link failed with `err`: `name` exists, is no
  // directory or is invalid, and names a directory or a symbolic link to one.
  ghost predicate LinksInto(
    fs: FileSystem, failures: NativeFailureRequest -> int, name: Path, err: int, inside: bool)
  {
    if err in {Errno.EEXIST, Errno.ENOTDIR, Errno.EINVAL} then
      exists ok: bool, isDir: bool, statErr: int ::
        C.IsDirectorySpec(fs, failures, name, true, ok, isDir, statErr) && inside == (ok && isDir)
    else !inside
  }

  // `ln TARGET LINK_NAME`. GNU first tries LINK_NAME itself, and links into it only if that fails as above.
  ghost predicate LinkAs(
    symbolic: bool, now: int, credentials: ProcessCredentials,
    trusted: TrustedFilesystemRequest -> TrustedFilesystemResult, failures: NativeFailureRequest -> int,
    before: FileSystem, source: Path, name: Path, call: Creation)
  {
    exists first: Creation, inside: bool ::
      first.before == before && SystemLink(symbolic, now, credentials, trusted, failures, source, name, first) &&
      LinksInto(first.after, failures, name, first.err, inside) &&
      if inside then
        call.before == first.after && LinkInside(symbolic, now, credentials, trusted, failures, name, source, call)
      else call == first.(note := call.note) && Diagnosed(symbolic, failures, source, name, call)
  }

  // Every diagnostic is one line, and any of them makes the run fail.
  ghost function RunReport(calls: seq<Creation>): Report
  {
    Report(seq(|calls|, k requires 0 <= k < |calls| => Diag(calls[k].note)),
           if forall k | 0 <= k < |calls| :: calls[k].note == [] then 0 else 1)
  }

  // The links of a run with operands: one for each source in order, each on the file system that the one before
  // left. A single operand is linked into the current directory.
  ghost predicate Links(
    raw: LnCmdRaw, now: int, credentials: ProcessCredentials,
    trusted: TrustedFilesystemRequest -> TrustedFilesystemResult, failures: NativeFailureRequest -> int,
    before: FileSystem, after: FileSystem, calls: seq<Creation>)
  {
    var operands := raw.operands;
    if |operands| == 2 then
      |calls| == 1 && calls[0].after == after &&
      LinkAs(raw.symbolic, now, credentials, trusted, failures, before, operands[0], operands[1], calls[0])
    else
      operands != [] &&
      var directory := if |operands| == 1 then "." else operands[|operands| - 1];
      var sources := if |operands| == 1 then operands else operands[..|operands| - 1];
      |calls| == |sources| && calls[0].before == before && calls[|calls| - 1].after == after &&
      (forall k {:trigger calls[k]} | 0 < k < |calls| :: calls[k].before == calls[k - 1].after) &&
      forall k {:trigger calls[k]} | 0 <= k < |calls| ::
        LinkInside(raw.symbolic, now, credentials, trusted, failures, directory, sources[k], calls[k])
  }

  // The links that a run with operands makes and what it prints.
  twostate predicate Linked(raw: LnCmdRaw, io: BenchIO.IO, report: Report)
    reads io.fsRegion
  {
    exists calls: seq<Creation> ::
      Links(raw, old(io.now()), old(io.credentials()), old(io.trustedFilesystem()), old(io.trustedNativeFailures()),
            old(io.fs()), io.fs(), calls) &&
      report == RunReport(calls)
  }

  // The file system effect of the run and what it prints.
  twostate predicate PreparedSpec(raw: LnCmdRaw, io: BenchIO.IO, report: Report)
    reads io.fsRegion
  {
    if raw.mode.ModeRun? && |raw.operands| >= 3 then
      var directory := raw.operands[|raw.operands| - 1];
      exists ok: bool, isDir: bool, err: int ::
        C.IsDirectorySpec(old(io.fs()), old(io.trustedNativeFailures()), directory, true, ok, isDir, err) &&
        if ok && isDir then Linked(raw, io, report)
        else
          io.fs() == old(io.fs()) &&
          report == Rejected(TargetText(Quote.SpecQuoteAfBytes(Utf8.Encode(directory)),
                                        C.CLocaleErrnoTextResult(if ok then Errno.ENOTDIR else err)), 1)
    else if raw.mode.ModeRun? && raw.operands != [] then Linked(raw, io, report)
    else
      io.fs() == old(io.fs()) &&
      report == match raw.mode
                case ModeHelp => Printed(HelpText(), 0)
                case ModeVersion => Printed(VersionText(), 0)
                case ModeRun => Rejected(MissingOperandText(), 1)
  }

  twostate predicate Spec(raw: LnCmdRaw, io: BenchIO.IO, exit: int)
    reads io.fsRegion, io.stdoutRegion, io.stderrRegion
  {
    exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
  }
}
