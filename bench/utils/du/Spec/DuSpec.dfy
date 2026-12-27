include "../../../core/World.dfy"
include "../../../core/IO.dfy"
include "../../../core/IOContract.dfy"
include "../../../core/StringEscaping.dfy"
include "DuSchema.dfy"

module DuSpec {
  import StreamWorld = BenchWorld
  import StreamContract = IOContract

  import Result = Results
  import BenchIO
  import BenchWorld
  import IOContract
  import Schema = DuSchema
  import Utf8 = Utf8Semantics
  import SE = StringEscaping

  function HelpTextSpec(): BenchWorld.Bytes
  {
    "Usage: du [OPTION]... [FILE]...\n"
    + "  or:  du [OPTION]... --files0-from=F\n"
    + "Summarize device usage of the set of FILEs, recursively for directories.\n"
    + "\n"
    + "Mandatory arguments to long options are mandatory for short options too.\n"
    + "  -0, --null\n"
    + "         end each output line with NUL, not newline\n"
    + "  -a, --all\n"
    + "         write counts for all files, not just directories\n"
    + "  -A, --apparent-size\n"
    + "         print apparent sizes rather than device usage;\n"
    + "         although the apparent size is usually smaller, it may be\n"
    + "         larger due to holes in ('sparse') files,\n"
    + "         internal fragmentation, indirect blocks, etc.\n"
    + "  -B, --block-size=SIZE\n"
    + "         scale sizes by SIZE before printing them; See SIZE format below;\n"
    + "         E.g., '-BM' prints sizes in units of 1,048,576 bytes\n"
    + "  -b, --bytes\n"
    + "         equivalent to '--apparent-size --block-size=1'\n"
    + "  -c, --total\n"
    + "         produce a grand total\n"
    + "  -D, --dereference-args\n"
    + "         dereference only symlinks that are listed on the command line\n"
    + "  -d, --max-depth=N\n"
    + "         print the total for a directory (or file, with --all)\n"
    + "         only if it is N or fewer levels below the command\n"
    + "         line argument;  --max-depth=0 is the same as --summarize\n"
    + "      --files0-from=F\n"
    + "         summarize device usage of the NUL-terminated file names\n"
    + "         specified in file F;  if F is -, read names from standard input\n"
    + "  -H\n"
    + "         equivalent to --dereference-args (-D)\n"
    + "  -h, --human-readable\n"
    + "         print sizes in human readable format (e.g., 1K 234M 2G)\n"
    + "      --inodes\n"
    + "         list inode usage information instead of block usage\n"
    + "  -k\n"
    + "         like --block-size=1K\n"
    + "  -L, --dereference\n"
    + "         dereference all symbolic links\n"
    + "  -l, --count-links\n"
    + "         count sizes many times if hard linked\n"
    + "  -m\n"
    + "         like --block-size=1M\n"
    + "  -P, --no-dereference\n"
    + "         don't follow any symbolic links (this is the default)\n"
    + "  -S, --separate-dirs\n"
    + "         for directories do not include size of subdirectories\n"
    + "      --si\n"
    + "         like -h, but use powers of 1000 not 1024\n"
    + "  -s, --summarize\n"
    + "         display only a total for each argument\n"
    + "  -t, --threshold=SIZE\n"
    + "         exclude entries smaller than SIZE if positive,\n"
    + "         or entries greater than SIZE if negative\n"
    + "      --time\n"
    + "         show time of the last modification of any file in the directory,\n"
    + "         or any of its subdirectories\n"
    + "      --time=WORD\n"
    + "         show time as WORD instead of modification time:\n"
    + "         atime, access, use, ctime or status\n"
    + "      --time-style=STYLE\n"
    + "         time/date format with --time; see TIME_STYLE below\n"
    + "  -X, --exclude-from=FILE\n"
    + "         exclude files that match any pattern in FILE\n"
    + "      --exclude=PATTERN\n"
    + "         exclude files that match PATTERN\n"
    + "  -x, --one-file-system\n"
    + "         skip directories on different file systems\n"
    + "      --help\n"
    + "         display this help and exit\n"
    + "      --version\n"
    + "         output version information and exit\n"
    + "\n"
    + "Display values are in units of the first available SIZE from --block-size,\n"
    + "and the DU_BLOCK_SIZE, BLOCK_SIZE and BLOCKSIZE environment variables.\n"
    + "Otherwise, units default to 1024 bytes (or 512 if POSIXLY_CORRECT is set).\n"
    + "\n"
    + "The SIZE argument is an integer and optional unit (example: 10K is 10*1024).\n"
    + "Units are K,M,G,T,P,E,Z,Y,R,Q (powers of 1024) or KB,MB,... (powers of 1000).\n"
    + "Binary prefixes can be used, too: KiB=K, MiB=M, and so on.\n"
    + "\n"
    + "The --time-style STYLE argument can be full-iso, long-iso, iso, or +FORMAT.\n"
    + "FORMAT is interpreted like in date(1).\n"
    + "Also the TIME_STYLE environment variable sets the default style to use.\n"
    + "\n"
    + "Report bugs to: bug-coreutils@gnu.org\n"
    + "GNU coreutils home page: <https://www.gnu.org/software/coreutils/>\n"
    + "General help using GNU software: <https://www.gnu.org/gethelp/>\n"
    + "Report any translation bugs to <https://translationproject.org/team/>\n"
    + "Full documentation <https://www.gnu.org/software/coreutils/du>\n"
    + "or available locally via: info '(coreutils) du invocation'\n"
  }

  function VersionTextSpec(): BenchWorld.Bytes
  {
    "du (GNU coreutils) 9.10.13-2cf49\n"
    + "Copyright (C) 2026 Free Software Foundation, Inc.\n"
    + "License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.\n"
    + "This is free software: you are free to change and redistribute it.\n"
    + "There is NO WARRANTY, to the extent permitted by law.\n"
    + "\n"
    + "Written by Torbjorn Granlund, David MacKenzie, Paul Eggert,\n"
    + "and Jim Meyering.\n"
  }

  function UnsupportedAccountingMessageSpec(): BenchWorld.Bytes
  {
    "du: this benchmark supports apparent byte counts only; use -b or --bytes\n"
  }

  function ErrnoText(err: BenchWorld.IOError): string
  {
    match err
    case NoSuchFile => "No such file or directory"
    case IsDirectory => "Is a directory"
    case NotDirectory => "Not a directory"
    case PermissionDenied => "Permission denied"
    case InvalidPath => "Too many levels of symbolic links"
    case Other(msg) => msg
    case ReadFailure(_, message, _, _) => message
    case NativeFailure(_, message) => message
    case WriteFailure(_, message, _, _) => message
    case StreamFailure(_, message, _, _) => message
    case TimeParseFailure(message, _, _) => message
  }

  function ErrorMessageSpecPart1(): StreamWorld.Bytes
  {
    "du: cannot access "
  }

  function ErrorMessageSpecPart2(): StreamWorld.Bytes
  {
    ": "
  }

  function ErrorMessageSpecPart3(): StreamWorld.Bytes
  {
    "\n"
  }

  function ErrorMessageSpec(path: BenchWorld.Path, err: BenchWorld.IOError): BenchWorld.Bytes
  {
    ErrorMessageSpecPart1() + SE.SpecQuoteAfBytes(Utf8.Encode(path)) +
    ErrorMessageSpecPart2() + Utf8.Encode(ErrnoText(err)) + ErrorMessageSpecPart3()
  }

  function DigitChar(d: nat): char
    requires d < 10
  {
    if d == 0 then '0'
    else if d == 1 then '1'
    else if d == 2 then '2'
    else if d == 3 then '3'
    else if d == 4 then '4'
    else if d == 5 then '5'
    else if d == 6 then '6'
    else if d == 7 then '7'
    else if d == 8 then '8'
    else '9'
  }

  function NatText(n: nat): string
    ensures forall i: nat | i < |NatText(n)| :: '0' <= NatText(n)[i] <= '9'
    decreases n
  {
    if n < 10 then
      [DigitChar(n)]
    else
      NatText(n / 10) + [DigitChar(n % 10)]
  }

  function CountLineSpecPart1(): StreamWorld.Bytes
  {
    "\t"
  }

  function CountLineSpecPart2(): StreamWorld.Bytes
  {
    "\n"
  }

  function CountLineSpec(size: nat, path: BenchWorld.Path): BenchWorld.Bytes
  {
    NatText(size) + CountLineSpecPart1() + Utf8.Encode(path) + CountLineSpecPart2()
  }

  ghost predicate FileObservationRelation(
    cmd: Schema.DuCmd,
    preFs: BenchWorld.FileSystem, preStreams: (BenchWorld.TrustedStreamRequest) -> BenchWorld.TrustedStreamResult,
    observations: map<nat, BenchWorld.IOResult<BenchWorld.Bytes>>
  )
  {
    (forall i: nat :: i in observations.Keys <==> i < |cmd.operands|) &&
    forall i: nat | i < |cmd.operands| ::
      observations[i] == IOContract.ObservedReadFileResultFields(preFs, preStreams, cmd.operands[i])
  }

  function OutputPieceSpec(path: BenchWorld.Path, result: BenchWorld.IOResult<BenchWorld.Bytes>): BenchWorld.Bytes
  {
    match result
    case Ok(data) => CountLineSpec(|data|, path)
    case Err(_) => []
  }

  function ErrorPieceSpec(path: BenchWorld.Path, result: BenchWorld.IOResult<BenchWorld.Bytes>): BenchWorld.Bytes
  {
    match result
    case Ok(_) => []
    case Err(err) => ErrorMessageSpec(path, err)
  }

  ghost predicate PieceSequencesRelation(
    cmd: Schema.DuCmd,
    observations: map<nat, BenchWorld.IOResult<BenchWorld.Bytes>>,
    outputPieces: seq<BenchWorld.Bytes>,
    errorPieces: seq<BenchWorld.Bytes>
  )
  {
    |outputPieces| == |cmd.operands| &&
    |errorPieces| == |cmd.operands| &&
    forall i: nat | i < |cmd.operands| ::
      i in observations.Keys &&
      outputPieces[i] == OutputPieceSpec(cmd.operands[i], observations[i]) &&
      errorPieces[i] == ErrorPieceSpec(cmd.operands[i], observations[i])
  }

  ghost predicate FragmentsConcatenate(
    fragments: seq<BenchWorld.Bytes>,
    combined: BenchWorld.Bytes,
    cuts: seq<nat>
  )
  {
    |cuts| == |fragments| + 1 &&
    cuts[0] == 0 &&
    cuts[|fragments|] == |combined| &&
    forall i: nat {:trigger cuts[i + 1], fragments[i]} | i < |fragments| ::
      cuts[i] <= cuts[i + 1] &&
      cuts[i + 1] <= |combined| &&
      cuts[i + 1] == cuts[i] + |fragments[i]| &&
      combined[cuts[i]..cuts[i + 1]] == fragments[i]
  }

  ghost predicate RunRelation(
    cmd: Schema.DuCmd,
    preFs: BenchWorld.FileSystem, preStreams: (BenchWorld.TrustedStreamRequest) -> BenchWorld.TrustedStreamResult,
    output: BenchWorld.Bytes,
    errors: BenchWorld.Bytes,
    exit: int
  )
  {
    exists observations: map<nat, BenchWorld.IOResult<BenchWorld.Bytes>>,
      outputPieces: seq<BenchWorld.Bytes>,
      outputCuts: seq<nat>,
      errorPieces: seq<BenchWorld.Bytes>,
      errorCuts: seq<nat> ::
      FileObservationRelation(cmd, preFs, preStreams, observations) &&
      PieceSequencesRelation(cmd, observations, outputPieces, errorPieces) &&
      FragmentsConcatenate(outputPieces, output, outputCuts) &&
      FragmentsConcatenate(errorPieces, errors, errorCuts) &&
      exit ==
      (if exists i: nat ::
            i < |cmd.operands| && observations[i].Err?
       then 1
       else 0)
  }


  function WriteErrorTextPart1(): StreamWorld.Bytes
  {
    "du: write error: "
  }

  function WriteErrorTextPart2(): StreamWorld.Bytes
  {
    "\n"
  }

  function WriteErrorText(reason: string): StreamWorld.Bytes
  {
    WriteErrorTextPart1() + Utf8.Encode(reason) + WriteErrorTextPart2()
  }

  ghost predicate EmissionOutcomeFields(
    beforeOut: StreamWorld.Bytes, beforeErr: StreamWorld.Bytes,
    afterOut: StreamWorld.Bytes, afterErr: StreamWorld.Bytes,
    observations: (StreamWorld.TrustedStreamRequest) -> StreamWorld.TrustedStreamResult,
    output: StreamWorld.Bytes, diagnostics: StreamWorld.Bytes,
    normalExit: int, exit: int,
    committed: nat, outErr: int, errCommitted: nat, errErr: int
  )
  {
    (if |output| == 0 then afterOut == beforeOut && committed == 0 && outErr == 0
     else StreamContract.WriteStdoutSpec(beforeOut, observations, afterOut, output, committed, outErr)) &&
    var finalDiagnostics := diagnostics +
                            (if outErr == 0 then [] else WriteErrorText(StreamContract.CLocaleErrnoTextResult(outErr)));
    (if |finalDiagnostics| == 0 then afterErr == beforeErr && errCommitted == 0 && errErr == 0
     else StreamContract.WriteStderrSpec(beforeErr, observations, afterErr, finalDiagnostics, errCommitted, errErr)) &&
    exit == (if outErr != 0 || errErr != 0 then 1 else normalExit)
  }

  ghost predicate EmissionFields(
    beforeOut: StreamWorld.Bytes, beforeErr: StreamWorld.Bytes,
    afterOut: StreamWorld.Bytes, afterErr: StreamWorld.Bytes,
    observations: (StreamWorld.TrustedStreamRequest) -> StreamWorld.TrustedStreamResult,
    output: StreamWorld.Bytes, diagnostics: StreamWorld.Bytes,
    normalExit: int, exit: int
  )
  {
    exists committed: nat, outErr: int, errCommitted: nat, errErr: int ::
      EmissionOutcomeFields(beforeOut, beforeErr, afterOut, afterErr, observations,
                            output, diagnostics, normalExit, exit,
                            committed, outErr, errCommitted, errErr)
  }
  twostate predicate PreparedSpec(raw: Schema.DuCmdRaw, io: BenchIO.IO, exit: int, plannedStdout: StreamWorld.Bytes, plannedStderr: StreamWorld.Bytes)
  {
    var cmd := Schema.Command(raw);
    if cmd.mode == Schema.ModeHelp then
      plannedStdout == [] + HelpTextSpec() &&
      plannedStderr == [] &&
      exit == 0
    else if cmd.mode == Schema.ModeVersion then
      plannedStdout == [] + VersionTextSpec() &&
      plannedStderr == [] &&
      exit == 0
    else if cmd.mode == Schema.ModeUnsupportedAccounting then
      plannedStdout == [] &&
      plannedStderr == [] + UnsupportedAccountingMessageSpec() &&
      exit == 1
    else
      exists output: BenchWorld.Bytes, errors: BenchWorld.Bytes ::
        RunRelation(cmd, old(io.fs()), old(io.trustedStreams()), output, errors, exit) &&
        plannedStdout == [] + output &&
        plannedStderr == [] + errors
  }

  twostate predicate Spec(raw: Schema.DuCmdRaw, io: BenchIO.IO, exit: int)
    reads io.Footprint()
  {
    exists output: StreamWorld.Bytes, diagnostics: StreamWorld.Bytes, normalExit: int ::
      PreparedSpec(raw, io, normalExit, output, diagnostics) &&
      EmissionFields(old(io.stdout()), old(io.stderr()), io.stdout(), io.stderr(),
                     io.trustedStreams(), output, diagnostics, normalExit, exit)
  }
}
