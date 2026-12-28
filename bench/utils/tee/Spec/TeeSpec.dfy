include "TeeSchema.dfy"
include "../../../core/Emission.dfy"
include "../../../core/Sequences.dfy"
include "../../../core/StringEscaping.dfy"

module TeeSpec {
  import BenchIO
  import C = IOContract
  import Errnos
  import StringEscaping
  import Utf8 = Utf8Semantics
  import opened BenchWorld
  import opened Emission
  import opened Sequences
  import opened TeeSchema

  function HelpText(): Bytes
  {
    @"Usage: tee [OPTION]... [FILE]...
Copy standard input to each FILE, and also to standard output.

  -a, --append
         append to the given FILEs, do not overwrite
  -i, --ignore-interrupts
         ignore interrupt signals
  -p
         operate in a more appropriate MODE with pipes
      --output-error[=MODE]
         set behavior on write error.  See MODE below
      --help
         display this help and exit
      --version
         output version information and exit

MODE determines behavior with write errors on the outputs:
  warn           diagnose errors writing to any output
  warn-nopipe    diagnose errors writing to any output not a pipe
  exit           exit on error writing to any output
  exit-nopipe    exit on error writing to any output not a pipe
The default MODE for the -p option is 'warn-nopipe'.
With ""nopipe"" MODEs, exit immediately if all outputs become broken pipes.
The default operation when --output-error is not specified, is to
exit immediately on error writing to a pipe, and diagnose errors
writing to non pipe outputs.

Report bugs to: bug-coreutils@gnu.org
GNU coreutils home page: <https://www.gnu.org/software/coreutils/>
General help using GNU software: <https://www.gnu.org/gethelp/>
Report any translation bugs to <https://translationproject.org/team/>
Full documentation <https://www.gnu.org/software/coreutils/tee>
or available locally via: info '(coreutils) tee invocation'
"
  }

  function VersionText(): Bytes
  {
    @"tee (GNU coreutils) 9.10.13-2cf49
Copyright (C) 2026 Free Software Foundation, Inc.
License GPLv3+: GNU GPL version 3 or later <https://gnu.org/licenses/gpl.html>.
This is free software: you are free to change and redistribute it.
There is NO WARRANTY, to the extent permitted by law.

Written by Mike Parker, Richard M. Stallman, and David MacKenzie.
"
  }

  // Only --help and --version report a failed write this way. A copying run uses StandardOutputText.
  const OnWriteError := OutputFailure("tee: write error", 1, AtExit)

  function StandardOutputText(reason: string): Bytes
  {
    "tee: 'standard output': " + Utf8.Encode(reason) + "\n"
  }

  function OutputErrorText(path: Path, reason: string): Bytes
  {
    "tee: " + StringEscaping.SpecQuoteFBytes(Utf8.Encode(path)) + ": " + Utf8.Encode(reason) + "\n"
  }

  function ReadErrorText(reason: string): Bytes
  {
    "tee: read error: " + Utf8.Encode(reason) + "\n"
  }

  function CloseInputText(reason: string): Bytes
  {
    "tee: standard input: " + Utf8.Encode(reason) + "\n"
  }

  // Writing or, with -a, appending `data` to `path` in the file system `before` gave `result` and `after`.
  ghost predicate FileWritten(
    append: bool, path: Path, data: Bytes, before: FileSystem, after: FileSystem, result: IOResult<WriteReceipt>,
    umask: bv32, now: int, credentials: ProcessCredentials,
    files: TrustedFilesystemRequest -> TrustedFilesystemResult
  )
  {
    if append then
      C.AppendFileSpec(before, umask, now, credentials, files, after, path, data, result.Ok?,
                       C.ResultErrno(result), C.WriteResultCommitted(result), C.WriteResultStage(result))
    else
      C.WriteFileSpec(before, umask, now, credentials, files, after, path, data, result.Ok?,
                      C.ResultErrno(result), C.WriteResultCommitted(result), C.WriteResultStage(result))
  }

  // When GNU meets a failed output: as it opens the files, while it copies or as it closes them.
  datatype Phase = Opening | Writing | Closing

  predicate FailedIn(result: IOResult<WriteReceipt>, phase: Phase)
  {
    result.Err? &&
    phase ==
    match C.WriteResultStage(result)
    case WriteOpenFailed => Opening
    case WriteCloseFailed => Closing
    case _ => Writing
  }

  ghost function OutputError(path: Path, result: IOResult<WriteReceipt>, phase: Phase): Bytes
  {
    if FailedIn(result, phase) then OutputErrorText(path, ErrorReason(result.e)) else []
  }

  // The diagnostics for the outputs that failed in `phase`, in command-line order.
  ghost function OutputErrors(outputs: seq<Path>, results: seq<IOResult<WriteReceipt>>, phase: Phase): Bytes
    requires |results| == |outputs|
  {
    var lines: seq<Bytes> := seq(|outputs|, i requires 0 <= i < |outputs| => OutputError(outputs[i], results[i], phase));
    Concat(lines)
  }

  // What a copying run writes: `openErrors`, then `data` to standard output, then `laterErrors`. `exit` is the
  // status if both streams can be written.
  datatype Copy = Copy(openErrors: Bytes, data: Bytes, laterErrors: Bytes, exit: int)

  ghost function StandardOutputFailure(err: int): Bytes
  {
    if err == 0 then [] else StandardOutputText(C.CLocaleErrnoTextResult(err))
  }

  // GNU reports a failed write of standard output at once: after the open errors and before all other diagnostics.
  ghost predicate Copied(
    beforeStdout: Bytes, beforeStderr: Bytes, streams: TrustedStreamRequest -> TrustedStreamResult,
    afterStdout: Bytes, afterStderr: Bytes, copy: Copy, exit: int
  )
  {
    exists committed: nat, outErr: int ::
      StdoutWritten(beforeStdout, streams, afterStdout, copy.data, committed, outErr) &&
      exists errCommitted: nat, errErr: int ::
        StderrWritten(beforeStderr, streams, afterStderr,
                      copy.openErrors + StandardOutputFailure(outErr) + copy.laterErrors, errCommitted, errErr) &&
        exit == (if outErr != 0 || errErr != 0 then 1 else copy.exit)
  }

  // Standard input is copied to every operand in order, also if reading it failed after some data.
  twostate predicate PreparedSpec(raw: TeeCmdRaw, io: BenchIO.IO, copy: Copy)
    reads io.fsRegion, io.stdinRegion
  {
    var stdinFile := C.ObservedStandardFileResultFields(
                       old(io.stdin()), old(io.stdout()), old(io.stderr()), old(io.trustedStreams()), StandardInput);
    var read := C.ObservedReadStdinResultFields(old(io.stdin()), old(io.trustedStreams()));
    var data := C.ReadResultData(read);
    var closed := stdinFile.Err? && C.IOErrorErrno(stdinFile.e) == Errnos.EBADF;
    io.stdin().bytes == C.ObservedReadStdinRemainingFields(old(io.stdin()), old(io.trustedStreams())).bytes &&
    exists states: seq<FileSystem>, results: seq<IOResult<WriteReceipt>> ::
      |results| == |raw.operands| && |states| == |results| + 1 &&
      states[0] == old(io.fs()) && states[|results|] == io.fs() &&
      (forall i: nat | i < |results| ::
         FileWritten(raw.append, raw.operands[i], data, states[i], states[i + 1], results[i],
                     old(io.umask()), old(io.now()), old(io.credentials()), old(io.trustedFilesystem()))) &&
      copy == Copy(
        OutputErrors(raw.operands, results, Opening),
        data,
        OutputErrors(raw.operands, results, Writing) +
        (if read.Err? then ReadErrorText(ErrorReason(read.e)) else []) +
        OutputErrors(raw.operands, results, Closing) +
        (if closed then CloseInputText(C.CLocaleErrnoTextResult(Errnos.EBADF)) else []),
        if read.Err? || closed || exists i: nat | i < |results| :: results[i].Err? then 1 else 0)
  }

  twostate predicate Spec(raw: TeeCmdRaw, io: BenchIO.IO, exit: int)
    reads io.fsRegion, io.stdinRegion, io.stdoutRegion, io.stderrRegion
  {
    if raw.mode.ModeRun? then
      exists copy: Copy ::
        PreparedSpec(raw, io, copy) &&
        Copied(old(io.stdout()), old(io.stderr()), old(io.trustedStreams()), io.stdout(), io.stderr(), copy, exit)
    else
      io.fs() == old(io.fs()) && io.stdin().bytes == old(io.stdin()).bytes &&
      Emitted(io, Printed(if raw.mode.ModeHelp? then HelpText() else VersionText(), 0), OnWriteError, exit)
  }
}
