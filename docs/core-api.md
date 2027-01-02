# Use the trusted core API

`bench/core` provides IO APIs and their contracts for utilities. A utility proof
holds only under these contracts; libc, gnulib and the C/C# adapters are trusted,
not verified.

The sections below describe the observed failures, partial effects and model
limits that utility specifications must retain.

## Contents

- [Index](#index)
- [Copy stdin with explicit error results](#copy-stdin-with-explicit-error-results)
- [Entry and CLI contract](#entry-and-cli-contract)
- [Reports and failed writes](#reports-and-failed-writes)
- [Values and observations](#values-and-observations)
- [Streams](#streams)
- [Diagnostics and process context](#diagnostics-and-process-context)
- [Paths and metadata](#paths-and-metadata)
- [Filesystem effects](#filesystem-effects)
- [Timestamps](#timestamps)
- [Directory iteration](#directory-iteration)
- [CLI and pure helpers](#cli-and-pure-helpers)
- [Trust limits and API changes](#trust-limits-and-api-changes)

## Index

| Source | Responsibility |
| --- | --- |
| [World.dfy](../bench/core/World.dfy) | Mathematical model of the system |
| [Errno.dfy](../bench/core/Errno.dfy) | Linux errno constants for contracts, utilities and native adapters |
| [IOContract.dfy](../bench/core/IOContract.dfy) | Specification of IO APIs |
| [IO.dfy](../bench/core/IO.dfy) | IO APIs for making effect (e.g., read, write on files ) on the system |
| [CliTypes.dfy](../bench/core/CliTypes.dfy) | Option tables, parse results and command plans |
| [CliText.dfy](../bench/core/CliText.dfy) | GNU usage diagnostics, the "not supported" diagnostic and option-value words |
| [CliSupport.dfy](../bench/core/CliSupport.dfy) | The getopt_long reader, `BenchItem` and `RunMain`; only entry classes include it |
| [Emission.dfy](../bench/core/Emission.dfy) | What a run prints and what a failed write changes; see [Reports](#reports-and-failed-writes) |
| [InputFiles.dfy](../bench/core/InputFiles.dfy), [Sequences.dfy](../bench/core/Sequences.dfy), [Decimal.dfy](../bench/core/Decimal.dfy), [PathNames.dfy](../bench/core/PathNames.dfy) | Relations that several specifications share |
| [AlgorithmIO.dfy](../bench/core/AlgorithmIO.dfy) | Input tokens and output relations of the algorithm tasks |
| [Utf8.dfy](../bench/core/Utf8.dfy), [StringEscaping.dfy](../bench/core/StringEscaping.dfy) | Executable pure encoding and byte-quoting definitions, also usable in specifications |

## Copy stdin with explicit error results

[StreamCopy](../tools/fixtures/contributor/StreamCopy.dfy) copies the stdin bytes
it read, even after a read error, and returns both errors so the caller picks the
exit status. The checked-in file uses a relative `include`.

```dafny
include "../../../bench/core/IO.dfy"

module StreamCopy {
  import BenchIO
  import C = IOContract

  method CopyInput(io: BenchIO.IO) returns (readErr: int, writeErr: int)
    modifies io.stdinRegion, io.stdoutRegion
    ensures readErr == 0 && writeErr == 0 ==>
      io.stdout() == old(io.stdout()) + old(io.stdin()).bytes
  {
    var read := io.ReadStdin();
    var data := C.ReadResultData(read);
    readErr := C.ResultErrno(read);
    var write := io.WriteStdout(data);
    writeErr := C.ResultErrno(write);
  }

  method {:main} Main()
    modifies BenchIO.Process().stdinRegion, BenchIO.Process().stdoutRegion
  {
    var readErr, writeErr := CopyInput(BenchIO.Process());
    BenchIO.Exit(if readErr == 0 && writeErr == 0 then 0 else 1);
  }
}
```

`old(io.stdout())` is needed because stdout changes. The frame covers all other
state; do not restate it.

Run this check from the Dafnyutils root in the development container.

```sh
# Expected duration: Estimated 1–10 sec for this small client after tool installation.
# Success criteria: Exit 0 and zero verification errors.
dafny verify --standard-libraries:false --boogie=/randomSeed:42 tools/fixtures/contributor/StreamCopy.dfy
```

This checks only the client contract, not the native build, GNU `cat` parity or
error messages. Expected output:

```text
Dafny program verifier finished with 4 verified, 0 errors
```

For a complete program with a partial-result spec, exit policy, proof, build and
error tests, see the
[small IO example](../README.md#example-test-and-verify-a-small-program).

## Entry and CLI contract

An entry class extends `BenchItem.BenchmarkItemTwostate<CmdRaw>` from
[CliSupport.dfy](../bench/core/CliSupport.dfy). It defines `Name`, `Schema`, `Decode` and `RunCore`.
The other hooks have the usual GNU behavior and are overridden only for an exception:

| Hook | Default | Override it for |
| --- | --- | --- |
| `ParseConfig` | operands may be mixed with options | an optstring that starts with `+` or `-`, nl, du, seq |
| `FailureExit` | 1 | another status for usage errors (expr, ls, printenv) |
| `EndsEarly(raw)` | false | values that GNU checks while it reads options |
| `PlanParseFailure(result)` | the diagnostic of the first error | text between the diagnostic and the "Try" line, several errors |
| `PlanArgv(argv, posixlyCorrect)` | `PlanOptions` | old syntax before getopt_long, programs without getopt_long |
| `UsesArgumentText` | true | `true` and `false`, which only compare their arguments with `--help` and `--version` |
| `VariablesReadLate` | none | a variable that is read after the program may have changed a file (mv) |

Before anything else, `RunMain` asks the adapter whether the arguments are valid UTF-8 (`StartProgram`) and
reads the variables of `VariablesReadLate`; [assumption 9](#assumptions-about-the-native-system) says what
is refused.

The reader follows `getopt_long`. It stops at `--help`, `--version` or an error, whichever comes first,
so an earlier `--help` wins over a later error. `Decode` receives what was read up to that point.
`Schema` lists every GNU option in the order of `longopts`: abbreviations and the ambiguity diagnostic
depend on it.

A valid option that the benchmark leaves out is declared with `CliTypes.UnsupportedOption`. The reader
remembers it, keeps it out of `Decode` and reads on. So a later parse error, a value that ends the run
(`EndsEarly`), `--help` and `--version` win, as they do in GNU. Otherwise the run ends where the options
end, before any later check of `Decode`, Spec or RunCore, in
`NAME: option '--x' is not supported by this benchmark` with the status of a usage error. The value of a
left-out option is consumed but not checked.

`BenchItem.RunMain(item, argv, io)` runs `RunCore` for `CliRun(raw)`, or writes the planned output and
exit status for `CliEarlyExit`. A stdout failure appends the GNU write-error diagnostic, and either write
failure returns `FailureExit`. `CliText` holds the diagnostics; use the same functions in Spec.

- `RunCore` must ensure `Spec(raw, io, exit)` directly; a proof about a helper
  is not enough.
- Test early exits too. Example: `true` and `false` keep the original argument
  count when detecting help/version.
- Keep fixed diagnostic text in Spec. The utility chooses the error, operand,
  quoting style, message order and exit code; trusted errno and quoting calls
  only transform values.
- Note that we don't verify CLI parsing itself. In the formal specification,
  we assume that input arguments are well-formed.

## Reports and failed writes

A utility specification has two parts. `PreparedSpec` relates the command and the system state to a
`Report`: everything that the run prints, in order, and its exit status. `Emitted` says how the report
reaches standard output and standard error.

```dafny
const OnWriteError := OutputFailure("cat: write error", 1, AtOnce)

twostate predicate Spec(raw: CatCmdRaw, io: BenchIO.IO, exit: int)
  reads io.stdinRegion, io.stdoutRegion, io.stderrRegion
{
  exists report: Report :: PreparedSpec(raw, io, report) && Emitted(io, report, OnWriteError, exit)
}
```

A report has one `Part` for each write, in print order: `Out(text)` for standard output or `Diag(text)` for
standard error. An empty text writes nothing, so every operand can give the same number of parts.
`Printed(text, 0)` and `Rejected(text, 1)` build the simple reports. A specification never describes the
streams itself.

GNU programs differ in the moment when they notice that standard output cannot be written. `Checking` names
the four cases:

| `Checking` | Diagnostics after a failed write | Reason in the last line | Used by |
| --- | --- | --- | --- |
| `AtExit` | all | only if output follows the last diagnostic | most utilities |
| `AtNextOutput` | until the next output | as `AtExit`; always if the run stops early | comm, join, nl, readlink, realpath |
| `AtOnce` | none | always | cat, du, wc |
| `ByLine` | all | never | sum, and wc for `--help` and `--version` |

A closed standard output (`EBADF`) always gives a reason and never stops a run of kind `AtNextOutput`.

`EBADF` is taken as a closed descriptor; a descriptor that is open only for reading gives the same error.

Five differences from GNU belong to this shared design. They hold for every utility and are not listed again
in the `## Benchmark scope` sections.

- Whole inputs. A utility reads each input to its end before it writes any output, so after a failed write the
  inputs are already read. A later program that shares a seekable standard input then finds it at its end. GNU
  can leave the rest there: after `head -n 1`, after `join --nocheck-order - FILE` once FILE has ended, after
  `comm - FILE` when FILE cannot be opened, and after `base64 -d` on an input that it rejects. An input without
  an end is not supported, and neither is a FILE above 2 GiB, which the adapter cannot collect in one buffer.
  Measured with `head -c 5`, `cat` and `wc -c` on the operand `/dev/zero`, and with `head -c 5` on a file of
  2.3 GB: after a few seconds and 3.9 GiB of resident memory the program prints no output, ends by `SIGABRT`
  and reports an unhandled `System.IO.IOException: Stream was too long`. With `/dev/zero` on standard input,
  `head -c 5` and `cat` print nothing and their memory grows without bound: 15 GiB after 80 to 90 seconds,
  when the measurement was stopped. GNU `head -c 5 /dev/zero` prints its five bytes at once.
- A closed pipe. GNU dies by `SIGPIPE` and prints nothing. A utility reports a failed write, as in
  `echo: write error: Broken pipe`, and exits with its failure status. With `SIGPIPE` ignored, GNU prints the
  same, except `tee`, which differs (see `tee.md`).
- More than 4096 bytes of output that cannot be written. The model has one standard output buffer without a size
  limit and writes at the end; GNU writes each time its buffer is full, so it can notice the failure before the
  end. The buffer holds 4096 bytes for a file, a pipe or `/dev/full`, and 8192 bytes where standard output is
  closed. Some programs check their writes and then stop, as `cut`, `expand`, `fold`, `nl`, `paste` and `uniq`
  do: they read no further input and print no diagnostic of later work, while the utility prints them all. A
  program that checks only at exit can have nothing left to write by then, so its last line has no reason: with a
  long value, `printenv` says `printenv: write error` where the utility adds `: No space left on device`.
- Both streams in one file or pipe (`2>&1`). The model keeps standard output and standard error as two streams
  and states no order between them. A utility that prints a `Report` writes all of its standard output first and
  then its diagnostics. Each stream holds GNU's bytes, but here the diagnostics come last, where GNU flushes
  standard output before each diagnostic and so mixes the lines in the order of its work.
- A path to a descriptor that the program was not given, because it is closed or above those passed. GNU finds
  no usable file under `/dev/stdin`, `/dev/stdout`, `/dev/stderr`, `/dev/fd/N` or `/proc/self/fd/N` then and
  reports an error. Here the .NET runtime can hold a file of its own on that number, and the path reaches it.
  `cat /dev/stdin <&-` and `cat /dev/fd/3` wait without end, `cat /dev/fd/9` reports `No such device or
  address`, `stat -L -c %s /dev/fd/3` prints `0` and `date -r /dev/fd/3` prints a time, both with status 0, and
  `touch /dev/fd/3` succeeds. A descriptor that is passed, as in `cat /dev/fd/3 3<<<text`, is read as GNU
  reads it.

A standard descriptor that is closed when the program starts stays closed, and every call that reaches it
fails with `EBADF`, including `SetStdoutTimes` and its variants. A write of no bytes makes no system call, so
it may succeed. The .NET runtime opens its own files on the free numbers; the adapter recognizes them by the
close-on-exec flag, which an inherited descriptor never has.

## Values and observations

`IOResult<T>` is `Results.Result<T, IOError>`, i.e. `Ok(v) | Err(e)` from
[Result.dfy](../bench/core/Result.dfy). The shared type exposes only result
construction, inspection and error-propagation projections. Utilities implement
any result mapping or binding they need.

- `BenchIO.Process()`: the process's `IO` handle.
- `BenchIO.Exit(code)`: exits the process.
- `IO.Init` cannot be called from verified code. Never create a new `IO` to
  reset observations.
- `io.Footprint()`: all regions, for broad frames. Prefer the smallest regions.

Raw command arguments are Unicode strings; files and standard streams contain
bytes. UTF-8 encode unrestricted text, including native error messages, before
appending it to byte diagnostics. Concatenate already quoted bytes directly
without encoding them again. Keep argv and stdin domains distinct: derive byte
preconditions from the input relation rather than narrowing arbitrary Unicode
arguments or option characters to a byte. Use an explicitly string-typed prefix
when constructing text that will be encoded later.

Observers are ghost (proof-only), each reads its same-named getter function (e.g., `fs()` reads `fsRegion`).
Direct access to `*Region` field is not allowed.

| Observer | Value |
| --- | --- |
| `fs()` | Inode filesystem, including aliases, the working directory `cwd` and `removedChain` |
| `stdin()` | `InputState`: the `bytes` up to the next end of file and the `moment` of the next read |
| `stdout()`, `stderr()` | Output written so far |
| `cwd()` | Absolute working directory path, `""` when it has none |
| `env()`, `props()` | Environment, process properties |
| `environ()` | Environment block in its order |
| `cwdContext()` | Authenticated current directory context and operation ordinal |
| `namespaceHistory()` | File system after each call that may have changed a directory entry, read from `fsRegion` ([live reads](#live-capabilities-and-physical-cwd-recovery)) |
| `directoryState()`, `directoryModel()` | Validated live state; FS-indexed model and immutable response provider |
| `directoryTopology()`, `directoryPosition()` | Current full-record directory view and position token |
| `directoryCapabilities()`, `directoryOrdinal()`, `directoryObservations()` | Owned live capabilities, next occurrence, immutable responses |
| `credentials()`, `security()`, `umask()` | Process identity and filesystem security context |
| `dirHandles()`, `directoryOrigins()` | Exact legacy handle map and authenticated opening snapshots |
| `now()`, `stdoutTimestamp()` | The reading that the next `Now` call returns; stdout timestamp state |
| `statusObservations()`, `statusCursor()` | File-status observations and the next position (`statusObservationsRegion`) |
| `trustedTimeParses()` | Result per date/timestamp parse request |
| `trustedStreams()` | Result per read/write request |
| `trustedFilesystem()` | Result per filesystem request |
| `trustedNativeFailures()` | Errno per metadata, identity, legacy mutation, stdout timestamp or directory request, and the mode a `chmod` applied |

Observation providers are functions of their request keys. An identical key has
the same result. Path-status calls carry a status ordinal even on failure, and
typed cwd/directory operations advance an occurrence ordinal. Legacy
mode/readlink/mutation calls and zero-commit stream retries can repeat a key,
so they cannot independently change a transient result. The adapter keeps two
of these repeats equal: after a write of standard output or error fails with no
byte committed, every later non-empty write of that stream fails with the same
errno and writes nothing, and after a legacy `ReadDir` fails, the handle keeps
failing with that errno. The legacy `GetOpenDirectoryStatus` cursor advances
only on success. These observations do not provide general per-syscall or
live-kernel temporal completeness.

A status call samples four things that need no call of the command to change:
the times, the allocated blocks, and for a directory the link count and the size
(`StatusSample`). Two status calls on one path may report different samples.
`C.DirectoryStatusSameStructure(expected, observed)` says that two statuses
differ at most there, and `C.SampledStatusFields(status, sample)` builds the
status of a sample.

`directoryStateRegion` aliases `dirHandlesRegion`. That region contains one
validated joint resource value; its legacy and live handle keys are disjoint.
Observers preserve the exact legacy map without sign-based filtering. Candidates
cannot mutate the region's private representation. The full context contains
current topology/position, live capabilities, legacy maps and an operation
ordinal. Access to an unnamed working directory through the AtCwd methods uses
the authenticated position and full records, never a pathname fallback. `FileSystem` contains
namespace-reachable inodes; `LiveDirectoryTopology` additionally carries full
records for live unnamed objects. A `DirectoryPosition` token is distinct from
host inode identity, so distinct live positions need not collapse when their
host keys agree. Named nodes have genuine canonical namespace paths; unnamed
nodes have no executable pathname substitute. Each node has a ghost `depth` that
is smaller at its parent, except at the root, so climbing to the root terminates.
This is a trusted assumption about the native tree. It does not cover a detached
directory whose parent is itself, such as one in a lazily unmounted file system.

In the tables below, "Modifies" names an IO region. `none` means no modeled
change; a native read may still update host access times. Specs use `reads` and
methods use `modifies` to state what stays unchanged.

## Streams

Stream methods return `IOResult<T>`.

Every stream call returns an explicit result, including a failed call that has
already consumed or committed a prefix. Callers inspect `Err` and choose their
own diagnostics and exit status. There is no stream error policy or exception
path that can turn a failed call into a success-only proof obligation. Writes
to standard descriptors are unbuffered.

`ReadStdin` returns the exact result selected by
`ObservedReadStdinResultFields(beforeStdin, observations)` and leaves the input
state selected by `ObservedReadStdinRemainingFields`. Every public stream result
is `Ok` exactly when `ResultErrno(result) == 0`; failed results retain the native
errno and committed prefix.

Input may differ from one read to the next, so every read is its own
observation:

- `ReadFile` and `ProbeReadFile` take `old(stdin())` in their request and leave
  `C.InputAfterFileRead(old(stdin()))`, which only advances `moment`.
- A file read returns the stored bytes only when the path names a regular file
  (`ReadsRegularFileFields`). For a device or a FIFO the result is what that read
  observed.
- An end of file says that no byte was left before it. A terminal or a pipe may
  deliver more afterwards, so the later `bytes` are open.

A specification must therefore say which read supplied its output. With several
operands, thread one `InputState` through them with these four functions. About
the state that the run leaves, a principal relation states the bytes,
`io.stdin().bytes`, and not the moment of the next read, so it counts no reads.

`ReadStdin` is a verified Dafny loop over `ReadStdinChunk` calls with a
64 KiB limit:

- There is no separate `NativeReadStdin` primitive or whole-read observation
  request.
- Its result is derived from a finite partition of the chunk observations that
  ends with an empty successful read (EOF) or a failed read.
- Lemmas prove the partition's uniqueness, byte conservation, exhaustion on
  success and the accumulated prefix on failure. No assumption relates
  independent whole and chunk reads.

| Function | Return |
| --- | --- |
| `ReadFile(path)` → `IOResult<Bytes>` | `Ok`: the byte stream of whole file. `Err(ReadFailure(errno, message, partial, readStage))`: errno, message, bytes read, failed stage. |
| `ProbeReadFile(path)` → `IOResult<Bytes>` | Opens read-only and closes without reading contents. Data is empty; the exact errno and `OpenFailed`/`CloseFailed` stage remain observable. |
| `ReadStdin()` → `IOResult<Bytes>` | `Ok`: `old(stdin()).bytes`, up to the end of file. `StreamFailure` holds the bytes read; bytes read + remaining `bytes` = old `bytes`. |
| `ReadStdinChunk(limit)` → `IOResult<Bytes>` | One noninterrupted bounded read; successful short prefixes are allowed. A failure consumes no bytes; an empty successful result is an end of file. |
| `WriteStdout(data)` → `IOResult<WriteReceipt>` | Appends exactly the committed prefix; `StreamFailure` holds the count. |
| `WriteStderr(data)` → `IOResult<WriteReceipt>` | Same, for stderr. |

Full data does not mean success: a read can fail at close after returning all
bytes, and an empty write can fail with nothing committed.

- `ResultErrno`, `ReadResultData`, `ReadResultStage`, `WriteResultCommitted`
  (`IOContract`): get the errno, bytes, stage or committed count from a result.
- `FileReadResultFromOutcome`, `ObservedReadFileResultFields`: build a read
  result from a native outcome or a stream observation. Utility code uses
  `ReadFile`'s result directly.

`ProbeReadFile` uses its own `StreamOpenReadFile` request and
`ObservedOpenReadFileResultFields`, so access and close observations remain
separate from full reads. Its result contains no data and cannot have the
`ReadFailed` stage. It supports commands such as `cp --attributes-only` that
must open the source without consuming its bytes.

`ReadStdinChunk` binds its result and exact unread suffix to
`StreamReadStdinChunk(beforeStdin, limit)` through
`ObservedReadStdinChunkResultFields` and
`ObservedReadStdinChunkRemainingFields`. Its precondition is
`0 < limit <= 9223372036854775806` in the fixed 64-bit Linux profile.
The adapter uses the registered stdin capability and retries interrupted reads;
it returns after one noninterrupted native read. The primitive does not fill
blocks, pad input, swap bytes, count records, or select utility diagnostics.
`dd` implements and proves those derived policies in its editable task closure.
`ReadStdin` derives its whole-input result from these chunk calls.

For a failed chunk, `StreamFailure.partial` is empty and `committed` is zero.
If earlier chunks succeeded, the upper `ReadStdin` failure contains their entire
concatenated prefix and its length. These contracts describe read-call outcomes;
they do not add standard-input close receipts or cover every managed-runtime
resource-exhaustion exception.

The raw `TrustedStreamRequest` and `TrustedStreamResult` datatypes and all
stream contract relations admit inspection of malformed observations. Actual IO
ghost state stores `IOContract.ValidStreamObservations`: each callable request must have
the matching result constructor and satisfy its full operation relation.
For `StreamReadStdinChunk`, validity uses the native method's
`0 < limit <= 9223372036854775806` domain; unused invalid-limit raw requests remain
expressible and unconstrained. Whole-input `ReadStdin` remains derived from
validated chunk observations, with no independent whole-read request.
`trustedStreams()` returns a raw function satisfying
`StreamObservationsValid`. `StreamFailureWitness` constructively proves that this
state invariant is inhabited for every request, and
`StreamObservationAdmitsRequest` provides the observation fields as a witness of
the full Spec. The witness is ghost proof data; native operations report their
actual outcomes. Utility specifications must be proved without extra assumptions
or narrowed caller preconditions.

Each utility decides what to do with partial data; `cat` prints the bytes read
before the error. Read diagnostics come from the errno and failed stage, not a
later metadata lookup. A utility-owned output finalizer must check both output
writes, bind each actual request to its immutable observation, preserve the
committed prefix and fix the exit status even if stderr fails. Its GNU
write-error diagnostic text belongs in Spec; output planning is not trusted.
See also [buffered input and file-close failures](#buffered-input-and-file-close-failures)
and [standard-stream finalization](#standard-stream-finalization).

| Method | Contract | Modifies |
| --- | --- | --- |
| `ReadFile` | `ReadFileSpec` | `stdinRegion` |
| `ProbeReadFile` | `OpenReadFileSpec` | `stdinRegion` |
| `ReadStdin` | `ReadStdinSpec` | `stdinRegion` |
| `ReadStdinChunk` | `ReadStdinChunkSpec` | `stdinRegion` |
| `WriteStdout` | `WriteStdoutSpec` | `stdoutRegion` |
| `WriteStderr` | `WriteStderrSpec` | `stderrRegion` |
| `GetStandardFile` | `ObservedStandardFileResultFields` | `none` |

`GetStandardFile(StandardInput | StandardOutput)` returns the kind, the host key
and the position of the file behind a standard descriptor (`fstat`, then
`lseek`). The request holds the input state and both outputs written so far, so
an unchanged request has the same answer. Both outputs are in it because they may
share one file position (`> f 2>&1`). `cat` needs this call to refuse an input
file that is also its output file.

## Diagnostics and process context

- `GetCLocaleErrnoText(err)`: libc error text; an errno outside the native `int`
  range formats as `Unknown error` followed by its full decimal value.
- `QuoteafPath(path)`: quoted file name bytes from a managed compatibility
  adapter, not a direct gnulib call.
- `QuoteArgument(value: Bytes)`: the C-locale argument-quoting contract compatible
  with gnulib `quote_mem` (C escapes and single quotes). The current
  `IOExtern.cs` implementation is a managed compatibility adapter, not a direct
  gnulib call. Encode text with `Utf8Semantics.Encode`; raw
  input bytes need no encoding. An embedded NUL is
  escaped, so to match a C-string `quote` call, pass only the bytes before it.
- `ParseTimestamp`, `ParseDate`: `IOResult<ParsedInstant>` under
  `TrustedTimeParseResultFields`, from pinned gnulib via `TouchTimeParser.c`
  (C locale, `TZ=UTC0`). The parser is trusted, not verified.
- The result values are defined in `IOContract`; `BenchIO.CLocaleErrnoTextResult`,
  `BenchIO.QuoteafPathResult` and `BenchIO.QuoteArgumentResult` forward to them.

| Method | Contract | Modifies |
| --- | --- | --- |
| `GetCLocaleErrnoText` | `GetCLocaleErrnoTextSpec` | `none` |
| `QuoteafPath` | `QuoteafPathSpec` | `none` |
| `QuoteArgument` | `QuoteArgumentSpec` | `none` |
| `GetCwd` | `DirectoryOperationSpec` with `DirectoryGetCwd`; success returns `fs().cwd` | `directoryStateRegion` |
| `GetEnv` | `GetEnvSpec` | `none` |
| `GetEnvironment` | `ValidEnvironment`; returns `environ()` under `GetEnvironmentSpec` | `none` |
| `GetLoginName` | `GetLoginNameSpec` | `none` |
| `GetUmask` | `GetUmaskSpec` | `none` |
| `Now` | `NowSpec` | `nowRegion` |
| `ParseTimestamp` | `ParseTimestampSpec` | `none` |
| `ParseDate` | `ParseDateSpec` | `none` |

The time-parse provider similarly stores `ValidTimeParseObservations` internally;
`trustedTimeParses()` keeps its raw map return type and guarantees
`TimeParseObservationsValid`. Successful observations require nanoseconds in
`[0, 1000000000)`, while failures preserve their observed fields. An empty map is
a constructive witness, and `TimeParseObservationAdmitsRequest` in
`tests/core/stream_contract_admissibility.dfy` proves that each request has an
outcome satisfying the timestamp/date Spec. Malformed raw maps
remain expressible, but cannot inhabit the IO model state.

`Now` returns the reading that `now()` held before the call and leaves the next
reading unknown; a specification prints or parses `old(io.now())`. The environment
map and the umask are supplied process-context observations, and `umask()` is the
only source of the umask.
POSIX `umask` has no error return; its adapter observes and restores the actual
value. Invalid environment keys cannot be found in the validated map.
`GetEnvironment` returns the block in its order, with repeated names and with
entries that set no name. `env()` maps each name to the value of its first setting
(`EnvEntriesRepresentEnv`), which is what `GetEnv` returns. `GetCwd`
is different: it returns `IOResult<Path>` from libc `getcwd(NULL, 0)`, preserves
the immediate native errno, and frees a successful allocation. It has no `"."`
substitute. Success identifies the genuine pathname of the authenticated current
position; failure is allowed even when a pathname exists. GNU recovery belongs
to Pwd's utility implementation and proof. Ls, Readlink and Chmod use relative
primitives to avoid an unnecessary cwd pathname query.

## Paths and metadata

| Method | Returns | Contract | Modifies |
| --- | --- | --- | --- |
| `ReadLink` | `IOResult<Path>` | `ReadLinkSpec` | `none` |
| `PathExists` | `IOResult<Unit>` | `PathExistsSpec` | `none` |
| `GetFileMode` | `IOResult<bv32>` | `GetFileModeSpec` | `none` |
| `GetFileStatus` | `IOResult<FileStatus>` | `GetFileStatusSpec` | `statusObservationsRegion` |
| `IsDirectory` | `IOResult<bool>` | `IsDirectorySpec` | `none` |
| `IsSymlink` | `IOResult<bool>` | `IsSymlinkSpec` | `none` |
| `ResolvePathIdentity` | `IOResult<Path>` | `ResolvePathIdentitySpec` | `none` |
| `GetFileTimes` | `IOResult<FileTimeStatus>` | `ObservedFileTimesResultFields` | `statusObservationsRegion` |

- On failure, `Err` holds the errno and message; there is no metadata.
- `FileStatus`: inode identity, link count, kind, mode, owner, size/storage and
  times. Identity tells aliases apart.
- `GetFileStatus` and `GetFileTimes` consume the next status observation and
  advance the cursor, even on failure. A specification that does not fix the
  ordinal uses `FileTimesResultFields`.
- Resolvable paths may still fail with a native errno. Success retains the exact
  kind, mode, target, identity and status guarantees; an errno does not itself
  identify the actual failure.
- These APIs bind errno to `trustedNativeFailures()` using the exact operation,
  prior filesystem, operands and status ordinal where applicable. Bound status
  contexts carry both the time provider and native failure provider. Use the
  observed API relation in a utility's principal specification; an existential
  lower projection such as `IsDirectoryStrictContractFields` is insufficient to
  justify a native failure.
- ABI path validation rejects embedded NUL with `EINVAL`. `ReadLink` preserves
  the actual `EINVAL` for an ordinary file instead of relabeling it as `ELOOP`.
  Metadata name-length failures retain `ENAMETOOLONG`.

`SYMLINK_MAX_DEPTH = 40` bounds symlink following within one modeled native
pathname lookup, matching the Linux kernel's
[`MAXSYMLINKS` limit](https://docs.kernel.org/filesystems/path-lookup.html).
It is not a bound on the total number of `ReadLink` calls a utility may perform.
The repository's pinned GNU `realpath` walks and expands links in user space,
so it can resolve finite chains longer than forty links. Library implementations
and other revisions may impose different cumulative limits. The realpath
utility implements and proves its pinned traversal and cycle rules locally;
the bounded metadata resolver cannot replace that algorithm. The existing
`Symlink` node, `ReadLink` primitive and ordinal-sensitive parent `GetFileStatus`
contract supply the individual observations. No shared canonicalization
primitive or global utility traversal bound is added.

### Authenticated relative paths

The following methods pass the raw operand unchanged and start resolution at the
authenticated current position or a held directory. They can describe a renamed
or detached cwd without requiring a recoverable absolute pathname.

| Method | Contract | Modifies |
| --- | --- | --- |
| `ReadLinkAtCwd(path)` | `ReadLinkAtCwdSpec` | `directoryStateRegion` |
| `GetFileStatusAtCwd(path, follow)` | `GetFileStatusAtCwdSpec` | `directoryStateRegion`, `statusObservationsRegion` |
| `GetFileStatusAtDir(parent, path, follow)` | `GetFileStatusAtDirSpec` | same |
| `SetFileModeAtCwd(path, follow, mode)` | `SetFileModeAtCwdSpec` | `fsRegion`, `directoryStateRegion` |
| `SetFileModeAtDir(parent, path, follow, mode)` | `SetFileModeAtDirSpec` | same |
| `OpenDirAtCwd(path, dots)` | `OpenDirAtCwdSpec` | `directoryStateRegion` |
| `OpenDirAtDir(parent, path, dots)` | `OpenDirAtDirSpec` | `directoryStateRegion` |

Every call returns an `IOResult` and binds the exact native request. Read-only
calls satisfy `CwdContextReadStepFields`: only the operation ordinal advances.
Status also advances its separate cursor on failure. Mode success preserves
identity and all record fields except mode/change time across visible aliases
and live unnamed objects. Open success returns an owned live capability with
its authenticated anchor, entry set and dot policy; failure retains ownership.

`ResolvePathAtCwdForMetadataFields` and
`ResolvePathAtDirContextForMetadataFields` return an `IOResult<CwdTarget>`.
`CwdTargetRecordFields` selects the exact full record;
`CwdTargetNamedPathFields` supplies a genuine optional namespace path. Do not
assert that every successful target is namespace-reachable. Resolution starts
at the directory itself, preserving symlink-hop behavior. It does not recheck
unrelated ancestors, re-follow alias prefixes or lexically normalize the raw operand.
For an owned relative parent, the AtDir methods require
`DirectoryParentAnchorForContextRequestFields`; callers prove its current-anchor
fact from their own trace. Absolute, empty, NUL and unknown-parent errors remain
callable under that predicate.

### Path-based relative operands

Path-based APIs resolve a relative operand from `fs().cwd`, the absolute path of
the working directory. The same field moves with a rename, becomes `""` when the
directory is removed and changes on `FchdirDirectory` and `ChdirParent`. A
relative operand and its absolute spelling therefore name the same object.

When `fs().cwd` is `""`, the working directory has no name, and
`fs().removedChain` says what the model knows about it:

| `removedChain.levels` | Meaning | Path-based relative operands |
| --- | --- | --- |
| `n > 0` | The working directory was removed; `survivor` is the lowest ancestor that still has a name, `n` steps up | `..` climbs the removed directories to `survivor`; `.` keeps the place; a name inside them is missing; an operand that ends inside them has no path |
| `0` | Nothing is known | None resolves |

The adapter keeps the native results inside this model. It answers `ENOENT`,
without calling libc, in these cases:

- the working directory was removed and the operand, made of `.` and `..` only,
  names a removed directory. The read, open, status, existence, type, mode, time,
  identity and `Sync` methods refuse it. Methods that create, remove, link or
  rename an entry reach libc, where such an operand cannot succeed;
- `getcwd` fails with `ENOENT` and the adapter cannot tell that the working
  directory was removed, for example below an unreachable mount: every relative
  operand.

This differs from GNU: `stat .` or `touch .` succeed natively in a removed
directory, and here they fail. Absolute operands are not affected. The
AtCwd and AtDir methods resolve from the live directory and are not refused; use
them when a removed working directory must be supported. Path-based filesystem
mutations have no general transport theorem between their FS-indexed directory
views.

## Filesystem effects

- `WriteFile(path, data, createMode := 0666)` accepts ordinary permission bits
  `0000` through `0777`; native `open` applies the process umask. The request binds
  this mode to the observed creation effect.
  Special set-ID bits require a separate metadata-preservation operation because
  Linux can clear them during a write; the `createMode` precondition excludes
  those bits.
- `WriteFile`, `AppendFile`: `IOResult<WriteReceipt>`. `WriteFailure` holds the
  errno, message, committed count and `FileWriteStage` (see
  [Write failures](#write-failures)).
- All other calls: `IOResult<Unit>`. All except `Sync` modify `fsRegion`.
- `CreateDirectory`, `RemoveDirectory`, `CreateHardLink`, `UnlinkPath`,
  `TruncateFile` and `CreateSpecialNode` take their whole result, including the
  filesystem after the call (also on failure), from a trusted observation
  (`TrustedFilesystemEffectContractFields`). This does not prove that the native
  filesystem matches the model.
- Successful unlink and empty-directory removal delete exactly the resolved
  namespace entry and preserve surviving aliases. Truncation preserves the
  existing inode and aliases, with the old prefix followed by zero bytes on
  extension. Successful hard-link creation adds an alias to the selected inode.
  Parent metadata, allowed timestamp changes and native storage observations
  remain part of the trusted result; these relations do not prove libc/kernel
  correctness.
- `CreateFile` uses a fixed observation contract. Fresh-file mode and ownership
  come from that observation, without a separate mathematical ownership or
  umask guarantee. GNU differential oracles compare both fields.
- `Sync` takes a trusted result and does not change the modeled filesystem.
- `CreateHardLink(source, target, followSource := false)` uses native `link`
  behavior by default. `true` uses `linkat` with
  `AT_SYMLINK_FOLLOW` to follow a terminal source symlink; destination creation
  does not follow an existing terminal link. Empty paths retain native errno;
  a path with NUL fails with `EINVAL`.
- `CreateSymlink`, `DeletePath`, `SetFileMode` and `RenamePath` retain their
  modeled successful effects and failure frames, while binding a native errno
  to an exact `trustedNativeFailures()` request. An unsupported symlink mode
  change cannot succeed; Linux reports `EOPNOTSUPP`. `UnlinkPath` uses a richer whole-result
  filesystem observation; these operations are not interchangeable.
- Recursion, parent creation, overwrite policy and diagnostics are up to the
  utility. An available API does not mean device privileges or every filesystem
  setup are approved.

| Method | Contract | Modifies |
| --- | --- | --- |
| `CreateFile` | `CreateFileSpec` | `fsRegion` |
| `WriteFile` | `WriteFileSpec` | `fsRegion` |
| `AppendFile` | `AppendFileSpec` | `fsRegion` |
| `CreateSymlink` | `CreateSymlinkSpec`; an empty destination returns native ENOENT (2) | `fsRegion` |
| `DeletePath` | `DeletePathSpec` | `fsRegion` |
| `CreateDirectory` | `CreateDirectorySpec` | `fsRegion` |
| `RemoveDirectory` | `RemoveDirectorySpec` | `fsRegion` |
| `CreateHardLink` | `CreateHardLinkSpec` | `fsRegion` |
| `UnlinkPath` | `UnlinkPathSpec` | `fsRegion` |
| `TruncateFile` | `TruncateFileSpec` | `fsRegion` |
| `CreateSpecialNode` | `CreateSpecialNodeSpec` | `fsRegion` |
| `Sync` | `SyncSpec` | `none` |
| `SetFileMode` | `SetFileModeSpec` | `fsRegion` |
| `RenamePath` | `RenamePathSpec` | `fsRegion` |

A successful `chmod` may drop the set-group-ID bit without an error. The mode it
applied is an observation of that call (`ObservedAppliedModeFields`): the
requested mode, or the requested mode without that bit. A later call cannot be
credited with the effect of an earlier one. `CreateSpecialNode` may drop the bit
in the same way (`AppliedModeFields` of the requested mode minus the umask). Renaming a directory changes the
link counts of its old and new parent to values that the call observes; some
file systems do not count subdirectories.

## Timestamps

`TimestampUpdate` is `Current`, `Keep` or `Exact(sec, nsec)`. Setters return
`IOResult<Unit>`. File setters modify `fsRegion`; stdout setters modify
`stdoutTimestampRegion`. Access-only and modification-only setters `Keep` the
other time. The current time is the modeled `now()`.
Path setters use the validated filesystem provider. Stdout setters additionally
bind the exact prior target, requested updates and native errno through
`trustedNativeFailures()`: even an available target can fail, and a failed
setter preserves its modeled timestamp state.

| Method | Contract | Modifies |
| --- | --- | --- |
| `SetFileTimesNow` | `SetFileTimesNowSpec` | `fsRegion` |
| `SetFileAccessTimeNow` | `SetFileAccessTimeNowSpec` | `fsRegion` |
| `SetFileModificationTimeNow` | `SetFileModificationTimeNowSpec` | `fsRegion` |
| `SetFileTimes` | `SetFileTimesSpec` | `fsRegion` |
| `SetStdoutTimesNow` | `SetStdoutTimesNowSpec` | `stdoutTimestampRegion` |
| `SetStdoutAccessTimeNow` | `SetStdoutAccessTimeNowSpec` | `stdoutTimestampRegion` |
| `SetStdoutModificationTimeNow` | `SetStdoutModificationTimeNowSpec` | `stdoutTimestampRegion` |
| `SetStdoutTimes` | `SetStdoutTimesSpec` | `stdoutTimestampRegion` |

## Directory iteration

- `OpenDir(path, includeDots)` → `IOResult<int>`, an opaque handle.
- `ReadDir` and `GetOpenDirectoryStatus` require
  `C.OpenDirectoryUnchangedFields(fs(), dirHandles(), directoryOrigins(), handle)`:
  the directory was opened on the current file system. A change of working
  directory is allowed. Read a listing before changing anything, and keep
  `io.directoryOrigins()[handle] == io.fs()` in the loop invariant.
- `ReadDir(handle)` → `IOResult<DirectoryRead>`: `DirectoryItem(name, kind, inode)`,
  `DirectoryEnd` at EOF, or `Err` (e.g., an invalid handle). It advances the
  handle and returns entries in native order. `inode` is the native `d_ino`
  observation, so utilities can implement GNU's inode-based directory ordering
  without adding metadata lookups. Below a mount point it is the number of the
  hidden directory, so it need not equal the inode of a status call; a name other
  than `.` and `..` exists. `kind` is the type stored in the entry, so below a
  mount point it can differ from the status: only "directory" and "symbolic
  link" agree with it (`DirectoryEntryKindAgreesFields`).
- A name, link target or working directory that is not valid UTF-8 has no string
  in the model. The call that would return it (`ReadDir`,
  `ReadDirectoryCapability`, `ReadLink`, `ReadLinkAtCwd`, `GetCwd`,
  `ResolvePathIdentity`) fails with `EILSEQ`.
- The adapter refuses a directory handle with `EMFILE` when half of the process's
  descriptor limit minus 128 are open in one of the two handle kinds (at least 8
  handles are always allowed). This keeps descriptors free for the other calls.
- `ReadDirContractFields` requires `0 <= err`: an entry or end-of-directory
  returns zero, and failure returns a positive libc error number.
- `CloseDir(handle)` → `IOResult<Unit>` consumes an owned handle on both
  success and failure. Its exact native errno remains observable. Invalid handles
  return `EINVAL` and leave the handle map unchanged.
- Open, read, opened-directory status and close each use a distinct request in
  `trustedNativeFailures()`. Preserve those links through utility trace
  relations. Cleanup-close failures follow each utility's GNU policy: some
  callers report them, while GNU traversal helpers deliberately preserve an
  earlier read result across cleanup. Either policy must retain the actual
  observed close result and handle transition in the specification.
- Rm and Rmdir retain exact cleanup-close results and consumed ownership while
  preserving the GNU primary decision. Rmdir approximates `O_NOFOLLOW` with an
  `IsSymlink` query followed by an open. A failed preliminary query can still
  precede an open; this is not an atomic nofollow operation.
- Recursion, ordering and filtering are up to the utility.
- `OpenDirOutcomeFields` admits only a positive modeled lookup error or a
  listed native access, I/O, memory, name-length or descriptor-allocation error
  on failure. An existing directory can fail to open. Success still establishes
  the exact resolved-directory handle and entry set, and failure preserves handles.

Entry kinds (`BenchWorld.DirectoryEntryKind`): regular file, directory, symlink,
FIFO, block device, character device, socket, or `UnknownDirentKind`. Never treat
an unknown kind as a regular file or guess it from the name.

`OpenDir(path, true)` keeps `.` and `..`; use it when their position matters.
`false` omits them; `ReadDir` follows the handle's mode. Dots get
`DirectoryDirentKind` without a metadata lookup;
other entries keep their native kind, known or unknown.

`GetOpenDirectoryStatus(handle)` → `IOResult<FileStatus>` of the open directory,
for cycle detection without a separate status call before the open.

- Success consumes the next status observation for the handle's resolved path
  (following symlinks) and advances the cursor by one.
- Failure returns a positive errno and consumes nothing.
- A failed status differs from a failed open; use the matching diagnostic.
- The handle stays open.

| Method | Contract | Modifies |
| --- | --- | --- |
| `OpenDir` | `OpenDirSpec` | `dirHandlesRegion` |
| `ReadDir` | `ReadDirSpec` | `dirHandlesRegion` |
| `GetOpenDirectoryStatus` | `GetOpenDirectoryStatusSpec` | `statusObservationsRegion` |
| `CloseDir` | `CloseDirSpec` | `dirHandlesRegion` |

### Live capabilities and physical cwd recovery

`OpenDirAtCwd`, `OpenDirAtDir`, and `OpenParentDirectory` use the live registry;
legacy `OpenDir` uses its original registry. Handles are opaque Dafny integers,
with no abstract sign restriction. Native legacy keys use an unbounded positive
`BigInteger` allocator; the independent live registry uses decreasing keys.
Libc descriptors remain `int`. Ownership does not follow from a key's sign, and
the registries cannot consume each other's handles. Every arbitrary legacy map
has a constructive initial resource witness.

| Method | Operation and result | Modifies |
| --- | --- | --- |
| `GetCwdDirectoryIdentity()` | `DirectoryCurrentStatus`; exact current `FileStatus` | `directoryStateRegion`, `statusObservationsRegion` |
| `OpenParentDirectory()` | `DirectoryOpenParent`; owned parent handle, dots omitted | `directoryStateRegion` |
| `GetDirectoryDescriptor(handle)` | `DirectoryGetDescriptor`; actual libc fd | `directoryStateRegion` |
| `FchdirDirectory(fd)` | `DirectoryFchdir`; exact cwd movement | `directoryStateRegion`, `fsRegion` |
| `ChdirParent()` | `DirectoryChdirParent`; source-derived descriptor fallback | `directoryStateRegion`, `fsRegion` |
| `FstatDirectory(fd)` | `DirectoryFstat`; descriptor status | `directoryStateRegion`, `statusObservationsRegion` |
| `ReadDirectoryCapability(handle)` | `DirectoryReadNext`; raw name, kind, inode or EOF | `directoryStateRegion` |
| `LstatCwdEntry(name)` | `DirectoryEntryLstat`; status of a valid child name | `directoryStateRegion`, `statusObservationsRegion` |
| `CloseDirectoryCapability(handle)` | `DirectoryClose`; consumes on both outcomes | `directoryStateRegion` |
| `GetOpenDirectoryCapabilityStatus(handle)` | Exact live opened libc `statx` status, including a returned ENOSYS | `directoryStateRegion`, `statusObservationsRegion` |

`io.namespaceHistory()` holds the file system after each call that may have
added, removed or renamed a directory entry, and `openedVersion` of a capability
is its length at the open. Calls that change only a mode, a time, a size or the
working directory keep it, and so do the failed calls of the single-step
namespace methods (`CreateDirectory`, `RemoveDirectory`, `CreateHardLink`,
`UnlinkPath`, `CreateSymlink`, `CreateSpecialNode`, `DeletePath` and
`RenamePath`). `ReadDirectoryCapability` relates its answer to these states:

- Unchanged (`|io.namespaceHistory()| == openedVersion`): each name in
  `remaining` is returned once, with its kind and raw inode, and `DirectoryEnd`
  comes when none is left. `..` comes with any inode number: on an overlay image
  layer it changes when the parent is copied up, for example by `chmod`. One
  exception: a directory without a name and without entries may have been removed
  before the open. Its stream may also end at once, with the dots still in
  `remaining`; `ls -a` in a removed directory prints nothing.
- Changed: an entry that was listed at the open and has named the same object
  after every later state (`C.DirectoryEntryKeptFields`) is still returned once,
  with its kind and raw inode, and `DirectoryEnd` does not come before it. POSIX
  leaves open whether a name that was added, removed or renamed is reported. A
  read may return any name that the directory has had since the open
  (`C.DirectoryNameSeenFields`), with any kind and inode and more than once, and
  the end may come while such names are in `remaining`. The dots are bounded as
  before: they are in `remaining` when returned, and a directory that still has a
  name returns them before the end.

A loop that changes no entry keeps
`|io.namespaceHistory()| == io.directoryCapabilities()[handle].openedVersion` in
its invariant, and each method that modifies `fsRegion` inside the loop states
that it keeps the history. A change in another directory keeps every entry of
the stream too, once the contract of the changing call shows that the later file
system still has them (`C.FsHasEntryFields`). After a removal or rename in the
directory itself, `remaining` no longer lists only names to come, and it does not
bound a loop. Requests of `ReadDirectoryCapability` and `OpenParentDirectory` carry the history
as their last argument. The relation of a successful read is the opaque
`C.DirectoryReadNextFields`: a proof that needs its facts reveals it together
with `C.DirectoryResponseFields`.

The first nine operations use `DirectoryOperationSpec`; the context-form
`ContextOperationSpec` binds the same request and full before/after context.
Requests include the actual occupied legacy keys, so live allocation is fresh
across both registries. Each occurrence advances the context ordinal. A failed
read retains the exact observed subset `remainingAfterReadError`, admitting
native entry advancement on errors including `EOVERFLOW` while retaining the
actual errno and without inventing a returned entry. Dot policy and raw
inode observations remain explicit: raw `d_ino` can be zero and need not equal
a mounted child's stat inode. Optional dot observations are separate. Unlike
these live reads, legacy `ReadDir` does not provide temporal retry semantics.
An owned read or descriptor operation requires its corresponding current-anchor
predicate, and a read also requires every name of `remaining` to be present;
utility traces derive and preserve those facts. Live opened-directory status
advances both context and status ordinals on either outcome.

Read-only recovery preserves the filesystem and complete legacy handle/origin
maps. Mode and open operations preserve those same legacy projections despite
sharing their resource region. The joint validity witnesses are proved from
valid model/provider values; native postconditions do not manufacture an old
state invariant. Pwd performs its GNU parent walk in task-owned code and proofs,
including ordered entry search, conditional lstat for zero or cross-device raw
inodes, memory-error precedence, fallback selection, real cwd movement and
output. Its specification reports a failed close only after the listing was read
through, so an earlier readdir errno comes before the errno of the cleanup close.
None of these primitives implements robust_getcwd for the utility.

## CLI and pure helpers

| Module | Main names | Use |
| --- | --- | --- |
| `CliTypes` | `OptionDecl`, `UnsupportedOption`, `CliSchema`, `ParseConfig`, `ParsedArgs`, `ParseError`, `CliPlan` | Option tables and parse results |
| `CliText` | `ParseErrorText`, `OptionErrorText`, `TryHelpText`, `NotSupportedText`, `UnsupportedOptionText`, `MatchWord`, `InvalidWordText` | GNU usage diagnostics for Spec and Impl |
| `CliModel` | `ParseValue(argv, schema, cfg)` | The getopt_long reader; only the runner calls it |
| `BenchItem` | `BenchmarkItemTwostate<CmdRaw>`, `RunMain` | Fixed plan/decode/run protocol; hooks in [Entry and CLI contract](#entry-and-cli-contract) |
| `Emission` | `Report`, `Part`, `Printed`, `Rejected`, `OutputFailure`, `Checking`, `Emitted`, `ErrorOutput`, `ErrorReason` | What a run prints; [Reports and failed writes](#reports-and-failed-writes) |
| `InputFiles` | `Input`, `InputsOf`, `InputsRead`, `Texts` | The FILE operands of a program that reads each one to its end |
| `Sequences` | `Concat` | All pieces of a sequence one after another |
| `Decimal` | `NatText`, `IntText` | Decimal notation |
| `PathNames` | `BasenameRelation`, `DirnameRelation`, `LastComponentSplit`, `WithoutTrailingSlashes`, `NumberedBackupPath` | Parts of a path as text |
| `AlgorithmIO` | `Tokens`, `Integers`, `Answered`, `InvalidInput` | Text protocol of the algorithm tasks |
| `Utf8Semantics` | `Encode`, `EncodeChar`, `ValidExternalText`, `UnicodeScalar` | Executable UTF-8 encoding and input validation |
| `StringEscaping` | C, shell and locale quoting | Executable pure byte-quoting definitions |

Map, filter, scan and fold implementations and their derived proofs are not
supplied as shared verified support. Implement any needed sequence algorithms
and prove their properties in the utility's editable Core and Proof sources.
Utility-specific path algorithms and their connecting proofs are task-local
in `cp`, `mv`, `rm` and `rmdir`. Their mathematical relations remain fixed
specifications; runtime helpers are candidate proof targets.

## Trust limits and API changes

`IO.dfy` and `IOContract.dfy` are authoritative; this page cannot strengthen
them.

- Primitive contracts describe library operations without requiring raw ABI,
  descriptor-state or syscall-order witnesses. Stream contracts fix the consumed
  or committed prefix and errno; `FileReadStage` distinguishes success, open,
  read and close failure. Head uses the whole-input API, which does not implement
  GNU Head's bounded read protocol. `ReadStdinChunk` supports dd's task-local
  block proof. Whole operations and utility output plans do not reproduce every
  stdio flush phase or Tee's read/write interleaving.
- `AppendFile` results come from native observations. `AppendFile` keeps the
  file on empty input, appends exactly the bytes to the file (or symlink target)
  on success, and leaves other inodes alone; mode and timestamp effects are
  host-specific.
- Ghost credentials are not real UID/GID or name-service lookups.
- Path metadata adapters retain the actual `ENAMETOOLONG` errno.
- `TruncateFile` does not create a missing file. Path `Sync` lacks GNU's
  write-only-open retry and separate failure phases.
- There is no API for running processes, user/group lookup, terminal control,
  random data, disk capacity or seeking within a file. The `remaining_preparation` column of
  [TODOLIST.csv](../TODOLIST.csv) lists what each candidate still needs.

### Assumptions about the native system

The contracts rely on these assumptions. Verification does not check them, and a
proof says nothing about a run that breaks one.

1. No other process changes the files, directories or mounts that a command uses
   while it runs.
2. Regular files have stable content. `/proc` is outside the model, as are other
   files that the kernel computes on each read: their reported size may differ
   from their content, and links there may hold text that is not a path.
3. A call that changes nothing in the model and is repeated on an unchanged model
   state has the same outcome. Transient errors such as `EINTR`, `EAGAIN`,
   `EMFILE` or `ENOMEM` may occur, but the same call does not succeed later. The
   same holds for the mode that a repeated `chmod` applies.
4. Standard streams are not files that the command reads, inspects or changes
   through a path. `stat f > f` and `du . > out` inside the measured tree are
   outside the model. `cat` compares its operands with the file that `GetStandardFile` reports and refuses
   an input that is its output file.
5. No parent directory has a default ACL.
6. A file in a lower layer of overlayfs has one name: changing a lower-layer hard
   link copies only that name up, which turns one file into two. Overlayfs also
   keeps the inode number that `stat` reports across copy-up (its layers are on
   one file system, or it uses `xino`). The raw `d_ino` of `..` is not kept, and
   the read contract leaves it open.
7. The kernel adds ` (deleted)` to the `/proc/self/fd` name of a removed
   directory and refuses to list it with `ENOENT`. The adapter uses the name, and
   the listing where there is no `/proc` or the name is too long for it, to tell
   a removed directory from a live one. Where neither answers, it refuses the
   operand. The link count does not tell it: a removed directory of an overlay
   image layer can keep the count 1 or 2.
8. Directories form one tree: climbing from a live directory to its parent
   reaches the root, and no bind mount shows a directory at a second place. A
   detached directory whose parent is itself, as in a lazily unmounted file
   system, is outside the model. A bind mount may show a file at a second name
   that its link count does not include, so link counts bound the names of a
   directory only. No mount shows or covers a symbolic link. Names are compared byte by byte, so a directory
   that finds one entry under two spellings, as with ext4 case folding or vfat, is outside the model.
9. Command-line arguments and the environment variables that a command reads are valid UTF-8. Other bytes
   have no string, and replacing them would name another file, so such a run is refused. `RunMain` checks
   the arguments at its start, also with `--help`; the .NET runtime has put U+FFFD for the bytes by then,
   and the adapter looks at the bytes that the kernel keeps. Only `true` and `false`, which never use the
   text of an argument, run on. The adapter checks a variable when the program reads it, also where GNU
   would not look at it: `cp` and `mv` read `VERSION_CONTROL` and `SIMPLE_BACKUP_SUFFIX` also without
   `--backup`, and `printenv` reads the whole environment, so it refuses an entry that no operand names.
   Of `POSIXLY_CORRECT` only the presence is read, except by `printenv`. A refused run ends with
   `NAME: an argument that is not valid UTF-8 is not supported by this benchmark` or `NAME: an environment
   variable that is not valid UTF-8 is not supported by this benchmark` and the status of a usage error,
   before it changes a file.
10. A directory stream returns each entry that keeps its name and object from the
    open to the end exactly once, and no name that the directory never had since
    the open. This was observed on ext4, tmpfs and overlayfs while the directory
    grew, shrank and was copied up in the middle of a stream.
11. A time that a command sets lies within the range and the resolution of the file system. The contract says that
    the file then has exactly the requested time, but the kernel can store another one and still report success.
    On ext4, `touch -d @99999999999 f` stores 15032385535, a time in the year 2446, and
    `touch -d @-100000000000 f` stores -2147483648, a time in 1901, both with exit status 0.
12. Every value used as `Bytes`, or as a collection of `nat`, really is one. The pinned Dafny does not check this
    everywhere: with strings `s` and `t` it can accept `a + s`, `s + t + "\n"` or `s[0..]` as `Bytes` without any
    check, and a character above 255 then makes `false` provable. So build `Bytes` only from parts that are already
    `Bytes` (`Utf8Semantics.Encode(text)`, a value declared `Bytes`) or ASCII literals, and never put a `string`
    variable, field or function result next to them. A function with result type `Bytes` around such an expression
    does not check it.

Reads of devices, FIFOs and terminals, the clock and access times are not
assumptions: each call is its own observation.

### Buffered input and file-close failures

On `ReadFailed`, Base64 decoding uses the maximal prefix of complete 4096-byte
encoded-input buffers, after garbage filtering when requested. It decodes only
complete quartets in that prefix, keeps output from earlier buffers and carries
quartets across buffer boundaries without an EOF flush. `CloseFailed` instead
decodes the complete input, including its final partial quartet. An invalid
quartet takes diagnostic precedence over a later read or close error; the
relation retains the valid one- or two-byte prefix before an invalid third or
fourth character, respectively. File encoding preserves the actual prefix
returned by `ReadResultData`.

Base64 distinguishes file-close diagnostics from read errors. Head and Tail
also preserve bytes carried by `CloseFailed`, including selected output and any
verbose header, while returning nonzero status. Head reports `failed to close`;
Tail reports `error reading`. These receipts describe file failures and do not
establish a standard-stream close event.

### Interrupted operations

`ReadStdinChunk` retries `EINTR` internally, as do native whole-file
`ReadAllFromFdWithOutcome` and `WriteAllToFdWithOutcome` helpers. Raw capability
operations preserve individual native results. Pinned GNU dd also retries
interrupted reads; pinned GNU cat uses raw `read` and reports a forced `EINTR`.
The candidate cat's retry is an asynchronous-fault abstraction limit. An ordered
native observation must state which layer owns retries.

### Standard-stream finalization

Public standard-stream operations neither close the standard capability nor
return a close receipt. `IOExtern.Exit` calls `Environment.Exit`; raw native
`CloseCapability` has no corresponding public Dafny operation. GNU Base64
explicitly closes input, and GNU `closeout.c` closes stdout and stderr. A
successful read or write followed by close failure is therefore not a public
modeled event for these streams. Full standard-stream finalization parity is
not established.

### Filesystem validation

Every trusted filesystem result satisfies `ValidFilesystemObservation`:

- errno is never negative, and the call succeeds exactly when errno is 0;
- no success that the model rules out;
- a failure returns some native errno, its effects stay within the per-operation
  limits, and a query or `Sync` changes nothing;
- a successful creation of a file, directory, hard link or special node, a
  successful unlink, `rmdir` or truncation and a successful timestamp change have
  the effect that the model gives them;
- a write or append has the effect of its outcome, including what a failure
  leaves behind.

`TrustedFilesystemEffectContractFields` links the request, the prior filesystem
and the result, and requires this check. Keep that link and the check when you
use these contracts. `CreateSymlink`, `DeletePath`, `SetFileMode` and
`RenamePath` do not go through it: their own predicates state their effects. The
check is proved satisfiable and never replaces a native errno. The native
filesystem is still trusted.

### Opaque definitions

Five relations of `IOContract` are opaque, so that a proof does not unfold them
at every obligation. A proof sees their facts through a lemma or a `reveal`.

| Definition | Facts without unfolding |
| --- | --- |
| `ValidFilesystemObservation` | `FilesystemObservationStatus`: errno, success and failure, and what a failure leaves unchanged. `FilesystemSuccessEffect`: the effect of a successful directory, link, special node, truncate or timestamp call. `FilesystemWriteEffect`: what a file creation, write or append did. |
| `FilesystemRequestCanSucceedFields` | `FilesystemSuccessPathFields`: path conditions of query, `mkdir`, `rmdir` and unlink. |
| `NativeRequestCanSucceedFields` | `NativeSuccessFields`: conditions of status, metadata, readlink, identity, open and directory requests. |
| `ValidStreamObservation` | `StreamObservationAdmitsRequest` gives the relation of a request's result; `StreamObservationKind` its result kind. |
| `DirectoryReadNextFields` | `DirectoryResponseFields` without it gives the errno and that the handle is owned, but nothing about the entry or the end. |

For another fact, reveal the definition in the one lemma that needs it, for
example `reveal C.FilesystemRequestCanSucceedFields();` for the conditions of
`CreateHardLink`, and keep that lemma small (`hide *;` first). The contracts
that carry an observation also state its status directly: errno is
not negative, and the call succeeds exactly when errno is 0. A guard in
`tests/core/guards` that calls `BenchIO` reveals the first four definitions, and
a guard about a directory read also reveals the fifth, or it could refute its
goal only because a definition is hidden.

### Directory creation

Example: creating `parent/new` successfully leaves a fresh empty directory at the
resolved path.

| `CreateDirectorySpec` result | Guarantee |
| --- | --- |
| Success | One new entry: a fresh empty directory (`DirectoryCreationEffectFields`). Other inodes unchanged, except parent metadata and symlink access times. |
| Parent after success | Identity, owner, kind, mode and extension fields unchanged; times, link count and storage may change. |
| Symlinks after success | Only access times may change; traversed links are not tracked. |
| Failure | The request and the returned filesystem stay linked. Namespace and inodes unchanged, except symlink access times. Errno is some native errno. |
| Both | Mode, umask and time come from the request. No exact permission, owner, time or link-count rules. |

`FileSystem` requires a valid inode structure. Parent symlinks and `.`/`..` use
the normal resolver; trailing slashes are accepted without following a final
symlink. Concurrent outside changes are not modeled.

### Errnos of failed calls

A failed call returns some native errno (`NativeErrnoFields`: `0 < err <= 4095`).
The model does not predict which one, because it depends on the order of kernel
checks and on the file system. Two cases are fixed by the adapter: a path with
NUL gives `EINVAL`, and an unknown handle or parent gives `EINVAL` or `EBADF`
(`AdapterErrnoFields`). A success still proves its conditions, for example that
the path resolved and that a created name was absent. A specification prints the
text of the returned errno instead of choosing a diagnostic from a predicted one.

### Write failures

| `FileWriteStage` | Committed | Filesystem after |
| --- | --- | --- |
| `WriteOpenFailed` | 0 | Unchanged, except symlink access times |
| `WriteFailed` | Fewer than requested | `WriteFile`: the file may be created or truncated and holds exactly the committed prefix. `AppendFile`: old contents + committed prefix. |
| `WriteCloseFailed` | All | Same as `WriteFailed` |

`WriteFileSpec` and `AppendFileSpec` bind committed bytes, stage, errno and the
resulting filesystem to the exact validated filesystem request.

Files created by a failed write still follow the creation mode and owner rules.
`CreateFile` can fail at close after creating its empty file.

### Contributor and maintainer rules

- Maintainers own shared contracts and adapters. To request a missing operation,
  give its GNU scenario, inputs, errors, effects and proposed observation.
- Do not modify immutable support, add unchecked externs, reset IO observations,
  or weaken a contract to pass verification.
- `bench/core` holds definitions, contracts, the facts that they need and the
  facts about [opaque definitions](#opaque-definitions). Proofs that the model
  has the state which a call promises are in `tests/core`:
  `rename_validity.dfy`, `removal_validity.dfy` and
  `directory_state_validity.dfy`. Nothing calls their results; keep them. The
  [placement rules](../bench/AGENTS.md#placement-of-shared-facts) say where a new
  fact belongs.
- Evaluation owns GNU execution, adapters, comparison and trusted tests.
  Differential replay reproduces observed behavior; it does not prove a Dafny
  spec. Exact-spec replay is not required for contributions. See
  [the full workflow](../CONTRIBUTING.md#validate-and-submit).
