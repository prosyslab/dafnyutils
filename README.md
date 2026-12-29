# Dafnyutils

Dafnyutils is a benchmark repository that tests whether agents can write code and
proofs from formal specifications of GNU coreutils written in Dafny. It includes
a model of system state as well as program logic. This model lets us specify and
verify effects on the system. We check the model through differential testing:
we compare its behavior with the original GNU coreutils binaries.

Read [CONTRIBUTING.md](CONTRIBUTING.md) for the contribution process and required PR evidence. Use these guides for detailed tasks:

| Your task | Guide |
| --- | --- |
| Add a utility from setup through review | [Add a utility](CONTRIBUTING.md#extending-benchmark) |
| Understand shared contracts and what the proof assumes | [Use the core API](docs/core-api.md) |
| Understand each utility's implementation and main proof idea | [Read the utility guide](docs/utility-guide.md) |
| Run generated cases and reproduce mismatches | [Use the fuzzer](docs/fuzzing.md) |
| Port upstream GNU scenarios into utility Python tests | [Add test cases](docs/adding-test-cases.md) |
| Integrate an agent with the public task and result wire | [Use the agent protocol](docs/agent-protocol.md) |

Follow [repository instructions](AGENTS.md), [bench rules](bench/AGENTS.md) and [Dafny style](DAFNYSTYLE.md).

## Setup

Use the [development container](.devcontainer/devcontainer.json) for every command
in this repository. In VS Code, select Dev Containers: Reopen in Container.

## Repository structure

Utility Dafny sources live under `bench/utils/<utility>/Spec/`, `Impl/` and
`Proof/`. The task directory retains its manifest, description, tests, Makefile
and project configuration. Algorithm sources retain their flat layout. See the
[source responsibilities](docs/benchmark-layout.md) for details.

```text
dafnyutils/
├── .devcontainer/         # Development container and setup scripts
├── .githooks/             # Repository Git hooks
├── .github/               # CI workflows and pull request template
├── .vscode/               # VS Code and Dafny extension settings
├── bench/                 # Benchmark definitions and Dafny sources
│   ├── algorithm/         # Algorithm tasks
│   ├── core/              # Shared system models, IO contracts and native adapters
│   └── utils/             # GNU coreutils task specifications, implementations and proofs
├── coreutils/             # Pinned upstream GNU coreutils submodule
├── docs/                  # Contributor guides and API documentation
├── example/               # Worked examples
│   └── copy/              # Stream-copy specification, implementation and proof
├── src/benchmarks/        # Problem definitions, schemas, paths and discovery
├── src/tools/             # Importable `tools` package: contributor commands and test helpers
│   ├── contribution/      # Local validation, task builds, proofs and contributor checks
│   ├── scaffold.py        # Create incomplete benchmark contributions
│   └── test_support.py    # Helpers that benchmark Tests.py files import
├── tools/                 # Build scripts, templates and the fuzzer (not importable)
│   ├── benchmark_templates/ # Templates for new utility and algorithm tasks
│   └── coreutils_fuzzer/  # Generated-input comparison with GNU coreutils
└── _build/                # Generated build artifacts
```

## Example: Test and verify a small program

This example copies standard input to standard output. It has the same
Spec → Core → Proof → entry structure as a utility, without a command line. The
complete files are in [`example/copy/`](example/copy).

Run the commands below in the development container from this repository's root.

### 1. Choose the behavior

Write down the behavior before implementing it:

- Read finite bytes from standard input, including NUL and non-UTF-8 bytes.
- Write the bytes that were read, even if the read ended with an error.
- Return exit status 0 only if both reading and writing succeed; otherwise return 1.
- A failed write may leave a prefix of the requested bytes on standard output. It
  is reported on standard error as `copy: write error: <reason>`.
- Print no other diagnostic and do not change files.

The example has no options or file operands. It is a teaching program, not a
GNU `cat` contribution. A real utility also needs its approved option, diagnostic
and error behavior, GNU comparison tests and generated fuzz cases.

### 2. State the specification

Open [CopySpec.dfy](example/copy/CopySpec.dfy). A specification has two parts.
`PreparedSpec` relates the system state to a `Report`: everything that the run
prints and its exit status. It uses the contracts in
`bench/core/IOContract.dfy`:

```dafny
const OnWriteError := OutputFailure("copy: write error", 1, AtExit)

twostate predicate PreparedSpec(io: BenchIO.IO, report: Report)
  reads io.stdinRegion
{
  exists data: BenchWorld.Bytes, readErr: int ::
    C.ReadStdinSpec(old(io.stdin()), old(io.trustedStreams()), io.stdin(), data, readErr) &&
    report == Printed(data, if readErr == 0 then 0 else 1)
}

twostate predicate Spec(io: BenchIO.IO, exit: int)
  reads io.stdinRegion, io.stdoutRegion, io.stderrRegion
{
  exists report: Report :: PreparedSpec(io, report) && Emitted(io, report, OnWriteError, exit)
}
```

The read contract says that `data` is the consumed input prefix and `readErr` is
the observed error, and the report prints those bytes. The second part,
`Emitted` in [Emission.dfy](bench/core/Emission.dfy), says how a report reaches
the two streams. A failed write leaves a prefix of the output, prints the line of
`OnWriteError` and makes the status 1. `exists` states that these values describe
the result; it does not run an algorithm or choose a different IO result.

`old(...)` refers to the state before the call. `reads` lists the state this
predicate uses. `twostate` allows the predicate to compare the state before and
after a call.

A utility also lists one row for each GNU option in its `Schema`. Its `Decode`
turns the parsed command line into a raw command, which `PreparedSpec` takes as a
further argument; see [Extending benchmark](CONTRIBUTING.md#extending-benchmark).

### 3. Implement the IO calls

[CopyCore.dfy](example/copy/CopyCore.dfy) contains the code. `Prepare` computes
the report:

```dafny
method Prepare(io: BenchIO.IO) returns (report: Report)
  modifies io.stdinRegion
  ensures PreparedSpec(io, report)
{
  var read := io.ReadStdin();
  var readErr := C.ResultErrno(read);
  report := Printed(C.ReadResultData(read), if readErr == 0 then 0 else 1);
}
```

`modifies` permits changes only to standard input. The method promises
`PreparedSpec` for every returned result, including a read failure. `Print`
writes the report and ensures `Emitted`; most utilities use this same method.
`RunCore` calls `Prepare` and then `Print`.

### 4. Connect the result to the main specification

[CopyProof.dfy](example/copy/CopyProof.dfy) proves in `ReportImpliesSpec` that
`PreparedSpec` and `Emitted` imply `Spec`. Its lemma body is empty because Dafny
can prove this small implication by itself. An empty lemma body is still checked;
it is not an assumed fact.

[Copy.dfy](example/copy/Copy.dfy) combines the pieces:

```dafny
method RunCore(io: BenchIO.IO) returns (exit: int)
  modifies io.stdinRegion, io.stdoutRegion, io.stderrRegion
  ensures CopySpec.Spec(io, exit)
{
  ghost var report;
  exit, report := CopyCore.RunCore(io);
  CopyProof.ReportImpliesSpec(io, report, exit);
}
```

The entry method itself promises `Spec`. The lemma helps prove that promise.
The Spec file imports no implementation or proof file.

[CopyCli.dfy](example/copy/CopyCli.dfy) gets the process IO
handle with `BenchIO.Process()`, calls `RunCore` and passes its result to
`BenchIO.Exit`. The build uses the existing `bench/core/IOExtern.cs` adapter
to connect the Dafny calls to real process streams.

### 5. Verify every example file

```sh
make -C example/copy verify
```

Expected output, exit 0 (the library warnings and make command lines are omitted):

```text
...
Dafny program verifier finished with 15 verified, 0 errors
...
```

The target uses `--verify-included-files` to check all five `Copy*.dfy` files.
It fixes the Boogie random seed to 42, as the task verifier does, so the same
sources give the same result on every run. It uses the repository's `--library`
setting for `bench/core`: those existing contracts are assumptions of this
example, not newly proved native IO code.
Dafny warns that these are source-library files. The target allows those warnings,
as the repository's utility verifier does. It does not skip any example proof.

The example's methods have no loops or recursion and prove termination of their
own code. Actual stream reads can wait for input; completion depends on the supplied
IO contracts and a finite input that reaches EOF or an error.

### 6. Build and run the program

```sh
make -C example/copy build
```

Expected output, exit 0 (other build lines omitted):

```text
...
Dafny program verifier did not attempt verification
...
```

This creates `_build/tutorial-copy/copy.dll`. Build and verification are separate
steps, so a successful build does not replace step 5.

```sh
printf 'hello\n' | dotnet _build/tutorial-copy/copy.dll
```

Expected output, exit 0:

```text
hello
```

### 7. Test real IO, including failures

```sh
make -C example/copy test
```

Expected output, exit 0 (build lines omitted):

```text
...
4 passed in <seconds>s
...
```

[Tests.py](example/copy/Tests.py) checks empty input, all 256
byte values, a write to `/dev/full`, and a directory supplied as stdin. Tests
check stdout, stderr and exit status where applicable. The two error tests must
return 1, not silently report success, and the failed write must be reported.
These Linux tests exercise the actual
adapter; they do not inject every possible partial read or write failure. The
proof constrains those partial results under the shared IO contracts.

### 8. See a bug fail both checks

For an exercise, add this line at the end of `RunCore` in `Copy.dfy`:

```dafny
exit := 0;
```

This bug reports success even when reading or writing fails.

```sh
make -C example/copy verify
```

Expected output, exit 2 from make (other lines omitted):

```text
...
Dafny program verifier finished with 14 verified, 1 error
...
```

The failing condition is the postcondition of `RunCore`: `Spec` ties the exit
status to the read and write results. Now check the executable too:

```sh
make -C example/copy test
```

Expected output, exit 2 from make (build output and failure details omitted):

```text
...
2 failed, 2 passed in <seconds>s
...
```

The two failure cases catch the wrong exit status; the two successful IO cases
still pass. Remove the added line before continuing.

```sh
make -C example/copy verify test
```

Expected output, exit 0 (other lines omitted):

```text
...
Dafny program verifier finished with 15 verified, 0 errors
...
4 passed in <seconds>s
...
```
