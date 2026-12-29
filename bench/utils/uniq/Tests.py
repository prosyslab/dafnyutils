"""Check uniq adjacent-line parity against GNU coreutils and verify proof surface."""

import fcntl
import os
import subprocess
import tempfile
import tty
from pathlib import Path

import pytest

from tools.execution import run_candidate
from tools.test_support import (
    BENCH_COMMAND_TIMEOUT_SEC,
    StdoutFailure,
    assert_failing_close_matches_reference,
    assert_failing_stdout_matches_reference,
    assert_result_matches_reference,
    bench_dll_path,
    build_bench_utility,
    build_coreutils_utility,
    can_trace,
    coreutils_binary_path,
    evaluation_target_root,
    latest_bench_utility_source_mtime,
    parity_env,
    run_bench_utility,
    run_coreutils_utility,
    run_dafny_verify,
)

ROOT = evaluation_target_root(Path(__file__).resolve().parents[3])

BENCH_UNIQ_DLL = bench_dll_path(ROOT, ROOT / "_build" / "bench" / "uniq_bench.dll")
COREUTILS_UNIQ = coreutils_binary_path(ROOT, ROOT / "_build" / "coreutils" / "src" / "uniq")
UNIQ_VERIFY_TARGETS = [
    ROOT / "bench" / "utils" / "uniq" / "Spec/UniqSchema.dfy",
    ROOT / "bench" / "utils" / "uniq" / "Impl/UniqCore.dfy",
    ROOT / "bench" / "utils" / "uniq" / "Spec/UniqSpec.dfy",
    ROOT / "bench" / "utils" / "uniq" / "Proof/UniqProof.dfy",
    ROOT / "bench" / "utils" / "uniq" / "Impl/Uniq.dfy",
]


@pytest.fixture(scope="session", autouse=True)
def build_uniq_once(request: pytest.FixtureRequest) -> None:
    # Source verification needs no candidate or GNU executable build.
    if request.session.items and all(
        item.get_closest_marker("dafny_verify") for item in request.session.items
    ):
        return
    lock_path = ROOT / "_build" / "bench" / ".build_bench_lock"
    lock_path.parent.mkdir(parents=True, exist_ok=True)
    with lock_path.open("w", encoding="utf-8") as lock_file:
        fcntl.flock(lock_file, fcntl.LOCK_EX)
        if (
            not BENCH_UNIQ_DLL.exists()
            or latest_bench_utility_source_mtime(ROOT, "uniq") > BENCH_UNIQ_DLL.stat().st_mtime
        ):
            build_bench_utility(ROOT, "uniq")
        if not COREUTILS_UNIQ.exists():
            build_coreutils_utility(ROOT, "uniq")
        fcntl.flock(lock_file, fcntl.LOCK_UN)


def run_bench_uniq(
    args: list[str],
    cwd: Path,
    *,
    input_data: bytes = b"",
) -> tuple[bytes, bytes, int]:
    return run_bench_utility(BENCH_UNIQ_DLL, args, cwd, input_data=input_data)


def run_system_uniq(
    args: list[str],
    cwd: Path,
    *,
    input_data: bytes = b"",
) -> tuple[bytes, bytes, int]:
    return run_coreutils_utility(COREUTILS_UNIQ, "uniq", args, cwd, input_data=input_data)


def assert_uniq_parity(args: list[str], cwd: Path, *, input_data: bytes = b"") -> None:
    ref = run_system_uniq(args, cwd, input_data=input_data)
    bench = run_bench_uniq(args, cwd, input_data=input_data)
    assert_result_matches_reference(ref, bench)


# Historical field skipping compares suffixes after the requested first field.
def test_historical_one_field_skip_matches_coreutils() -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        assert_uniq_parity(["-1"], Path(tmp_dir), input_data=b"a same\nb same\nc other\n")


# A large historical skip count compares empty suffixes after all fields.
def test_historical_large_field_skip_matches_coreutils() -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        assert_uniq_parity(["-7022"], Path(tmp_dir), input_data=b"a one\nb two\nc three\n")


@pytest.mark.parametrize(
    "payload",
    [
        b"",
        b"a\na\n",
        b"a\na",
        b"a\nb",
        b"a\na\nb",
        b"b\na\na\n",
        b"a\nb\nc\n",
    ],
)
def test_default_adjacent_duplicate_suppression_matches_coreutils(payload: bytes) -> None:
    # upstream: coreutils/tests/uniq/uniq.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_uniq_parity([], cwd, input_data=payload)


def test_file_input_matches_coreutils() -> None:
    # upstream: coreutils/tests/uniq/uniq.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        _ = (cwd / "input.txt").write_bytes(b"a\na\nb\n")

        assert_uniq_parity(["input.txt"], cwd)


def test_dash_input_and_stdout_output_operand_match_coreutils() -> None:
    # upstream: coreutils/tests/uniq/uniq.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_uniq_parity(["-", "-"], cwd, input_data=b"x\nx\ny\n")


def test_count_option_matches_coreutils() -> None:
    # upstream: coreutils/tests/uniq/uniq.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_uniq_parity(["-c"], cwd, input_data=b"a\na\nb\n")


def test_repeated_option_matches_coreutils() -> None:
    # upstream: coreutils/tests/uniq/uniq.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_uniq_parity(["--repeated"], cwd, input_data=b"a\na\nb\nc\nc\n")


def test_unique_option_matches_coreutils() -> None:
    # upstream: coreutils/tests/uniq/uniq.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_uniq_parity(["-u"], cwd, input_data=b"a\na\nb\nc\nc\nd\n")


def test_repeated_and_unique_together_suppress_output_matches_coreutils() -> None:
    # upstream: coreutils/tests/uniq/uniq.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_uniq_parity(["-d", "-u"], cwd, input_data=b"a\na\nb\n")


def test_ignore_case_matches_coreutils() -> None:
    # upstream: coreutils/tests/uniq/uniq.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_uniq_parity(["--ignore-case"], cwd, input_data=b"A\na\nB\nb\n")


def test_nul_byte_is_not_a_line_delimiter_matches_coreutils() -> None:
    # upstream: coreutils/tests/uniq/uniq.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_uniq_parity([], cwd, input_data=b"a\x00a\na\n")


def test_missing_file_with_space_operand_quotes_diagnostic_matches_coreutils() -> None:
    # upstream: coreutils/tests/uniq/uniq.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        args = ["a b"]
        ref = run_system_uniq(args, cwd)
        bench = run_bench_uniq(args, cwd)
        assert_result_matches_reference(
            ref,
            bench,
            ignore_stderr_when_exit_nonzero=False,
        )


# A shell-special missing path must use GNU's quoted diagnostic.
def test_missing_file_with_equals_operand_quotes_diagnostic_matches_coreutils() -> None:
    # upstream: none - Covers byte-exact quoting for a missing equals-containing
    # operand not exercised by GNU uniq tests.
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        args = ["a="]
        ref = run_system_uniq(args, cwd)
        bench = run_bench_uniq(args, cwd)
        assert_result_matches_reference(
            ref,
            bench,
            ignore_stderr_when_exit_nonzero=False,
        )


def test_directory_operand_diagnostic_matches_coreutils() -> None:
    # upstream: coreutils/tests/misc/read-errors.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        directory = cwd / "dir"
        directory.mkdir()
        args = ["dir"]
        ref = run_system_uniq(args, cwd)
        bench = run_bench_uniq(args, cwd)
        assert_result_matches_reference(
            ref,
            bench,
            ignore_stderr_when_exit_nonzero=False,
        )


# Usage errors match getopt_long byte for byte, including names of options the benchmark leaves out.
@pytest.mark.parametrize(
    "args",
    [
        ["-x"],
        ["-cx"],
        ["-cé"],
        ["--bogus=1"],
        ["--s"],
        ["--re=1"],
        ["--check-chars"],
        ["-cf"],
        ["--bogus", "--help"],
        ["--version", "--bogus"],
        ["-", "-", "x", "--bogus"],
        ["-", "-", "x", "--version"],
        ["-", "--", "-", "-c"],
        ["-D", "--bogus"],
        ["-f", "1", "-x"],
        ["-z", "--c"],
        ["+5", "--bogus"],
        ["+5", "-", "-", "x"],
        ["-", "+5", "-", "x"],
    ],
)
def test_option_errors_match_coreutils(args: list[str]) -> None:
    # upstream: coreutils/tests/misc/invalid-opt.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_uniq(args, cwd)
        bench = run_bench_uniq(args, cwd)
        assert_result_matches_reference(
            ref,
            bench,
            ignore_stderr_when_exit_nonzero=False,
        )


# GNU accepts the options that the benchmark leaves out, so a later --help or --version still wins.
@pytest.mark.parametrize(
    "args",
    [["-D", "--help"], ["-f", "1", "--version"], ["--group", "--help"], ["+5", "--help"]],
)
def test_help_and_version_win_over_left_out_options(args: list[str]) -> None:
    # upstream: coreutils/tests/help/help-version.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_uniq(args, cwd)
        bench = run_bench_uniq(args, cwd)
        assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


def test_extra_operand_reports_failure() -> None:
    # upstream: coreutils/tests/uniq/uniq.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        _ = (cwd / "input.txt").write_bytes(b"a\n")
        args = ["input.txt", "-", "extra"]
        ref = run_system_uniq(args, cwd)
        bench = run_bench_uniq(args, cwd)
        assert_result_matches_reference(ref, bench)


# After "--" a "+N" operand is a file name. POSIXLY_CORRECT ends the options at the first operand.
def test_operands_after_the_options_match_coreutils() -> None:
    # upstream: coreutils/tests/uniq/uniq.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        _ = (cwd / "+1").write_bytes(b"xa\nya\n")
        assert_uniq_parity(["--", "+1"], cwd)
        env = parity_env() | {"POSIXLY_CORRECT": "1"}
        args = ["-", "-", "-c"]
        ref = run_coreutils_utility(COREUTILS_UNIQ, "uniq", args, cwd, env=env)
        bench = run_bench_utility(BENCH_UNIQ_DLL, args, cwd, env=env)
        assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


def test_traditional_skip_char_operand_reports_benchmark_diagnostic() -> None:
    # upstream: none - Documents this benchmark slice rejecting obsolete GNU +N syntax instead of
    # upstream-reason: treating it as an input file name.
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        _ = (cwd / "+1").write_bytes(b"would-be-file\n")

        stdout, stderr, exit_code = run_bench_uniq(["+1"], cwd, input_data=b"abc\n")

    assert stdout == b""
    assert stderr == (b"uniq: operand '+1' is not supported by this benchmark\n")
    assert exit_code == 1


# A left-out option or an output file ends the run before anything is read or created.
@pytest.mark.parametrize(
    ("args", "feature"),
    [
        (["-D"], "option '-D'"),
        (["--all-repeated=prepend"], "option '--all-repeated'"),
        (["--group"], "option '--group'"),
        (["-f1"], "option '-f'"),
        (["--skip-f=1"], "option '--skip-fields'"),
        (["-s", "1"], "option '-s'"),
        (["-w1"], "option '-w'"),
        (["-c", "-z"], "option '-z'"),
        (["in", "out"], "output file 'out'"),
    ],
)
def test_unsupported_option(args: list[str], feature: str) -> None:
    # upstream: none - Documents the options that the benchmark leaves out.
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        _ = (cwd / "in").write_bytes(b"a\n")

        result = run_bench_uniq(args, cwd, input_data=b"a\n")

        assert result == (b"", f"uniq: {feature} is not supported by this benchmark\n".encode(), 1)
        assert sorted(os.listdir(cwd)) == ["in"]


def test_help_and_version_exit_successfully() -> None:
    # upstream: coreutils/tests/help/help-version.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        for args in (["--help"], ["--version"]):
            ref = run_system_uniq(args, cwd)
            bench = run_bench_uniq(args, cwd)
            assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


def test_deferred_uniq_regressions_placeholder() -> None:
    # Not ported yet: field skipping, character skipping, and check-char width
    # options, including 123-124 coverage, are not implemented in the
    # benchmark schema or semantics.
    # Not ported yet: `-z`/`--zero-terminated` needs NUL-delimited record
    # parsing and output delimiters; this slice models newline-delimited lines.
    # Not ported yet: `-D`, `--all-repeated`, and `--group` delimiter modes,
    # including variants from `triple_test`, are unimplemented GNU extensions.
    # Not ported yet: non-`-` OUTPUT operands need a World/IO write-and-
    # truncate file-content effect, which BenchIO.IO does not currently expose.
    # Not ported yet: locale-sensitive collation and multibyte character
    # width/counting behavior is outside the deterministic C-locale slice.
    # Not ported yet: it targets huge `-f` skip counts, an unimplemented option.
    # Not ported yet: closed-pipe (SIGPIPE) and injected EIO behavior require
    # fault-injection surfaces not modeled by the runner.
    # upstream: coreutils/tests/uniq/uniq.pl
    # upstream: coreutils/tests/uniq/uniq-collate.sh
    # upstream: coreutils/tests/uniq/uniq-perf.sh
    # upstream: coreutils/tests/misc/io-errors.sh
    # upstream: coreutils/tests/misc/option-aliases.sh
    # upstream: coreutils/tests/misc/write-errors.sh
    pytest.skip("requires deferred uniq options or unmodeled host effects")


@pytest.mark.dafny_verify
@pytest.mark.parametrize("target", UNIQ_VERIFY_TARGETS)
def test_uniq_verified_surface_targets(target: Path) -> None:
    # upstream: none - Verifies the Dafny proof surface rather than an upstream runtime script.
    run_dafny_verify(target)


# Directory read errors always quote and escape the input name.
def test_directory_read_diagnostic_escaping_matches_coreutils() -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        (cwd / "a'b").mkdir()
        ref = run_system_uniq(["a'b"], cwd)
        bench = run_bench_uniq(["a'b"], cwd)
        assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


# Extra input operands use GNU's C-locale byte escapes.
@pytest.mark.parametrize("operand", ["a'b", "a\tb", "é"])
def test_extra_operand_diagnostic_escaping_matches_coreutils(operand: str) -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        args = ["-", "-", operand]
        ref = run_system_uniq(args, cwd)
        bench = run_bench_uniq(args, cwd)
        assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


# GNU names a file that does not open. After that every failure is "error reading" the quoted name,
# '-' for standard input. A stdin_path of None closes standard input.
@pytest.mark.parametrize(
    ("args", "stdin_path"),
    [([], "."), (["-"], "."), ([], None), (["/proc/self/mem"], "/dev/null")],
)
def test_read_failure_diagnostics_match_coreutils(args: list[str], stdin_path: str | None) -> None:
    # upstream: coreutils/tests/misc/read-errors.sh
    def install() -> None:
        if stdin_path is None:
            os.close(0)
        else:
            os.dup2(os.open(stdin_path, os.O_RDONLY), 0)

    with tempfile.TemporaryDirectory() as tmp_dir:
        options: dict = {
            "cwd": Path(tmp_dir),
            "env": parity_env(),
            "stdin": subprocess.DEVNULL,
            "stdout": subprocess.PIPE,
            "stderr": subprocess.PIPE,
            "check": False,
            "timeout": BENCH_COMMAND_TIMEOUT_SEC,
            "preexec_fn": install,
        }
        ref = subprocess.run(["uniq", *args], executable=str(COREUTILS_UNIQ), **options)
        bench = run_candidate(BENCH_UNIQ_DLL, args, **options)
    assert (bench.stdout, bench.stderr, bench.returncode) == (
        ref.stdout,
        ref.stderr,
        ref.returncode,
    )


# A read that fails after a part of the input: GNU drops the unfinished line and, with -c, -d or -u,
# the last group. A terminal whose other end is closed gives its data and then fails with EIO.
@pytest.mark.parametrize("args", [[], ["-c"], ["-d"], ["-u"], ["-i"], ["-1"]])
@pytest.mark.parametrize("payload", [b"a\na\nb\nc", b"a\na\nb\nc\n", b"q\nr\nr\n", b"x"])
def test_read_failure_after_data_matches_coreutils(args: list[str], payload: bytes) -> None:
    # upstream: coreutils/tests/misc/read-errors.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        results = []
        for run_bench in (False, True):
            master, slave = os.openpty()
            try:
                tty.setraw(slave)
                _ = os.write(slave, payload)
                os.close(slave)
                options: dict = {
                    "cwd": Path(tmp_dir),
                    "env": parity_env(),
                    "stdin": master,
                    "stdout": subprocess.PIPE,
                    "stderr": subprocess.PIPE,
                    "check": False,
                    "timeout": BENCH_COMMAND_TIMEOUT_SEC,
                }
                if run_bench:
                    done = run_candidate(BENCH_UNIQ_DLL, args, **options)
                else:
                    done = subprocess.run(
                        ["uniq", *args], executable=str(COREUTILS_UNIQ), **options
                    )
            finally:
                os.close(master)
            results.append((done.stdout, done.stderr, done.returncode))
    assert results[1] == results[0]


# An input whose close fails was read to its end: GNU writes all groups, then reports a read error.
@pytest.mark.parametrize(
    ("args", "payload"),
    [
        (["a"], b"x\nx\ny"),
        (["-c", "a"], b"x\nx\ny\n"),
        (["-u", "a"], b"x\ny\ny\n"),
        (["a"], b""),
    ],
    ids=["unterminated-line", "counted", "unique", "empty"],
)
def test_failed_close_matches_coreutils(tmp_path: Path, args: list[str], payload: bytes) -> None:
    # upstream: coreutils/tests/misc/read-errors.sh
    if not can_trace():
        pytest.skip("making close fail needs strace and the right to trace")
    (tmp_path / "a").write_bytes(payload)
    assert_failing_close_matches_reference(
        COREUTILS_UNIQ, BENCH_UNIQ_DLL, "uniq", args, tmp_path, ["a"]
    )


@pytest.mark.parametrize("failure", [StdoutFailure.FULL, StdoutFailure.CLOSED])
@pytest.mark.parametrize("args", [["--help"], ["--version"], [], ["-c"], ["missing"]])
def test_failing_stdout_matches_coreutils(args: list[str], failure: StdoutFailure) -> None:
    # upstream: coreutils/tests/misc/write-errors.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        assert_failing_stdout_matches_reference(
            COREUTILS_UNIQ,
            BENCH_UNIQ_DLL,
            "uniq",
            args,
            Path(tmp_dir),
            failure,
            input_data=b"a\na\nb\n",
        )


# Long inputs: many lines, one long run of equal lines and one long line.
@pytest.mark.parametrize(
    ("args", "payload"),
    [
        ([], b"".join(b"%d\n" % n for n in range(50000))),
        (["-c"], b"a\n" * 50000),
        (["-i", "-1"], (b"x " + b"A" * 50000 + b"\n") + (b"y " + b"a" * 50000 + b"\n")),
    ],
    ids=["distinct-lines", "equal-lines", "long-lines"],
)
def test_long_input_matches_coreutils(args: list[str], payload: bytes) -> None:
    # upstream: coreutils/tests/uniq/uniq-perf.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        assert_uniq_parity(args, Path(tmp_dir), input_data=payload)
