"""Check comm sorted-file parity against GNU coreutils and verify proof surface."""

import fcntl
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

import pytest

from tools.environment import EVAL_BENCH_EXECUTION_KIND_ENV
from tools.execution import CandidateExecutionKind
from tools.test_support import (
    StdoutFailure,
    assert_failing_stdout_matches_reference,
    assert_result_matches_reference,
    bench_dll_path,
    build_bench_utility,
    build_coreutils_utility,
    coreutils_binary_path,
    evaluation_target_root,
    latest_bench_utility_source_mtime,
    parity_env,
    run_bench_utility,
    run_coreutils_utility,
    run_dafny_verify,
)

ROOT = evaluation_target_root(Path(__file__).resolve().parents[3])

BENCH_COMM_DLL = bench_dll_path(ROOT, ROOT / "_build" / "bench" / "comm_bench.dll")
COREUTILS_COMM = coreutils_binary_path(ROOT, ROOT / "_build" / "coreutils" / "src" / "comm")
COMM_VERIFY_TARGETS = [
    ROOT / "bench" / "utils" / "comm" / "Spec/CommSchema.dfy",
    ROOT / "bench" / "utils" / "comm" / "Impl/CommCore.dfy",
    ROOT / "bench" / "utils" / "comm" / "Spec/CommSpec.dfy",
    ROOT / "bench" / "utils" / "comm" / "Proof/CommProof.dfy",
    ROOT / "bench" / "utils" / "comm" / "Impl/Comm.dfy",
]


@pytest.fixture(scope="session", autouse=True)
def build_comm_once(request: pytest.FixtureRequest) -> None:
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
            not BENCH_COMM_DLL.exists()
            or latest_bench_utility_source_mtime(ROOT, "comm") > BENCH_COMM_DLL.stat().st_mtime
        ):
            build_bench_utility(ROOT, "comm")
        if not COREUTILS_COMM.exists():
            build_coreutils_utility(ROOT, "comm")
        fcntl.flock(lock_file, fcntl.LOCK_UN)


def run_bench_comm(
    args: list[str],
    cwd: Path,
    *,
    input_data: bytes = b"",
) -> tuple[bytes, bytes, int]:
    return run_bench_utility(BENCH_COMM_DLL, args, cwd, input_data=input_data)


def run_system_comm(
    args: list[str],
    cwd: Path,
    *,
    input_data: bytes = b"",
) -> tuple[bytes, bytes, int]:
    return run_coreutils_utility(COREUTILS_COMM, "comm", args, cwd, input_data=input_data)


def assert_comm_parity(
    args: list[str],
    cwd: Path,
    *,
    input_data: bytes = b"",
    check_stderr: bool = True,
) -> None:
    ref = run_system_comm(args, cwd, input_data=input_data)
    bench = run_bench_comm(args, cwd, input_data=input_data)
    assert_result_matches_reference(
        ref,
        bench,
        ignore_stderr_when_exit_nonzero=not check_stderr,
    )


def write_comm_inputs(cwd: Path) -> None:
    _ = (cwd / "a").write_bytes(b"1\n3\n3\n3")
    _ = (cwd / "b").write_bytes(b"2\n2\n3\n3\n3")


def write_comm_nul_inputs(cwd: Path) -> None:
    _ = (cwd / "za").write_bytes(b"1\0003\0003\0003")
    _ = (cwd / "zb").write_bytes(b"2\0002\0003\0003\0003")


def test_default_three_columns_match_coreutils() -> None:
    # upstream: coreutils/tests/misc/comm.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        write_comm_inputs(cwd)

        assert_comm_parity(["a", "b"], cwd)


@pytest.mark.parametrize(
    "args",
    [
        ["-1", "a", "b"],
        ["-2", "a", "b"],
        ["-3", "a", "b"],
        ["-1", "-2", "a", "b"],
        ["-1", "-3", "a", "b"],
        ["-2", "-3", "a", "b"],
        ["-1", "-2", "-3", "a", "b"],
        ["-12", "a", "b"],
        ["-23", "a", "b"],
    ],
)
def test_suppressed_columns_match_coreutils(args: list[str]) -> None:
    # upstream: coreutils/tests/misc/comm.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        write_comm_inputs(cwd)

        assert_comm_parity(args, cwd)


# Output delimiters preserve ASCII, empty, and UTF-8 text bytes in every column.
@pytest.mark.parametrize(
    "args",
    [
        ["--output-delimiter=,", "a", "b"],
        ["--output-delimiter=é", "a", "b"],
        ["--output-delimiter=++", "a", "b"],
        ["--output-delimiter=", "a", "b"],
    ],
)
def test_output_delimiters_match_coreutils(args: list[str]) -> None:
    # Alternate output delimiters position later columns with the requested delimiter bytes.
    # upstream: coreutils/tests/misc/comm.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        write_comm_inputs(cwd)

        assert_comm_parity(args, cwd)


def test_duplicate_matching_output_delimiters_match_coreutils() -> None:
    # Repeating the same output delimiter value is accepted by GNU comm.
    # upstream: coreutils/tests/misc/comm.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        write_comm_inputs(cwd)

        assert_comm_parity(["--output-delimiter=,", "--output-delimiter=,", "a", "b"], cwd)


def test_duplicate_conflicting_output_delimiters_match_coreutils() -> None:
    # Conflicting output delimiter values are rejected before files are compared.
    # upstream: coreutils/tests/misc/comm.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        write_comm_inputs(cwd)

        assert_comm_parity(
            ["--output-delimiter=,", "--output-delimiter=+", "a", "b"],
            cwd,
            check_stderr=True,
        )


@pytest.mark.parametrize(
    "args",
    [
        ["--total", "a", "b"],
        ["--total", "-123", "a", "b"],
        ["--total", "--output-delimiter=", "a", "b"],
    ],
)
def test_total_rows_match_coreutils(args: list[str]) -> None:
    # Total mode reports per-column counts even when regular comparison rows are suppressed.
    # upstream: coreutils/tests/misc/comm.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        write_comm_inputs(cwd)

        assert_comm_parity(args, cwd)


@pytest.mark.parametrize(
    "args",
    [
        ["-z", "za", "zb"],
        ["-z", "-1", "za", "zb"],
        ["-z", "-23", "za", "zb"],
        ["-z", "--output-delimiter=", "za", "zb"],
        ["--total", "-z", "za", "zb"],
        ["--total", "-z123", "--output-delimiter=,", "za", "zb"],
    ],
)
def test_zero_terminated_modes_match_coreutils(args: list[str]) -> None:
    # Zero-terminated mode uses NUL records and NUL output terminators.
    # upstream: coreutils/tests/misc/comm.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        write_comm_nul_inputs(cwd)

        assert_comm_parity(args, cwd)


@pytest.mark.parametrize(
    ("args", "input_data"),
    [
        (["-", "b"], b"1\n3\n3\n3"),
        (["a", "-"], b"2\n2\n3\n3\n3"),
    ],
)
def test_single_stdin_operand_matches_coreutils(args: list[str], input_data: bytes) -> None:
    # A single `-` operand is read from stdin and compared with the named sorted input.
    # upstream: none - Adds comm stdin-operand parity beyond upstream runtime coverage.
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        write_comm_inputs(cwd)

        assert_comm_parity(args, cwd, input_data=input_data)


def test_empty_and_final_unterminated_lines_match_coreutils() -> None:
    # upstream: coreutils/tests/misc/comm.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        _ = (cwd / "left").write_bytes(b"\na\nb")
        _ = (cwd / "right").write_bytes(b"\nb\nc")

        assert_comm_parity(["left", "right"], cwd)


@pytest.mark.parametrize(
    "args",
    [
        [],
        ["a"],
        ["a", "b", "extra"],
    ],
)
def test_operand_count_diagnostics_match_coreutils(args: list[str]) -> None:
    # upstream: coreutils/tests/misc/comm.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        write_comm_inputs(cwd)

        assert_comm_parity(args, cwd, check_stderr=True)


@pytest.mark.parametrize(
    "args",
    [
        ["missing", "b"],
        ["a", "missing"],
        ["a b", "b"],
    ],
)
def test_file_diagnostics_match_coreutils(args: list[str]) -> None:
    # upstream: coreutils/tests/misc/comm.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        write_comm_inputs(cwd)

        assert_comm_parity(args, cwd, check_stderr=True)


def test_directory_operand_diagnostic_matches_coreutils() -> None:
    # upstream: coreutils/tests/misc/read-errors.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        directory = cwd / "dir"
        directory.mkdir()
        _ = (cwd / "b").write_bytes(b"1\n")

        assert_comm_parity(["dir", "b"], cwd, check_stderr=True)


def test_invalid_short_option_matches_coreutils() -> None:
    # upstream: coreutils/tests/misc/invalid-opt.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_comm_parity(["-9", "a", "b"], cwd, check_stderr=True)


def assert_exact_parity(args: list[str], cwd: Path, *, input_data: bytes = b"") -> None:
    reference = run_system_comm(args, cwd, input_data=input_data)
    bench = run_bench_comm(args, cwd, input_data=input_data)
    assert_result_matches_reference(reference, bench, ignore_stderr_when_exit_nonzero=False)


# Unsorted input is merged as it stands; GNU warns once for each file after it has met a line that
# only one file has, and fails at the end.
@pytest.mark.parametrize(
    ("first", "second"),
    [
        (b"1\n3", b"3\n2"),
        (b"3\n1\n0", b"3\n2\n0"),
        (b"3\n1", b"3\n2"),
        (b"0\n3\n1", b"2\n3"),
        (b"0\n3", b"2\n3\n1"),
        (b"2\n1\n0", b"2\n1\n0"),
        (b"Xa\nX\n", b""),
        (b"b\na\n", b"a\nb\n"),
        (b"b\nb\na\nz\n", b"b\n"),
    ],
)
@pytest.mark.parametrize("options", [[], ["--total"], ["-12", "--total"], ["-3"]])
def test_unsorted_inputs_match_coreutils(
    tmp_path: Path, first: bytes, second: bytes, options: list[str]
) -> None:
    # upstream: coreutils/tests/misc/comm.pl
    (tmp_path / "a").write_bytes(first)
    (tmp_path / "b").write_bytes(second)
    assert_exact_parity([*options, "a", "b"], tmp_path)


# A warning that cannot flush standard output ends the run at the next line of output.
@pytest.mark.parametrize(
    "args",
    [
        ["a", "b"],
        ["--total", "a", "b"],
        ["--total", "-1", "a", "b"],
        ["--total", "-2", "a", "b"],
        ["--total", "-23", "b", "a"],
        ["--total", "-123", "a", "b"],
        ["b", "a"],
        ["a", "a"],
        ["a", "missing"],
        ["--help"],
    ],
)
@pytest.mark.parametrize("failure", [StdoutFailure.FULL, StdoutFailure.CLOSED])
def test_failed_stdout_matches_coreutils(
    tmp_path: Path, args: list[str], failure: StdoutFailure
) -> None:
    # upstream: coreutils/tests/misc/write-errors.sh
    (tmp_path / "a").write_bytes(b"1\n3\n2\n4\n")
    (tmp_path / "b").write_bytes(b"2\n3\n1\n")
    assert_failing_stdout_matches_reference(
        COREUTILS_COMM, BENCH_COMM_DLL, "comm", args, tmp_path, failure
    )


# FILE1 is read before FILE2 is opened, and a FILE that cannot be read ends the run.
@pytest.mark.parametrize(
    "args",
    [["d", "missing"], ["missing", "d"], ["a", "d"], ["d", "a"], ["e", "d"], ["", "a"]],
)
def test_unreadable_operands_match_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: coreutils/tests/misc/read-errors.sh
    (tmp_path / "a").write_bytes(b"1\n")
    (tmp_path / "e").write_bytes(b"")
    (tmp_path / "d").mkdir()
    assert_exact_parity(args, tmp_path)


# The command line as GNU reads it: the conflict of two delimiters comes before all that follows.
@pytest.mark.parametrize(
    "args",
    [
        ["--output-delimiter=a", "--output-delimiter=b", "--help"],
        ["--output-delimiter=a", "--output-delimiter=b", "--bad"],
        ["--output-delimiter=", "--output-delimiter=,", "--check-order"],
        ["--output-delimiter=a", "--output-delimiter=a", "--output-delimiter=b", "a", "b"],
        ["--help", "--output-delimiter=a", "--output-delimiter=b"],
        ["--output-delimiter=a", "--help", "--bad"],
        ["--help", "--bad"],
        ["--total=3", "a", "b"],
        ["-1x", "a", "b"],
        ["--output-delimiter"],
        ["--o", "x", "--t", "--z", "a", "b"],
        ["a", "-12", "--", "b"],
        ["a", "--"],
        ["--version"],
    ],
)
def test_command_line_matches_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: coreutils/tests/misc/comm.pl
    write_comm_inputs(tmp_path)
    assert_exact_parity(args, tmp_path)


def run_with_failing_close(
    command: list[str], cwd: Path, failing: list[str]
) -> tuple[bytes, bytes, int]:
    """Run `command` under strace, which makes each close of a file in `failing` fail with EIO."""
    trace = "strace -qq -f -o /dev/null -e trace=close -e inject=close:error=EIO".split()
    for name in failing:
        trace += ["-P", str((cwd / name).resolve())]
    completed = subprocess.run(
        [*trace, *command], cwd=cwd, env=parity_env(), capture_output=True, check=False, timeout=60
    )
    return completed.stdout, completed.stderr, completed.returncode


def can_trace() -> bool:
    """Tell whether strace is installed and may trace a process."""
    if shutil.which("strace") is None:
        return False
    probe = ["strace", "-qq", "-o", "/dev/null", "true"]
    return subprocess.run(probe, capture_output=True, check=False).returncode == 0


# A file whose close fails was read to its end. GNU merges all of it, then names the first such
# file and prints neither the total line nor the message about unsorted input.
@pytest.mark.parametrize(
    ("args", "failing", "first"),
    [
        (["a", "b"], ["a"], b"a\nc"),
        (["b", "a"], ["a"], b"a\nc"),
        (["--total", "a", "b"], ["a"], b"a\nc"),
        (["--total", "a", "b"], ["b"], b"a\nc"),
        (["a", "b"], ["a", "b"], b"a\nc"),
        (["a", "b"], ["a"], b""),
        (["--total", "a", "b"], ["a"], b"c\na\n"),
    ],
)
def test_failed_close_matches_coreutils(
    tmp_path: Path, args: list[str], failing: list[str], first: bytes
) -> None:
    # upstream: coreutils/tests/misc/read-errors.sh
    if not can_trace():
        pytest.skip("making close fail needs strace and the right to trace")
    (tmp_path / "a").write_bytes(first)
    (tmp_path / "b").write_bytes(b"b\nd\ne\n")
    candidate = [str(BENCH_COMM_DLL.resolve()), *args]
    kind = os.environ.get(EVAL_BENCH_EXECUTION_KIND_ENV, CandidateExecutionKind.DOTNET.value)
    if CandidateExecutionKind(kind) == CandidateExecutionKind.DOTNET:
        candidate = ["dotnet", *candidate]
    gnu = ["bash", "-c", 'exec -a comm "$0" "$@"', str(COREUTILS_COMM), *args]
    reference = run_with_failing_close(gnu, tmp_path, failing)
    bench = run_with_failing_close(candidate, tmp_path, failing)
    assert_result_matches_reference(reference, bench, ignore_stderr_when_exit_nonzero=False)


# What the benchmark leaves out is named as not supported, never as invalid.
@pytest.mark.parametrize(
    ("args", "feature"),
    [
        (["--check-order", "a", "b"], "option '--check-order'"),
        (["--nocheck-order", "a", "b"], "option '--nocheck-order'"),
        (["--c", "a", "b"], "option '--check-order'"),
        (["-", "-"], "reading standard input twice"),
    ],
)
def test_left_out_input_is_not_supported(tmp_path: Path, args: list[str], feature: str) -> None:
    # upstream: none - the diagnostic of this benchmark
    write_comm_inputs(tmp_path)
    bench = run_bench_comm(args, tmp_path, input_data=b"a\n")
    assert bench == (b"", f"comm: {feature} is not supported by this benchmark\n".encode(), 1)


@pytest.mark.dafny_verify
@pytest.mark.parametrize("target", COMM_VERIFY_TARGETS)
def test_comm_verified_surface_targets(target: Path) -> None:
    # upstream: none - Verifies the Dafny proof surface rather than an upstream runtime script.
    run_dafny_verify(target)


# Operand-count errors use C-locale byte quoting.
@pytest.mark.parametrize("args", [["x'y"], ["a", "b", "é"]])
def test_escape_audit_operand_count(args: list[str]) -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        assert_comm_parity(args, Path(tmp_dir), check_stderr=True)


# File errors use GNU's shell quoting with colon forcing.
@pytest.mark.parametrize("path", ["x'y", "x;y", "é"])
def test_escape_audit_missing_file(path: str) -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        assert_comm_parity([path, "other"], Path(tmp_dir), check_stderr=True)
