"""GNU parity cases for sum, including coreutils/tests/cksum/sum.pl and sum-sysv.sh scenarios."""

import os
import subprocess
from functools import partial
from pathlib import Path

import pytest

from tools.execution import run_candidate
from tools.test_support import (
    BENCH_COMMAND_TIMEOUT_SEC,
    StdoutFailure,
    assert_failing_stdout_matches_reference,
    assert_result_matches_reference,
    bench_dll_path,
    build_bench_utility,
    build_coreutils_utility,
    coreutils_binary_path,
    evaluation_target_root,
    parity_env,
    run_bench_utility,
    run_coreutils_utility,
    run_dafny_verify,
)

ROOT = evaluation_target_root(Path(__file__).resolve().parents[3])
UTILITY = "sum"
PROJECT = ROOT / "bench" / "utils" / UTILITY

ALNUM = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789"


@pytest.fixture(scope="session")
def executables() -> tuple[Path, Path]:
    """Build the two targets only for runtime cases; local Make targets use -n0."""
    build_bench_utility(ROOT, UTILITY)
    build_coreutils_utility(ROOT, UTILITY)
    return (
        coreutils_binary_path(ROOT, ROOT / "_build/coreutils/src" / UTILITY),
        bench_dll_path(ROOT, ROOT / "_build/bench" / f"{UTILITY}_bench.dll"),
    )


def assert_parity(
    executables: tuple[Path, Path],
    args: list[str],
    cwd: Path,
    *,
    input_data: bytes = b"",
) -> None:
    """Compare a read-only scenario, including stderr on error exits."""
    reference, candidate = executables
    expected = run_coreutils_utility(reference, UTILITY, args, cwd, input_data=input_data)
    actual = run_bench_utility(candidate, args, cwd, input_data=input_data)
    assert_result_matches_reference(expected, actual, ignore_stderr_when_exit_nonzero=False)


def assert_upstream_parity(
    executables: tuple[Path, Path],
    args: list[str],
    cwd: Path,
    expected_stdout: bytes,
    *,
    input_data: bytes = b"",
) -> None:
    """Check the upstream expectation on GNU, then compare the Dafny result with GNU."""
    reference, candidate = executables
    expected = run_coreutils_utility(reference, UTILITY, args, cwd, input_data=input_data)
    actual = run_bench_utility(candidate, args, cwd, input_data=input_data)
    assert expected == (expected_stdout, b"", 0)
    assert_result_matches_reference(expected, actual, ignore_stderr_when_exit_nonzero=False)


# Match the BSD (default, -r) and System V (-s) checksums and block counts of one file.
@pytest.mark.parametrize(
    ("args", "data", "expected_stdout"),
    [
        pytest.param([], b"", b"00000     0 f\n", id="1"),
        pytest.param([], b"a", b"00097     1 f\n", id="2"),
        pytest.param([], b"abc", b"16556     1 f\n", id="3"),
        pytest.param([], b"message digest", b"26423     1 f\n", id="4"),
        pytest.param([], b"abcdefghijklmnopqrstuvwxyz", b"53553     1 f\n", id="5"),
        pytest.param([], ALNUM, b"25587     1 f\n", id="6"),
        pytest.param([], b"1234567890" * 8, b"21845     1 f\n", id="7"),
        pytest.param(["-r"], b"a" * 1024, b"65409     1 f\n", id="a-r-1k"),
        pytest.param(["-s"], b"a" * 1024, b"33793 2 f\n", id="a-s-1k"),
        pytest.param(["-r"], b"b" * 2048, b"65223     2 f\n", id="b-r-2k"),
        pytest.param(["-s"], b"b" * 2048, b"4099 4 f\n", id="b-s-2k"),
        pytest.param(["-s"], b"", b"0 0 f\n", id="1s"),
        pytest.param(["-s"], b"a", b"97 1 f\n", id="2s"),
        pytest.param(["-s"], b"abc", b"294 1 f\n", id="3s"),
        pytest.param(["-s"], b"message digest", b"1413 1 f\n", id="4s"),
        pytest.param(["-s"], b"abcdefghijklmnopqrstuvwxyz", b"2847 1 f\n", id="5s"),
        pytest.param(["-s"], ALNUM, b"5387 1 f\n", id="6s"),
        pytest.param(["-s"], b"1234567890" * 8, b"4200 1 f\n", id="7s"),
    ],
)
def test_upstream_file_checksums_match_coreutils(
    executables: tuple[Path, Path],
    tmp_path: Path,
    args: list[str],
    data: bytes,
    expected_stdout: bytes,
) -> None:
    # upstream: coreutils/tests/cksum/sum.pl
    # upstream-reason: ports cases 1-7, a-r-1k, a-s-1k, b-r-2k, b-s-2k and 1s-7s.
    (tmp_path / "f").write_bytes(data)
    assert_upstream_parity(executables, [*args, "f"], tmp_path, expected_stdout)


# Fold a System V byte total that overflows 16 bits twice, read from standard input.
@pytest.mark.parametrize(
    ("data", "expected_stdout"),
    [
        pytest.param(b"\xff" * 16843009, b"65535 32897\n", id="floor-2-32-over-255"),
        pytest.param(b"\xff" * 16843010, b"254 32897\n", id="one-more-byte"),
    ],
)
def test_upstream_sysv_overflow_matches_coreutils(
    executables: tuple[Path, Path], tmp_path: Path, data: bytes, expected_stdout: bytes
) -> None:
    # upstream: coreutils/tests/cksum/sum-sysv.sh
    # upstream-reason: ports both chr(255) streams piped into sum -s.
    assert_upstream_parity(executables, ["-s"], tmp_path, expected_stdout, input_data=data)


# Match operand naming, standard-input reuse and the last of -r/-s winning.
@pytest.mark.parametrize(
    ("args", "input_data"),
    [
        pytest.param([], b"hello", id="stdin-without-name"),
        pytest.param(["-s"], b"hello", id="sysv-stdin-without-name"),
        pytest.param(["-"], b"hello", id="explicit-stdin-named"),
        pytest.param(["-", "-"], b"hi", id="second-stdin-reads-nothing"),
        pytest.param(["a", "-", "b", "-"], b"hi", id="files-and-stdin-interleaved"),
        pytest.param(["a", "b", "big"], b"", id="several-files"),
        pytest.param(["-s", "a", "b", "big"], b"", id="several-files-sysv"),
        pytest.param(["--sysv", "big"], b"", id="long-sysv"),
        pytest.param(["--sy", "big"], b"", id="abbreviated-sysv"),
        pytest.param(["-rs", "big"], b"", id="bundle-last-is-sysv"),
        pytest.param(["-sr", "big"], b"", id="bundle-last-is-bsd"),
        pytest.param(["-s", "big", "-r"], b"", id="permuted-last-is-bsd"),
        pytest.param(["a b", "it's"], b"", id="names-printed-unquoted"),
        pytest.param(["--", "-s"], b"", id="double-dash-operand"),
    ],
)
def test_operands_match_coreutils(
    executables: tuple[Path, Path], tmp_path: Path, args: list[str], input_data: bytes
) -> None:
    # upstream: none - sum.pl only checks single-file checksums.
    # upstream-reason: covers operand names, repeated stdin and option ordering.
    (tmp_path / "a").write_bytes(b"hello")
    (tmp_path / "b").write_bytes(bytes(range(256)) * 3)
    (tmp_path / "big").write_bytes(bytes(range(251)) * 4000)
    (tmp_path / "a b").write_bytes(b"x")
    (tmp_path / "it's").write_bytes(b"y")
    (tmp_path / "-s").write_bytes(b"dash")
    assert_parity(executables, args, tmp_path, input_data=input_data)


# Report unreadable operands with quoted names, keep going and exit 1.
@pytest.mark.parametrize(
    "args",
    [
        pytest.param(["missing"], id="missing-file"),
        pytest.param(["a", "missing", "a"], id="missing-between-files"),
        pytest.param(["-s", "missing", "a"], id="missing-sysv"),
        pytest.param(["dir", "a"], id="directory"),
        pytest.param([""], id="empty-name"),
        pytest.param(["no such file"], id="quoted-name"),
    ],
)
def test_read_errors_match_coreutils(
    executables: tuple[Path, Path], tmp_path: Path, args: list[str]
) -> None:
    # upstream: none - sum.pl has no unreadable-operand case.
    # upstream-reason: checks the quotef diagnostic, partial output and exit status.
    (tmp_path / "a").write_bytes(b"hello")
    (tmp_path / "dir").mkdir()
    assert_parity(executables, args, tmp_path)


# Match help, version and getopt diagnostics, including --help before a bad option.
@pytest.mark.parametrize(
    "args",
    [
        pytest.param(["--help"], id="help"),
        pytest.param(["--version"], id="version"),
        pytest.param(["--he"], id="abbreviated-help"),
        pytest.param(["--help", "--version"], id="help-before-version"),
        pytest.param(["--version", "--help"], id="version-before-help"),
        pytest.param(["--help", "-x"], id="help-before-invalid"),
        pytest.param(["-x", "--help"], id="invalid-before-help"),
        pytest.param(["-x"], id="invalid-short"),
        pytest.param(["-rx"], id="invalid-in-bundle"),
        pytest.param(["--foo"], id="unrecognized-long"),
        pytest.param(["---"], id="three-dashes"),
        pytest.param(["--sysv=1"], id="sysv-with-argument"),
        pytest.param(["--he=x"], id="help-with-argument"),
        pytest.param(["--=x"], id="ambiguous-empty-name"),
    ],
)
def test_cli_matches_coreutils(
    executables: tuple[Path, Path], tmp_path: Path, args: list[str]
) -> None:
    # upstream: none - sum.pl does not exercise option parsing.
    # upstream-reason: covers getopt_long diagnostics and help/version precedence.
    assert_parity(executables, args, tmp_path)


# A closed standard stream gives GNU's diagnostics, also the one for closing standard input.
@pytest.mark.parametrize(
    ("args", "closed"),
    [
        pytest.param([], 0, id="stdin-default"),
        pytest.param(["a", "-", "missing"], 0, id="stdin-between-files"),
        pytest.param(["a"], 0, id="stdin-unused"),
        pytest.param(["a", "missing"], 1, id="stdout"),
        pytest.param(["a", "missing", "a"], 2, id="stderr"),
    ],
)
def test_closed_standard_stream_matches_coreutils(
    executables: tuple[Path, Path], tmp_path: Path, args: list[str], closed: int
) -> None:
    # upstream: coreutils/tests/misc/write-errors.sh
    reference, candidate = executables
    (tmp_path / "a").write_bytes(b"hello")
    options: dict = {
        "cwd": tmp_path,
        "env": parity_env(),
        "stdin": subprocess.DEVNULL,
        "stdout": subprocess.PIPE,
        "stderr": subprocess.PIPE,
        "check": False,
        "timeout": BENCH_COMMAND_TIMEOUT_SEC,
        "preexec_fn": partial(os.close, closed),
    }
    expected = subprocess.run([UTILITY, *args], executable=str(reference), **options)
    actual = run_candidate(candidate, args, **options)
    assert (actual.stdout, actual.stderr, actual.returncode) == (
        expected.stdout,
        expected.stderr,
        expected.returncode,
    )


# A full standard output is reported without a reason, after every other diagnostic.
@pytest.mark.parametrize(
    "args",
    [
        pytest.param(["--help"], id="help"),
        pytest.param(["a", "missing"], id="line-and-error"),
        pytest.param(["missing"], id="error-only"),
    ],
)
def test_full_stdout_matches_coreutils(
    executables: tuple[Path, Path], tmp_path: Path, args: list[str]
) -> None:
    # upstream: coreutils/tests/misc/write-errors.sh
    reference, candidate = executables
    (tmp_path / "a").write_bytes(b"hello")
    assert_failing_stdout_matches_reference(
        reference, candidate, UTILITY, args, tmp_path, StdoutFailure.FULL
    )


# Check each proof module as well as the entry contract required by make check.
@pytest.mark.dafny_verify
@pytest.mark.parametrize(
    "filename",
    ["Impl/SumCore.dfy", "Proof/SumProof.dfy", "Impl/Sum.dfy"],
)
def test_verify_module(filename: str) -> None:
    # upstream: none - Checks the Dafny proof surface, not GNU runtime behavior.
    run_dafny_verify(PROJECT / filename)
