"""Check factor parity against GNU coreutils and verify its Dafny proof surface."""

import fcntl
import os
import subprocess
import tempfile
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
    run_dafny_verify,
)

ROOT = evaluation_target_root(Path(__file__).resolve().parents[3])

BENCH_FACTOR_DLL = bench_dll_path(ROOT, ROOT / "_build" / "bench" / "factor_bench.dll")
COREUTILS_FACTOR = coreutils_binary_path(ROOT, ROOT / "_build" / "coreutils" / "src" / "factor")
FACTOR_VERIFY_TARGETS = [
    ROOT / "bench" / "utils" / "factor" / "Impl/FactorCore.dfy",
    ROOT / "bench" / "utils" / "factor" / "Proof/FactorProof.dfy",
    ROOT / "bench" / "utils" / "factor" / "Impl/Factor.dfy",
]


def build_bench_factor() -> None:
    build_bench_utility(ROOT, "factor")


def build_coreutils_factor() -> None:
    build_coreutils_utility(ROOT, "factor")


def latest_bench_factor_source_mtime() -> float:
    sources = [
        ROOT / "bench" / "core" / "IO.dfy",
        ROOT / "bench" / "core" / "IOExtern.cs",
    ]
    sources.extend((ROOT / "bench" / "core").glob("*.dfy"))
    sources.extend((ROOT / "bench" / "utils" / "factor").rglob("*.dfy"))
    newest = 0.0
    for source in sources:
        try:
            newest = max(newest, source.stat().st_mtime)
        except FileNotFoundError:
            continue
    return newest


@pytest.fixture(scope="session", autouse=True)
def build_factor_once(request: pytest.FixtureRequest) -> None:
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
            not BENCH_FACTOR_DLL.exists()
            or latest_bench_factor_source_mtime() > BENCH_FACTOR_DLL.stat().st_mtime
        ):
            build_bench_factor()
        if not COREUTILS_FACTOR.exists():
            build_coreutils_factor()
        fcntl.flock(lock_file, fcntl.LOCK_UN)


def parity_env() -> dict[str, str]:
    env = os.environ.copy()
    env["LC_ALL"] = "C"
    env["LANG"] = "C"
    env["TZ"] = "UTC0"
    env["TERM"] = "dumb"
    env["NO_COLOR"] = "1"
    env["CLICOLOR_FORCE"] = "0"
    env["FORCE_COLOR"] = "0"
    return env


def run_bench_factor(
    args: list[str], cwd: Path, *, input_data: bytes = b""
) -> tuple[bytes, bytes, int]:
    completed = run_candidate(
        BENCH_FACTOR_DLL,
        args,
        cwd=cwd,
        check=False,
        input=input_data,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=False,
        env=parity_env(),
        timeout=BENCH_COMMAND_TIMEOUT_SEC,
    )
    return completed.stdout, completed.stderr, completed.returncode


def run_system_factor(
    args: list[str], cwd: Path, *, input_data: bytes = b""
) -> tuple[bytes, bytes, int]:
    completed = subprocess.run(
        ["factor", *args],
        executable=str(COREUTILS_FACTOR),
        cwd=cwd,
        check=False,
        input=input_data,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=False,
        env=parity_env(),
        timeout=BENCH_COMMAND_TIMEOUT_SEC,
    )
    return completed.stdout, completed.stderr, completed.returncode


def verify_factor_module(target: Path) -> None:
    run_dafny_verify(target)


def assert_same_result(
    ref_result: tuple[bytes, bytes, int],
    bench_result: tuple[bytes, bytes, int],
) -> None:
    assert_result_matches_reference(ref_result, bench_result, ignore_stderr_when_exit_nonzero=False)


@pytest.mark.parametrize(
    "args",
    [["3000", "--exponents"], ["--exponents", "3000"]],
)
def test_exponents_and_permuted_operands_match_coreutils(args: list[str]) -> None:
    # upstream: coreutils/tests/factor/factor.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_factor(args, cwd)
        bench = run_bench_factor(args, cwd)
        assert_same_result(ref, bench)


def test_leading_plus_and_spaces_match_coreutils() -> None:
    # upstream: coreutils/tests/factor/factor.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        args = ["  +7", "0009"]
        ref = run_system_factor(args, cwd)
        bench = run_bench_factor(args, cwd)
        assert_same_result(ref, bench)


def test_stdin_tokenization_matches_coreutils() -> None:
    # upstream: coreutils/tests/factor/factor.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        stdin_payload = b"9\t+7\n0008 1\n"
        ref = run_system_factor([], cwd, input_data=stdin_payload)
        bench = run_bench_factor([], cwd, input_data=stdin_payload)
        assert_same_result(ref, bench)


def test_invalid_token_continues_matches_coreutils() -> None:
    # upstream: coreutils/tests/factor/factor.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        args = ["9", "a", "7"]
        ref = run_system_factor(args, cwd)
        bench = run_bench_factor(args, cwd)
        assert_same_result(ref, bench)


def test_invalid_token_diagnostic_quoting_matches_coreutils() -> None:
    # upstream: coreutils/tests/factor/factor.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        args = [r"a\b", "a'b"]
        ref = run_system_factor(args, cwd)
        bench = run_bench_factor(args, cwd)
        assert_same_result(ref, bench)


def test_invalid_stdin_byte_diagnostic_quoting_matches_coreutils() -> None:
    # upstream: coreutils/tests/factor/factor.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        stdin_payload = b"@\\@\n@\xe5@\n@\r@\n@\f@\na\x00ignored\n \x00ignored\na\x00b c"
        ref = run_system_factor([], cwd, input_data=stdin_payload)
        bench = run_bench_factor([], cwd, input_data=stdin_payload)
        assert_same_result(ref, bench)


def test_exponent_format_matches_coreutils() -> None:
    # upstream: coreutils/tests/factor/factor.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        args = ["-h", "3000"]
        ref = run_system_factor(args, cwd)
        bench = run_bench_factor(args, cwd)
        assert_same_result(ref, bench)


# Informational modes match GNU output byte for byte.
@pytest.mark.parametrize("args", (["--help"], ["--version"]))
def test_help_and_version_exit_successfully(args: list[str]) -> None:
    # upstream: coreutils/tests/help/help-version.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_factor(args, cwd)
        bench = run_bench_factor(args, cwd)
        assert_result_matches_reference(ref, bench)


@pytest.mark.parametrize("args", [["--bogus"], ["-x"]], ids=["unknown-long", "unknown-short"])
def test_invalid_option_matches_coreutils(args: list[str]) -> None:
    # upstream: coreutils/tests/misc/invalid-opt.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_factor(args, cwd)
        bench = run_bench_factor(args, cwd)
        assert_same_result(ref, bench)


def test_deferred_factor_regressions_placeholder() -> None:
    # Not ported yet: these rely on concurrent pipelines and the very expensive
    # generated checksum template flow, neither of which fits the current
    # single-command parity harness.
    # upstream: coreutils/tests/factor/factor-parallel.sh
    # upstream: coreutils/tests/factor/run.sh
    pytest.skip("requires concurrent pipeline fixtures and expensive-range gating")


@pytest.mark.dafny_verify
@pytest.mark.parametrize("target", FACTOR_VERIFY_TARGETS, ids=lambda path: path.name)
def test_factor_verified_surface_targets(target: Path) -> None:
    # upstream: none - Verifies the Dafny proof surface rather than an upstream runtime script.
    verify_factor_module(target)


# Argument diagnostics encode Unicode to UTF-8 before C-locale escaping.
@pytest.mark.parametrize("token", ["é", "x'y"])
def test_escape_audit_argv_token(token: str) -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_factor([token], cwd)
        bench = run_bench_factor([token], cwd)
        assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


# Standard-input diagnostics preserve raw non-UTF-8 bytes.
def test_escape_audit_stdin_raw_byte() -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_factor([], cwd, input_data=b"x\xe5\n")
        bench = run_bench_factor([], cwd, input_data=b"x\xe5\n")
        assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


# Invalid argv diagnostics retain spaces from the original operand.
@pytest.mark.parametrize("token", [" mtkv/8plebsdfmt", "x "])
def test_escape_audit_invalid_argv_whitespace(token: str) -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_factor([token], cwd)
        bench = run_bench_factor([token], cwd)
        assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


# Only spaces and one "+" may come before the digits, and nothing may follow them.
@pytest.mark.parametrize(
    "args",
    [
        ["3 "],
        ["3\t"],
        ["\t3"],
        ["3\n"],
        [" +3", "++3", "+ 3", "3+", "+", " ", ""],
        ["-h", "0", "1", "2", "8", "360"],
        ["--", "-5"],
    ],
)
def test_operand_syntax_matches_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: coreutils/tests/factor/factor.pl
    assert_same_result(run_system_factor(args, tmp_path), run_bench_factor(args, tmp_path))


# From 2^128 on the GMP library reads the number: it skips white space and reads 0 if it finds
# another character.
@pytest.mark.parametrize(
    "tail",
    ["", " ", "x", " 0", "\v\f\r0", "-", "\t\n"],
    ids=["plain", "space", "letter", "space-zero", "controls", "dash", "blanks"],
)
def test_huge_number_matches_coreutils(tmp_path: Path, tail: str) -> None:
    # upstream: coreutils/tests/factor/factor.pl
    for args in (
        ["340282366920938463463374607431768211456" + tail],
        ["-h", " +340282366920938463463374607431768211456" + tail],
    ):
        assert_same_result(run_system_factor(args, tmp_path), run_bench_factor(args, tmp_path))


# A word of standard input ends at a newline, tab or space, and GNU reads it up to its first NUL.
@pytest.mark.parametrize(
    "data",
    [
        b"",
        b" \t\n\n",
        b"12\r\n13\v14\f\n",
        b"5\x00x 7\x00 \x00 8\n",
        b"\x00\x00 \x00",
        b"340282366920938463463374607431768211456\r\n340282366920938463463374607431768211456\x00q\n",
        b"6 " * 3000,
    ],
    ids=["empty", "blank", "controls", "nul", "only-nul", "huge", "long"],
)
def test_stdin_words_match_coreutils(tmp_path: Path, data: bytes) -> None:
    # upstream: coreutils/tests/factor/factor.pl
    assert_same_result(
        run_system_factor([], tmp_path, input_data=data),
        run_bench_factor([], tmp_path, input_data=data),
    )


# Option errors name the bad character or option, and --help or --version before an error wins.
@pytest.mark.parametrize(
    "args",
    [
        ["-hx", "5"],
        ["--exponents=1"],
        ["--help=3"],
        ["--help", "-x"],
        ["-x", "--help"],
        ["--version", "--bogus"],
        ["--hel"],
        ["---debug", "--help"],
        ["---debug", "-x"],
    ],
)
def test_option_reading_matches_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: coreutils/tests/misc/usage_vs_getopt.sh
    assert_same_result(run_system_factor(args, tmp_path), run_bench_factor(args, tmp_path))


@pytest.mark.parametrize("args", [["---debug", "5"], ["5", "---deb"]])
def test_left_out_option_is_reported_as_unsupported(tmp_path: Path, args: list[str]) -> None:
    # upstream: none - Documents the option that the benchmark leaves out.
    expected = b"factor: option '---debug' is not supported by this benchmark\n"
    assert run_bench_factor(args, tmp_path) == (b"", expected, 1)


@pytest.mark.parametrize(
    "args", [["12"], ["12", "a"], ["a", "12"], ["a"], ["--help"], ["--version"]]
)
@pytest.mark.parametrize("failure", [StdoutFailure.FULL, StdoutFailure.CLOSED])
def test_failed_stdout_matches_coreutils(
    tmp_path: Path, args: list[str], failure: StdoutFailure
) -> None:
    # upstream: coreutils/tests/misc/write-errors.sh
    assert_failing_stdout_matches_reference(
        COREUTILS_FACTOR, BENCH_FACTOR_DLL, "factor", args, tmp_path, failure
    )


# Standard input that is closed or a directory cannot be read.
@pytest.mark.parametrize("source", ["closed", "directory"])
def test_unreadable_stdin_matches_coreutils(tmp_path: Path, source: str) -> None:
    # upstream: coreutils/tests/misc/read-errors.sh
    directory = os.open(tmp_path, os.O_RDONLY)
    try:
        options: dict = {
            "cwd": tmp_path,
            "env": parity_env(),
            "stdin": directory,
            "stdout": subprocess.PIPE,
            "stderr": subprocess.PIPE,
            "check": False,
            "timeout": BENCH_COMMAND_TIMEOUT_SEC,
            "preexec_fn": partial(os.close, 0) if source == "closed" else None,
        }
        ref = subprocess.run(["factor"], executable=str(COREUTILS_FACTOR), **options)
        bench = run_candidate(BENCH_FACTOR_DLL, [], **options)
    finally:
        os.close(directory)
    assert (bench.stdout, bench.stderr, bench.returncode) == (
        ref.stdout,
        ref.stderr,
        ref.returncode,
    )
