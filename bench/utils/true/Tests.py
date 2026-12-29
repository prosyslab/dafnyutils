"""Check true exit parity against GNU coreutils and verify its Dafny proof surface."""

import fcntl
import os
import subprocess
import tempfile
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

BENCH_TRUE_DLL = bench_dll_path(ROOT, ROOT / "_build" / "bench" / "true_bench.dll")
COREUTILS_TRUE = coreutils_binary_path(ROOT, ROOT / "_build" / "coreutils" / "src" / "true")
TRUE_VERIFY_TARGETS = [
    ROOT / "bench" / "utils" / "true" / "Impl/TrueCore.dfy",
    ROOT / "bench" / "utils" / "true" / "Proof/TrueProof.dfy",
    ROOT / "bench" / "utils" / "true" / "Impl/True.dfy",
]


def build_bench_true() -> None:
    build_bench_utility(ROOT, "true")


def build_coreutils_true() -> None:
    build_coreutils_utility(ROOT, "true")


def latest_bench_true_source_mtime() -> float:
    sources = [
        ROOT / "bench" / "core" / "IO.dfy",
        ROOT / "bench" / "core" / "IOExtern.cs",
    ]
    sources.extend((ROOT / "bench" / "core").glob("*.dfy"))
    sources.extend((ROOT / "bench" / "utils" / "true").rglob("*.dfy"))
    newest = 0.0
    for source in sources:
        try:
            newest = max(newest, source.stat().st_mtime)
        except FileNotFoundError:
            continue
    return newest


@pytest.fixture(scope="session", autouse=True)
def build_true_once(request: pytest.FixtureRequest) -> None:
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
            not BENCH_TRUE_DLL.exists()
            or latest_bench_true_source_mtime() > BENCH_TRUE_DLL.stat().st_mtime
        ):
            build_bench_true()
        if not COREUTILS_TRUE.exists():
            build_coreutils_true()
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


def run_bench_true(args: list[str], cwd: Path) -> tuple[bytes, bytes, int]:
    completed = run_candidate(
        BENCH_TRUE_DLL,
        args,
        cwd=cwd,
        check=False,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=False,
        env=parity_env(),
        timeout=BENCH_COMMAND_TIMEOUT_SEC,
    )
    return completed.stdout, completed.stderr, completed.returncode


def run_system_true(args: list[str], cwd: Path) -> tuple[bytes, bytes, int]:
    completed = subprocess.run(
        ["true", *args],
        executable=str(COREUTILS_TRUE),
        cwd=cwd,
        check=False,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=False,
        env=parity_env(),
        timeout=BENCH_COMMAND_TIMEOUT_SEC,
    )
    return completed.stdout, completed.stderr, completed.returncode


def verify_true_module(target: Path) -> None:
    run_dafny_verify(target)


def assert_same_result(
    ref_result: tuple[bytes, bytes, int],
    bench_result: tuple[bytes, bytes, int],
) -> None:
    assert_result_matches_reference(ref_result, bench_result)


def test_run_mode_matches_coreutils() -> None:
    # upstream: coreutils/tests/misc/false-status.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_true([], cwd)
        bench = run_bench_true([], cwd)
        assert_same_result(ref, bench)


def test_help_and_version_exit_successfully() -> None:
    # upstream: coreutils/tests/misc/false-status.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        for args in (
            ["--help"],
            ["--version"],
            ["foo", "--help"],
            ["--help", "foo"],
            ["--help", "--version"],
        ):
            ref = run_system_true(args, cwd)
            bench = run_bench_true(args, cwd)
            assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


def test_ignored_operands_match_coreutils() -> None:
    # upstream: coreutils/tests/misc/false-status.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        args = ["alpha", "beta"]
        ref = run_system_true(args, cwd)
        bench = run_bench_true(args, cwd)
        assert_same_result(ref, bench)


def test_option_like_operand_is_ignored_matches_coreutils() -> None:
    # upstream: coreutils/tests/misc/invalid-opt.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        args = ["-/"]
        ref = run_system_true(args, cwd)
        bench = run_bench_true(args, cwd)
        assert_same_result(ref, bench)


# A trailing option separator remains a second user argument, so special output is suppressed.
@pytest.mark.parametrize("args", [["--help", "--"], ["--version", "--"]])
def test_raw_argument_count_with_trailing_separator_matches_coreutils(
    args: list[str],
) -> None:
    # upstream: coreutils/tests/misc/false-status.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_true(args, cwd)
        bench = run_bench_true(args, cwd)
        assert_same_result(ref, bench)


# Only a whole --help or --version is recognized. Abbreviations and option syntax are ignored.
@pytest.mark.parametrize(
    "args",
    [
        ["--hel"],
        ["--vers"],
        ["-n"],
        ["--"],
        ["--", "--help"],
        ["--help=x"],
        [""],
        ["--help", "--help"],
        # Arguments that are not UTF-8: these two programs never look at their text.
        pytest.param(["\udcff"], id="not-utf8"),
        pytest.param(["--help", "\udcff"], id="help-not-utf8"),
    ],
)
def test_other_arguments_match_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: coreutils/tests/misc/false-status.sh
    assert_result_matches_reference(
        run_system_true(args, tmp_path),
        run_bench_true(args, tmp_path),
        ignore_stderr_when_exit_nonzero=False,
    )


# Information that cannot be written ends in a write error with its reason. Nothing else is written.
@pytest.mark.parametrize("failure", StdoutFailure)
@pytest.mark.parametrize("args", [["--help"], ["--version"], ["--help", "x"], []])
def test_failing_stdout_matches_coreutils(
    tmp_path: Path, failure: StdoutFailure, args: list[str]
) -> None:
    # upstream: coreutils/tests/help/help-version.sh
    # upstream: coreutils/tests/misc/io-errors.sh
    assert_failing_stdout_matches_reference(
        COREUTILS_TRUE, BENCH_TRUE_DLL, "true", args, tmp_path, failure
    )


@pytest.mark.dafny_verify
@pytest.mark.parametrize("target", TRUE_VERIFY_TARGETS)
def test_true_verify_targets(target: Path) -> None:
    # upstream: none - Verifies the Dafny proof surface rather than an upstream runtime script.
    verify_true_module(target)
