"""Check printenv environment-output parity against GNU coreutils and verify proof surface."""

import ctypes
import fcntl
import os
import re
import subprocess
import tempfile
from collections.abc import Callable
from pathlib import Path

import pytest

from tools.execution import run_candidate
from tools.test_support import (
    BENCH_COMMAND_TIMEOUT_SEC,
    assert_result_matches_reference,
    bench_dll_path,
    build_bench_utility,
    build_coreutils_utility,
    coreutils_binary_path,
    evaluation_target_root,
    latest_bench_utility_source_mtime,
    run_bench_utility,
    run_coreutils_utility,
    run_dafny_verify,
)

ROOT = evaluation_target_root(Path(__file__).resolve().parents[3])

BENCH_PRINTENV_DLL = bench_dll_path(ROOT, ROOT / "_build" / "bench" / "printenv_bench.dll")
COREUTILS_PRINTENV = coreutils_binary_path(
    ROOT,
    ROOT / "_build" / "coreutils" / "src" / "printenv",
)
PRINTENV_VERIFY_TARGETS = [
    ROOT / "bench" / "utils" / "printenv" / "Impl/PrintenvCore.dfy",
    ROOT / "bench" / "utils" / "printenv" / "Proof/PrintenvProof.dfy",
    ROOT / "bench" / "utils" / "printenv" / "Impl/Printenv.dfy",
]


@pytest.fixture(scope="session", autouse=True)
def build_printenv_once(request: pytest.FixtureRequest) -> None:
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
            not BENCH_PRINTENV_DLL.exists()
            or latest_bench_utility_source_mtime(ROOT, "printenv")
            > BENCH_PRINTENV_DLL.stat().st_mtime
        ):
            build_bench_utility(ROOT, "printenv")
        if not COREUTILS_PRINTENV.exists():
            build_coreutils_utility(ROOT, "printenv")
        fcntl.flock(lock_file, fcntl.LOCK_UN)


def printenv_env() -> dict[str, str]:
    env = {
        "ALPHA": "one",
        "BETA": "two words",
        "EMPTY": "",
        "-DASH": "dash-value",
        "LC_ALL": "C",
        "LANG": "C",
        "TERM": "dumb",
        "NO_COLOR": "1",
        "CLICOLOR_FORCE": "0",
        "FORCE_COLOR": "0",
        "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
        "HOME": os.environ.get("HOME", "/tmp"),
        "DOTNET_ROOT": os.environ.get("DOTNET_ROOT", "/usr/share/dotnet"),
    }
    return env


def run_bench_printenv(args: list[str], cwd: Path) -> tuple[bytes, bytes, int]:
    return run_bench_utility(BENCH_PRINTENV_DLL, args, cwd, env=printenv_env())


def run_system_printenv(args: list[str], cwd: Path) -> tuple[bytes, bytes, int]:
    return run_coreutils_utility(
        COREUTILS_PRINTENV,
        "printenv",
        args,
        cwd,
        env=printenv_env(),
    )


def normalize_stderr(stderr: bytes) -> bytes:
    text = stderr.decode("utf-8")
    text = text.replace("‘", "'").replace("’", "'")
    text = re.sub(
        r"Try '.*printenv --help' for more information\.\n",
        "Try 'printenv --help' for more information.\n",
        text,
    )
    return text.encode("utf-8")


def assert_printenv_parity(args: list[str]) -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_printenv(args, cwd)
        bench = run_bench_printenv(args, cwd)
        assert_result_matches_reference(ref, bench, stderr_normalizer=normalize_stderr)


def environment_block(entries: list[bytes]) -> Callable[[], None]:
    """Make the next exec of the child pass `entries` as they are, also a name set twice."""
    block = (ctypes.c_char_p * (len(entries) + 1))(*entries, None)
    environ = ctypes.c_void_p.in_dll(ctypes.CDLL(None), "environ")

    def install() -> None:
        environ.value = ctypes.addressof(block)

    return install


def test_lists_environment_as_name_value_records() -> None:
    # upstream: coreutils/tests/misc/printenv.sh
    assert_printenv_parity([])


def test_null_option_lists_environment_as_nul_records() -> None:
    # upstream: coreutils/tests/env/env-null.sh
    assert_printenv_parity(["-0"])
    assert_printenv_parity(["--null"])


# The listing keeps the order of the environment block, and a name that is set twice has two values.
@pytest.mark.parametrize("args", [[], ["B"], ["-0", "A", "B"], ["", "A"], ["A=1"], ["C", "B"]])
def test_environment_block_order_and_repeated_names(args: list[str]) -> None:
    # upstream: coreutils/tests/misc/printenv.sh
    own = [f"{name}={value}".encode() for name, value in printenv_env().items()]
    block = [b"B=1", b"A=2", b"B=3", b"=nameless", b"PLAIN", *own, b"A=4"]
    options: dict = {
        "stdout": subprocess.PIPE,
        "stderr": subprocess.PIPE,
        "check": False,
        "timeout": BENCH_COMMAND_TIMEOUT_SEC,
        "preexec_fn": environment_block(block),
    }
    ref = subprocess.run(["printenv", *args], executable=str(COREUTILS_PRINTENV), **options)
    bench = run_candidate(BENCH_PRINTENV_DLL, args, cwd=ROOT, **options)
    assert (bench.stdout, bench.stderr, bench.returncode) == (
        ref.stdout,
        ref.stderr,
        ref.returncode,
    )


@pytest.mark.parametrize(
    "args",
    [
        ["ALPHA"],
        ["ALPHA", "EMPTY", "BETA"],
        ["ALPHA", "MISSING", "BETA"],
        ["ALPHA", "--help"],
        ["--", "-DASH"],
        ["-0", "ALPHA", "EMPTY", "MISSING", "BETA"],
        ["--null", "ALPHA", "EMPTY"],
    ],
)
def test_named_variables_are_printed_in_operand_order(args: list[str]) -> None:
    # upstream: coreutils/tests/misc/printenv.sh
    assert_printenv_parity(args)


# Environment values are raw UTF-8 bytes on stdout, including multibyte code points.
@pytest.mark.parametrize("args", [["UNICODE"], ["-0", "UNICODE"]])
def test_unicode_environment_value_matches_coreutils(args: list[str]) -> None:
    # upstream: coreutils/tests/misc/printenv.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        env = printenv_env()
        env["UNICODE"] = "é☃"
        ref = run_coreutils_utility(COREUTILS_PRINTENV, "printenv", args, cwd, env=env)
        bench = run_bench_utility(BENCH_PRINTENV_DLL, args, cwd, env=env)
        assert_result_matches_reference(ref, bench)


# Listing all environment records preserves UTF-8 values without re-quoting them.
def test_unicode_environment_listing_matches_coreutils() -> None:
    # upstream: coreutils/tests/misc/printenv.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        env = printenv_env()
        env["UNICODE"] = "é☃"
        ref = run_coreutils_utility(COREUTILS_PRINTENV, "printenv", [], cwd, env=env)
        bench = run_bench_utility(BENCH_PRINTENV_DLL, [], cwd, env=env)
        assert_result_matches_reference(ref, bench)


# GNU prints the bytes of a value. A value that is not UTF-8 has no string in the model, so the utility refuses an
# environment that holds one, also when no operand names it, instead of printing another value.
@pytest.mark.parametrize("args", [["BAD"], [], ["ALPHA"]])
def test_environment_value_that_is_not_utf8_is_refused(args: list[str]) -> None:
    # upstream: none - The adapter refuses an environment value that the .NET runtime would replace.
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        env = printenv_env()
        env["BAD"] = os.fsdecode(b"a\xffb")
        ref = run_coreutils_utility(COREUTILS_PRINTENV, "printenv", args, cwd, env=env)
        assert ref[2] == 0
        assert run_bench_utility(BENCH_PRINTENV_DLL, args, cwd, env=env) == (
            b"",
            b"printenv: an environment variable that is not valid UTF-8 is not supported by this"
            b" benchmark\n",
            2,
        )


# U+FFFD itself is text in a value, and an operand that is not UTF-8 is refused.
def test_replacement_character_and_raw_operand() -> None:
    # upstream: none - Separates the replacement character from bytes that the runtime would replace.
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        env = printenv_env()
        env["MARK"] = "a\ufffdb"
        ref = run_coreutils_utility(COREUTILS_PRINTENV, "printenv", ["MARK"], cwd, env=env)
        bench = run_bench_utility(BENCH_PRINTENV_DLL, ["MARK"], cwd, env=env)
        assert_result_matches_reference(ref, bench)
        assert run_bench_printenv([os.fsdecode(b"\xff")], cwd) == (
            b"",
            b"printenv: an argument that is not valid UTF-8 is not supported by this benchmark\n",
            2,
        )
        assert run_system_printenv([os.fsdecode(b"\xff")], cwd) == (b"", b"", 1)


# Informational modes match GNU output byte for byte.
@pytest.mark.parametrize("args", (["--help"], ["--version"], ["--help", "ALPHA"]))
def test_help_and_version_exit_successfully(args: list[str]) -> None:
    # upstream: coreutils/tests/help/help-version.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_printenv(args, cwd)
        bench = run_bench_printenv(args, cwd)
        assert_result_matches_reference(ref, bench)


# Usage errors match getopt_long byte for byte; the first option that ends the run wins.
@pytest.mark.parametrize(
    "args",
    [
        ["--bogus"],
        ["--bogus=1"],
        ["-/"],
        ["-x"],
        ["-0x", "ALPHA"],
        ["-0é"],
        ["--nul=1"],
        ["--=1"],
        ["--n", "ALPHA"],
        ["-x", "--help"],
        ["--version", "-x"],
        ["-i"],
        ["-0u", "ALPHA"],
        ["-u"],
    ],
)
def test_option_errors_match_coreutils(args: list[str]) -> None:
    # upstream: coreutils/tests/misc/invalid-opt.pl
    # upstream: coreutils/tests/misc/usage_vs_getopt.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_result_matches_reference(
            run_system_printenv(args, cwd),
            run_bench_printenv(args, cwd),
            ignore_stderr_when_exit_nonzero=False,
        )


@pytest.mark.dafny_verify
@pytest.mark.parametrize("target", PRINTENV_VERIFY_TARGETS)
def test_printenv_verified_surface_targets(target: Path) -> None:
    # upstream: none - Verifies the Dafny proof surface rather than an upstream runtime script.
    run_dafny_verify(target)
