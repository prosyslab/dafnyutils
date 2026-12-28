"""Check wc count-format parity against GNU coreutils and verify proof surface."""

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
    latest_bench_utility_source_mtime,
    parity_env,
    run_bench_utility,
    run_coreutils_utility,
    run_dafny_verify,
)

ROOT = evaluation_target_root(Path(__file__).resolve().parents[3])

BENCH_WC_DLL = bench_dll_path(ROOT, ROOT / "_build" / "bench" / "wc_bench.dll")
COREUTILS_WC = coreutils_binary_path(ROOT, ROOT / "_build" / "coreutils" / "src" / "wc")
WC_VERIFY_TARGETS = [
    ROOT / "bench" / "utils" / "wc" / "Impl/WcCore.dfy",
    ROOT / "bench" / "utils" / "wc" / "Proof/WcProof.dfy",
    ROOT / "bench" / "utils" / "wc" / "Impl/Wc.dfy",
]


@pytest.fixture(scope="session", autouse=True)
def build_wc_once(request: pytest.FixtureRequest) -> None:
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
            not BENCH_WC_DLL.exists()
            or latest_bench_utility_source_mtime(ROOT, "wc") > BENCH_WC_DLL.stat().st_mtime
        ):
            build_bench_utility(ROOT, "wc")
        if not COREUTILS_WC.exists():
            build_coreutils_utility(ROOT, "wc")
        fcntl.flock(lock_file, fcntl.LOCK_UN)


def run_bench_wc(
    args: list[str],
    cwd: Path,
    *,
    input_data: bytes = b"",
) -> tuple[bytes, bytes, int]:
    return run_bench_utility(BENCH_WC_DLL, args, cwd, input_data=input_data)


def run_system_wc(
    args: list[str],
    cwd: Path,
    *,
    input_data: bytes = b"",
) -> tuple[bytes, bytes, int]:
    return run_coreutils_utility(COREUTILS_WC, "wc", args, cwd, input_data=input_data)


def assert_wc_parity(args: list[str], cwd: Path, *, input_data: bytes = b"") -> None:
    ref = run_system_wc(args, cwd, input_data=input_data)
    bench = run_bench_wc(args, cwd, input_data=input_data)
    assert_result_matches_reference(ref, bench)


def test_stdin_default_counts_match_coreutils_pipe_format() -> None:
    # upstream: coreutils/tests/wc/wc.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_wc_parity([], cwd, input_data=b"stdin words\n")


def test_single_file_default_counts_match_coreutils() -> None:
    # upstream: coreutils/tests/wc/wc.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        _ = (cwd / "input.txt").write_bytes(b"a b\ncd")

        assert_wc_parity(["input.txt"], cwd)


def test_multiple_files_print_total_match_coreutils() -> None:
    # upstream: coreutils/tests/wc/wc.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        _ = (cwd / "first.txt").write_bytes(b"alpha beta\n")
        _ = (cwd / "second.txt").write_bytes(b"x\n\ny z\n")

        assert_wc_parity(["first.txt", "second.txt"], cwd)


@pytest.mark.parametrize(
    "args",
    [
        ["-l", "input.txt"],
        ["-w", "input.txt"],
        ["-c", "input.txt"],
        ["-m", "input.txt"],
        ["-lw", "input.txt"],
        ["--lines", "--words", "--bytes", "input.txt"],
    ],
)
def test_selected_count_options_match_coreutils(args: list[str]) -> None:
    # upstream: coreutils/tests/wc/wc.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        _ = (cwd / "input.txt").write_bytes(b"one two\nthree\n")

        assert_wc_parity(args, cwd)


def test_dash_operands_consume_stdin_once_match_coreutils() -> None:
    # upstream: coreutils/tests/wc/wc.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_wc_parity(["-", "-"], cwd, input_data=b"only once\n")


def test_file_and_stdin_operand_total_match_coreutils() -> None:
    # upstream: coreutils/tests/wc/wc.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        _ = (cwd / "tail.txt").write_bytes(b"tail\n")

        assert_wc_parity(["-lwm", "-", "tail.txt"], cwd, input_data=b"head\nline\n")


def test_missing_file_still_reports_total_for_multiple_operands() -> None:
    # upstream: coreutils/tests/wc/wc.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        _ = (cwd / "input.txt").write_bytes(b"ok\n")

        assert_wc_parity(["missing.txt", "input.txt"], cwd)


def test_single_count_with_stdin_and_missing_operand_uses_coreutils_width() -> None:
    # upstream: coreutils/tests/wc/wc.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)

        assert_wc_parity(["-w", "-", "missing.txt"], cwd, input_data=b"\x00\x01")


def test_missing_file_with_space_operand_quotes_diagnostic_matches_coreutils() -> None:
    # upstream: coreutils/tests/wc/wc.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        args = ["a b"]
        ref = run_system_wc(args, cwd)
        bench = run_bench_wc(args, cwd)
        assert_result_matches_reference(
            ref,
            bench,
            ignore_stderr_when_exit_nonzero=False,
        )


def test_max_line_length_tabs_match_coreutils() -> None:
    # upstream: coreutils/tests/wc/wc.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        _ = (cwd / "input.txt").write_bytes(b"a\tb\n123456789\n")

        assert_wc_parity(["-L", "input.txt"], cwd)


def test_max_line_length_ignores_nonprinting_bytes_match_coreutils() -> None:
    # upstream: coreutils/tests/wc/wc.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        _ = (cwd / "input.bin").write_bytes(b"?\x00\x00")

        assert_wc_parity(["-L", "input.bin"], cwd)


def test_binary_word_classification_matches_coreutils() -> None:
    # upstream: coreutils/tests/wc/wc.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        payload = bytes(list(range(57, 256)) + list(range(0, 154)))[:353]
        _ = (cwd / "input.bin").write_bytes(payload)

        assert_wc_parity(["input.bin"], cwd)


def test_help_and_version_exit_successfully() -> None:
    # upstream: coreutils/tests/help/help-version.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        for args in (["--help"], ["--version"]):
            ref = run_system_wc(args, cwd)
            bench = run_bench_wc(args, cwd)
            assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


def test_deferred_wc_regressions_placeholder() -> None:
    # Not ported yet: these depend on unimplemented `--files0-from` parsing,
    # locale-sensitive word boundaries, concurrent output atomicity, procfs
    # behavior, hardware-specific debug paths, or unsupported `--total=` modes.
    # upstream: coreutils/tests/wc/wc-files0.sh
    # upstream: coreutils/tests/wc/wc-files0-from.pl
    # upstream: coreutils/tests/wc/wc-cpu.sh
    # upstream: coreutils/tests/wc/wc-nbsp.sh
    # upstream: coreutils/tests/wc/wc-parallel.sh
    # upstream: coreutils/tests/wc/wc-proc.sh
    # upstream: coreutils/tests/wc/wc-total.sh
    pytest.skip("requires unimplemented wc options or platform-specific fixtures")


@pytest.mark.dafny_verify
@pytest.mark.parametrize("target", WC_VERIFY_TARGETS)
def test_wc_verified_surface_targets(target: Path) -> None:
    # upstream: none - Verifies the Dafny proof surface rather than an upstream runtime script.
    run_dafny_verify(target)


# Missing filenames use GNU's conditional shell quoting in diagnostics.
@pytest.mark.parametrize("path", ["a'b", "a\tb", "é", "a\\b"])
def test_missing_path_diagnostic_escaping_matches_coreutils(path: str) -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_wc([path], cwd)
        bench = run_bench_wc([path], cwd)
        assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


# Successful counts escape newline filenames and encode Unicode filename bytes.
@pytest.mark.parametrize("name", ["a\nb", "é"])
def test_count_filename_escaping_matches_coreutils(name: str) -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        (cwd / name).write_bytes(b"x\n")
        ref = run_system_wc([name], cwd)
        bench = run_bench_wc([name], cwd)
        assert_result_matches_reference(ref, bench)


def write_width_inputs(cwd: Path) -> None:
    (cwd / "a").write_bytes(b"ab cd\n")
    (cwd / "tt").write_bytes(b"\t\t")
    (cwd / "big").write_bytes(bytes(1234))
    (cwd / "big").chmod(0)
    (cwd / "p").mkdir(mode=0)


# The number width comes from the kind and the size of the inputs, not from the counts.
@pytest.mark.parametrize(
    "args",
    [
        ["-cL", "tt"],
        ["-L", "a", "tt"],
        ["a", "big"],
        ["a", "p"],
        ["/dev/null", "a"],
        ["-c", "/dev/null"],
        ["missing", "a"],
        [".", "a"],
        ["", "a"],
        ["", ""],
    ],
)
def test_number_width_matches_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: coreutils/tests/wc/wc.pl
    write_width_inputs(tmp_path)
    assert_result_matches_reference(
        run_system_wc(args, tmp_path),
        run_bench_wc(args, tmp_path),
        ignore_stderr_when_exit_nonzero=False,
    )


def run_both(args: list[str], cwd: Path, *, env: dict[str, str] | None = None, **options) -> None:
    options = {
        "cwd": cwd,
        "env": parity_env() | (env or {}),
        "stdout": subprocess.PIPE,
        "stderr": subprocess.PIPE,
        "check": False,
        "timeout": BENCH_COMMAND_TIMEOUT_SEC,
        **options,
    }
    expected = subprocess.run(["wc", *args], executable=str(COREUTILS_WC), **options)
    actual = run_candidate(BENCH_WC_DLL, args, **options)
    assert (actual.stdout, actual.stderr, actual.returncode) == (
        expected.stdout,
        expected.stderr,
        expected.returncode,
    )


# A redirected file on standard input sets the width by its size.
@pytest.mark.parametrize("args", [[], ["-cL"], ["-"], ["-", "a"], ["-c", "-", "-"]])
def test_redirected_stdin_width_matches_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: coreutils/tests/wc/wc.pl
    (tmp_path / "a").write_bytes(b"ab cd\n")
    for side in (str(COREUTILS_WC), None):
        with (tmp_path / "a").open("rb") as stdin:
            options = {
                "cwd": tmp_path,
                "env": parity_env(),
                "stdin": stdin,
                "stdout": subprocess.PIPE,
                "stderr": subprocess.PIPE,
                "check": False,
                "timeout": BENCH_COMMAND_TIMEOUT_SEC,
            }
            if side:
                expected = subprocess.run(["wc", *args], executable=side, **options)
            else:
                actual = run_candidate(BENCH_WC_DLL, args, **options)
    assert (actual.stdout, actual.stderr, actual.returncode) == (
        expected.stdout,
        expected.stderr,
        expected.returncode,
    )


# A non-breaking space separates words unless POSIXLY_CORRECT is set.
@pytest.mark.parametrize("variables", [{}, {"POSIXLY_CORRECT": "1"}, {"POSIXLY_CORRECT": ""}])
def test_non_breaking_space_matches_coreutils(tmp_path: Path, variables: dict[str, str]) -> None:
    # upstream: coreutils/tests/wc/wc-nbsp.sh
    run_both(["-w"], tmp_path, env=variables, input=b"a\xa0b \xa0 c\x0bd\n")


# Closing a standard input that was never open fails after the total line.
@pytest.mark.parametrize("args", [[], ["-"], ["-", "-"], ["a", "-"], ["-", "a"], ["a"]])
def test_closed_stdin_matches_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: coreutils/tests/misc/write-errors.sh
    (tmp_path / "a").write_bytes(b"ab cd\n")
    run_both(args, tmp_path, stdin=subprocess.DEVNULL, preexec_fn=partial(os.close, 0))


# The run ends at the first line of counts that cannot be written; --help is reported without a reason.
@pytest.mark.parametrize(
    "args",
    [
        ["--help"],
        ["--version"],
        ["a"],
        ["missing", "a"],
        ["a", "missing"],
        ["empty", "missing", "a"],
        ["missing"],
        ["", "a"],
    ],
)
def test_full_stdout_matches_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: coreutils/tests/misc/write-errors.sh
    (tmp_path / "a").write_bytes(b"ab cd\n")
    (tmp_path / "empty").write_bytes(b"")
    assert_failing_stdout_matches_reference(
        COREUTILS_WC, BENCH_WC_DLL, "wc", args, tmp_path, StdoutFailure.FULL
    )


# Option errors name the option as GNU does.
@pytest.mark.parametrize(
    "args",
    [["--l"], ["--lines=3"], ["--li", "--bogus"], ["-x"], ["--help", "--bogus"], ["--total"]],
)
def test_option_errors_match_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: coreutils/tests/misc/usage_vs_getopt.sh
    assert_result_matches_reference(
        run_system_wc(args, tmp_path),
        run_bench_wc(args, tmp_path),
        ignore_stderr_when_exit_nonzero=False,
    )
