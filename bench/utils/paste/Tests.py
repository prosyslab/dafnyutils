"""Check paste parallel/serial line merging parity and verify proof surface."""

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

BENCH_PASTE_DLL = bench_dll_path(ROOT, ROOT / "_build" / "bench" / "paste_bench.dll")
COREUTILS_PASTE = coreutils_binary_path(ROOT, ROOT / "_build" / "coreutils" / "src" / "paste")
PASTE_VERIFY_TARGETS = [
    ROOT / "bench" / "utils" / "paste" / "Spec/PasteSchema.dfy",
    ROOT / "bench" / "utils" / "paste" / "Impl/PasteCore.dfy",
    ROOT / "bench" / "utils" / "paste" / "Spec/PasteSpec.dfy",
    ROOT / "bench" / "utils" / "paste" / "Proof/PasteProof.dfy",
    ROOT / "bench" / "utils" / "paste" / "Impl/Paste.dfy",
]


@pytest.fixture(scope="session", autouse=True)
def build_paste_once(request: pytest.FixtureRequest) -> None:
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
            not BENCH_PASTE_DLL.exists()
            or latest_bench_utility_source_mtime(ROOT, "paste") > BENCH_PASTE_DLL.stat().st_mtime
        ):
            build_bench_utility(ROOT, "paste")
        if not COREUTILS_PASTE.exists():
            build_coreutils_utility(ROOT, "paste")
        fcntl.flock(lock_file, fcntl.LOCK_UN)


def run_bench_paste(
    args: list[str],
    cwd: Path,
    *,
    input_data: bytes = b"",
) -> tuple[bytes, bytes, int]:
    return run_bench_utility(BENCH_PASTE_DLL, args, cwd, input_data=input_data)


def run_system_paste(
    args: list[str],
    cwd: Path,
    *,
    input_data: bytes = b"",
) -> tuple[bytes, bytes, int]:
    return run_coreutils_utility(COREUTILS_PASTE, "paste", args, cwd, input_data=input_data)


def assert_paste_parity(args: list[str], cwd: Path, *, input_data: bytes = b"") -> None:
    ref = run_system_paste(args, cwd, input_data=input_data)
    bench = run_bench_paste(args, cwd, input_data=input_data)
    assert_result_matches_reference(ref, bench)


def test_stdin_default_lines_match_coreutils() -> None:
    # upstream: coreutils/tests/paste/paste.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        assert_paste_parity([], Path(tmp_dir), input_data=b"a\nb\n")


def test_parallel_files_use_tabs_and_blank_missing_rows() -> None:
    # upstream: coreutils/tests/paste/paste.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        _ = (cwd / "left.txt").write_bytes(b"a\nb\n")
        _ = (cwd / "right.txt").write_bytes(b"1\n")

        assert_paste_parity(["left.txt", "right.txt"], cwd)


def test_serial_mode_outputs_each_file_independently() -> None:
    # upstream: coreutils/tests/paste/paste.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        _ = (cwd / "left.txt").write_bytes(b"a\nb\n")
        _ = (cwd / "right.txt").write_bytes(b"1\n2\n")

        assert_paste_parity(["-s", "left.txt", "right.txt"], cwd)


def test_serial_missing_file_preserves_successful_output() -> None:
    # upstream: coreutils/tests/paste/paste.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        _ = (cwd / "present.txt").write_bytes(b"ok\nagain\n")

        ref = run_system_paste(["-s", "present.txt", "missing.txt"], cwd)
        bench = run_bench_paste(["-s", "present.txt", "missing.txt"], cwd)

        assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


def test_custom_delimiters_and_stdin_operand_match_coreutils() -> None:
    # upstream: coreutils/tests/paste/paste.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        _ = (cwd / "tail.txt").write_bytes(b"1\n2\n")

        assert_paste_parity(["-d", ",:", "-", "tail.txt"], cwd, input_data=b"a\nb\n")


# C-maybe quoting of malformed delimiter lists preserves literal backslashes unless forced.
@pytest.mark.parametrize(
    "value", ["a\\", "semi;\\", "apost'\\", "a:b\\", 'a"b\\', "tab\t\\", "é\\"]
)
def test_delimiter_backslash_c_maybe_quoting_matches_coreutils(value: str) -> None:
    # upstream: coreutils/tests/paste/paste.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_result_matches_reference(
            run_system_paste(["-d", value], cwd),
            run_bench_paste(["-d", value], cwd),
            ignore_stderr_when_exit_nonzero=False,
        )


# Zero-terminated parallel mode must preserve final unterminated records.
def test_zero_terminated_parallel_final_records_match_coreutils() -> None:
    # upstream: coreutils/tests/paste/paste.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        _ = (cwd / "left.txt").write_bytes(b"a\0")
        _ = (cwd / "right.txt").write_bytes(b"b")

        assert_paste_parity(["-z", "left.txt", "right.txt"], cwd)


# Zero-terminated serial mode must still honor the custom delimiter list.
def test_zero_terminated_serial_custom_delimiter_matches_coreutils() -> None:
    # upstream: coreutils/tests/paste/paste.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        _ = (cwd / "records.txt").write_bytes(b"1\0a")

        assert_paste_parity(["--zero-terminated", "-s", "-d", " ", "records.txt"], cwd)


# Empty NUL-delimited stdin records must remain records rather than disappearing.
def test_zero_terminated_stdin_empty_records_match_coreutils() -> None:
    # upstream: coreutils/tests/paste/paste.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        assert_paste_parity(["-z"], Path(tmp_dir), input_data=b"a\0\0b")


# Parallel repeated stdin operands must share one stream row-wise.
def test_parallel_repeated_stdin_operands_match_coreutils() -> None:
    # upstream: none - Adds paste repeated-stdin parity beyond upstream runtime coverage.
    with tempfile.TemporaryDirectory() as tmp_dir:
        assert_paste_parity(["-", "-"], Path(tmp_dir), input_data=b"a\nb\nc\n")


# Zero-terminated repeated stdin operands must share one NUL-delimited stream row-wise.
def test_zero_terminated_repeated_stdin_operands_match_coreutils() -> None:
    # upstream: none - Adds paste zero-terminated repeated-stdin parity.
    with tempfile.TemporaryDirectory() as tmp_dir:
        assert_paste_parity(["-z", "-", "-"], Path(tmp_dir), input_data=b"a\0b\0c")


def test_missing_file_reports_failure_after_successful_operands() -> None:
    # upstream: coreutils/tests/paste/paste.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        _ = (cwd / "present.txt").write_bytes(b"ok\n")

        assert_paste_parity(["present.txt", "missing.txt"], cwd)


# Parallel mode reports only the first unreadable operand and suppresses stdout.
def test_parallel_multiple_missing_files_reports_first_failure() -> None:
    # upstream: none - Adds paste multiple-open-failure ordering parity.
    with tempfile.TemporaryDirectory() as tmp_dir:
        assert_paste_parity(["missing-a.txt", "missing-b.txt"], Path(tmp_dir))


# Serial mode continues after unreadable operands and reports each failure.
def test_serial_multiple_missing_files_reports_each_failure() -> None:
    # upstream: none - Adds paste serial open-failure continuation parity.
    with tempfile.TemporaryDirectory() as tmp_dir:
        assert_paste_parity(["-s", "missing-a.txt", "missing-b.txt"], Path(tmp_dir))


# Parallel directory read errors must preserve rows formed from readable operands.
def test_parallel_directory_operand_preserves_partial_row() -> None:
    # upstream: coreutils/tests/misc/read-errors.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        _ = (cwd / "left.txt").write_bytes(b"a\n")
        (cwd / "dir").mkdir()

        assert_paste_parity(["left.txt", "dir"], cwd)


# Zero-terminated directory read errors must terminate preserved partial rows with NUL.
def test_zero_terminated_directory_operand_preserves_partial_record() -> None:
    # upstream: coreutils/tests/misc/read-errors.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        _ = (cwd / "left.txt").write_bytes(b"a\0")
        (cwd / "dir").mkdir()

        assert_paste_parity(["-z", "left.txt", "dir"], cwd)


# Parallel open failures must preempt later directory read diagnostics.
def test_parallel_open_failure_preempts_directory_read_error() -> None:
    # upstream: none - Adds paste mixed missing-and-directory ordering parity.
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        _ = (cwd / "left.txt").write_bytes(b"a\n")
        (cwd / "dir").mkdir()

        assert_paste_parity(["left.txt", "dir", "missing.txt"], cwd)


# Ordinary and existing quote-trigger paths must retain exact diagnostic bytes.
@pytest.mark.parametrize("name", ["missing.txt", "a b", "a=rw", "a:b"])
def test_missing_path_diagnostic_matches_coreutils(name: str) -> None:
    # Coreutils quotef diagnostic behavior.
    # upstream: coreutils/gnulib-tests/test-quotearg-simple
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_paste([name], cwd)
        bench = run_bench_paste([name], cwd)

        assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


# A missing backslash-containing path must be quoted in parallel and serial diagnostics.
@pytest.mark.parametrize("options", [[], ["-s"]], ids=["parallel", "serial"])
def test_missing_backslash_path_diagnostic_matches_coreutils(options: list[str]) -> None:
    # upstream: coreutils/gnulib-tests/test-quotearg-simple
    # Adapt the a\\b quoting case to the reported missing filename.
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        args = [*options, r"cypzqrx0f/0b5p\-406"]
        ref = run_system_paste(args, cwd)
        bench = run_bench_paste(args, cwd)

        assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


# A backslash-containing directory must preserve output and quote its read-error diagnostic.
@pytest.mark.parametrize("options", [[], ["-s"]], ids=["parallel", "serial"])
def test_backslash_directory_diagnostic_matches_coreutils(options: list[str]) -> None:
    # upstream: coreutils/tests/misc/read-errors.sh
    # Adapt the directory read failure to a shell-quoted filename.
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        (cwd / r"a\-dir").mkdir()
        _ = (cwd / "present.txt").write_bytes(b"ok\n")
        args = [*options, "present.txt", r"a\-dir"]
        ref = run_system_paste(args, cwd)
        bench = run_bench_paste(args, cwd)

        assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


# A readable backslash-containing filename must remain a literal filename in both modes.
@pytest.mark.parametrize("options", [[], ["-s"]], ids=["parallel", "serial"])
def test_backslash_filename_reads_normally(options: list[str]) -> None:
    # upstream: coreutils/tests/paste/paste.pl
    # Adapt ordinary file operand processing to a literal backslash name.
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        (cwd / "cypzqrx0f").mkdir()
        _ = (cwd / r"cypzqrx0f/0b5p\-406").write_bytes(b"ok\nagain\n")

        assert_paste_parity([*options, r"cypzqrx0f/0b5p\-406"], cwd)


# Missing shell-sensitive paths must use GNU's conditional shell quoting in both modes.
@pytest.mark.parametrize("options", [[], ["-s"]], ids=["parallel", "serial"])
@pytest.mark.parametrize(
    "filename",
    [
        "cl8;/m805q-jq",
        "a&b",
        "can't",
        "can't;read",
        "tab\tname",
        "line\nname",
        "잘못된 경로",
        "#leading",
        "embedded#hash",
        "~leading",
        "{",
        "{embedded}",
        "",
    ],
)
def test_missing_path_shell_quoting_matches_coreutils(options: list[str], filename: str) -> None:
    # upstream: coreutils/gnulib-tests/test-quotearg-simple
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        args = [*options, filename]
        assert_result_matches_reference(
            run_system_paste(args, cwd),
            run_bench_paste(args, cwd),
            ignore_stderr_when_exit_nonzero=False,
        )


# Directory read errors must use the same shell renderer as missing paths.
@pytest.mark.parametrize("options", [[], ["-s"]], ids=["parallel", "serial"])
@pytest.mark.parametrize("filename", ["semi;dir", "can't;read"])
def test_directory_shell_quoting_matches_coreutils(options: list[str], filename: str) -> None:
    # upstream: coreutils/tests/misc/read-errors.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        (cwd / filename).mkdir()
        args = [*options, filename]
        assert_result_matches_reference(
            run_system_paste(args, cwd),
            run_bench_paste(args, cwd),
            ignore_stderr_when_exit_nonzero=False,
        )


# Quoting shell-sensitive diagnostics must not alter literal readable filename lookup.
@pytest.mark.parametrize("options", [[], ["-s"]], ids=["parallel", "serial"])
def test_readable_filename_shell_quoting_preserves_lookup(options: list[str]) -> None:
    # upstream: coreutils/tests/paste/paste.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        (cwd / "can't;read").write_bytes(b"ok\nagain\n")
        assert_paste_parity([*options, "can't;read"], cwd)


# Serial directory operands must still emit an empty record before the diagnostic.
def test_serial_directory_operand_emits_empty_record() -> None:
    # upstream: coreutils/tests/misc/read-errors.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        (cwd / "dir").mkdir()
        _ = (cwd / "right.txt").write_bytes(b"b\n")

        assert_paste_parity(["-s", "dir", "right.txt"], cwd)


def test_help_and_version_exit_successfully() -> None:
    # upstream: coreutils/tests/help/help-version.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        for args in (["--help"], ["--version"]):
            ref = run_system_paste(args, cwd)
            bench = run_bench_paste(args, cwd)
            assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


def test_deferred_paste_regressions_inventory() -> None:
    # Not ported yet: locale-sensitive multibyte delimiter behavior is outside
    # the deterministic C-locale byte-oriented slice modeled here.
    # upstream: coreutils/tests/paste/multi-byte.sh
    pytest.skip("requires locale-sensitive multibyte delimiter handling")


def paste_files(cwd: Path) -> None:
    (cwd / "f").write_bytes(b"a\nb\n")
    (cwd / "g").write_bytes(b"x")
    (cwd / "e").write_bytes(b"")
    (cwd / "d").mkdir()


def run_with_streams(args: list[str], cwd: Path, **streams) -> list[tuple[bytes, bytes, int]]:
    """Run GNU paste and the candidate with the same standard streams."""
    options: dict = {
        "cwd": cwd,
        "env": parity_env(),
        "stdout": subprocess.PIPE,
        "stderr": subprocess.PIPE,
        "check": False,
        "timeout": BENCH_COMMAND_TIMEOUT_SEC,
        **streams,
    }
    ref = subprocess.run(["paste", *args], executable=str(COREUTILS_PASTE), **options)
    bench = run_candidate(BENCH_PASTE_DLL, args, **options)
    return [(one.stdout, one.stderr, one.returncode) for one in (ref, bench)]


# GNU opens all files before it reads, so an open failure leaves standard input unread.
@pytest.mark.parametrize(
    "args",
    [
        ["-", "missing"],
        ["-", "-", "d", "missing"],
        ["missing", "-"],
        ["-", "d"],
        ["-", "f"],
        ["-s", "-", "missing"],
        ["-s", "missing", "-"],
    ],
)
def test_stdin_position_after_run_matches_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: none - Compares how much of a shared standard input is read.
    paste_files(tmp_path)
    (tmp_path / "in").write_bytes(b"1\n2\n3\n")
    seen = []
    for candidate in (False, True):
        with (tmp_path / "in").open("rb", buffering=0) as handle:
            options: dict = {
                "cwd": tmp_path,
                "env": parity_env(),
                "stdin": handle,
                "stdout": subprocess.PIPE,
                "stderr": subprocess.PIPE,
                "check": False,
                "timeout": BENCH_COMMAND_TIMEOUT_SEC,
            }
            if candidate:
                run = run_candidate(BENCH_PASTE_DLL, args, **options)
            else:
                run = subprocess.run(["paste", *args], executable=str(COREUTILS_PASTE), **options)
            offset = os.lseek(handle.fileno(), 0, os.SEEK_CUR)
        seen.append((run.stdout, run.stderr, run.returncode, offset))
    assert seen[0] == seen[1]


# Beside "-", another name of the standard input pipe takes from it in operand order.
@pytest.mark.parametrize(
    "args",
    [
        ["-", "/dev/stdin"],
        ["/dev/stdin", "-"],
        ["-", "f", "/dev/fd/0", "-"],
        ["-", "-", "/proc/self/fd/0"],
        ["-d", ",", "-", "/dev/stdin", "f"],
        ["-s", "-", "/dev/stdin"],
    ],
)
def test_stdin_pipe_under_two_names_matches_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: none - Adds operands that name the pipe of standard input.
    paste_files(tmp_path)
    assert_paste_parity(args, tmp_path, input_data=b"a\nb\n")


# A closed standard input gives one error for each "-" and one for closing it.
@pytest.mark.parametrize(
    "args",
    [
        [],
        ["-"],
        ["-", "-"],
        ["f"],
        ["f", "-"],
        ["-", "f"],
        ["d", "-"],
        ["-", "missing"],
        ["-s", "-"],
        ["-s", "-", "-"],
        ["-s", "f", "-"],
        ["-s", "-", "f"],
    ],
)
def test_closed_stdin_matches_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: coreutils/tests/misc/read-errors.sh
    paste_files(tmp_path)
    ref, bench = run_with_streams(args, tmp_path, preexec_fn=partial(os.close, 0))
    assert bench == ref


# A descriptor that is only open for writing fails to read but can be closed.
@pytest.mark.parametrize("args", [["-"], ["-s", "-"], ["f", "-"]])
def test_write_only_stdin_matches_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: none - Adds a stdin that can be closed but not read.
    paste_files(tmp_path)
    with (tmp_path / "w").open("wb") as handle:
        ref, bench = run_with_streams(args, tmp_path, stdin=handle)
    assert bench == ref


# A read error is reported when its input ends, which decides the last write-error line.
@pytest.mark.parametrize(
    "args",
    [
        ["--help"],
        ["f"],
        ["e"],
        ["d"],
        ["d", "f"],
        ["f", "d"],
        ["f", "e", "d"],
        ["f", "missing"],
        ["-s", "d"],
        ["-s", "d", "f"],
        ["-s", "f", "d"],
        ["-s", "f", "missing", "f"],
    ],
)
@pytest.mark.parametrize("failure", [StdoutFailure.FULL, StdoutFailure.CLOSED])
def test_failed_stdout_matches_coreutils(
    tmp_path: Path, args: list[str], failure: StdoutFailure
) -> None:
    # upstream: coreutils/tests/misc/write-errors.sh
    paste_files(tmp_path)
    assert_failing_stdout_matches_reference(
        COREUTILS_PASTE, BENCH_PASTE_DLL, "paste", args, tmp_path, failure
    )


@pytest.mark.parametrize(
    "args",
    [
        ["-sx"],
        ["-zd"],
        ["--serial=1"],
        ["--zero=1"],
        ["--help", "--bad"],
        ["--bad", "--help"],
        ["-d"],
        ["--delimiters"],
        ["--se", "f"],
        ["-d", "a\\", "--help"],
        ["-d", ",", "-d", ";", "f", "f"],
        ["--version", "-x"],
    ],
)
def test_option_reading_matches_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: coreutils/tests/paste/paste.pl
    paste_files(tmp_path)
    ref, bench = run_with_streams(args, tmp_path, stdin=subprocess.DEVNULL)
    assert bench == ref


@pytest.mark.parametrize(
    "delimiters", ["", "\\0", "a\\qb", "\\n\\t\\b\\f\\r\\v\\\\", "é", "\\0,", "::"]
)
@pytest.mark.parametrize("mode", [[], ["-s"]], ids=["parallel", "serial"])
def test_delimiter_lists_match_coreutils(tmp_path: Path, mode: list[str], delimiters: str) -> None:
    # upstream: coreutils/tests/paste/paste.pl
    paste_files(tmp_path)
    args = [*mode, "-d", delimiters, "f", "g", "f", "e", "f", "f"]
    assert_paste_parity(args, tmp_path)


@pytest.mark.parametrize("args", [["-s", "long"], ["long", "long"], ["-", "-"], ["-s", "-"]])
def test_long_inputs_match_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: none - Adds inputs with many and with very long lines.
    data = b"".join(b"%d\n" % number for number in range(100_000)) + b"x" * 100_000
    (tmp_path / "long").write_bytes(data)
    assert_paste_parity(args, tmp_path, input_data=data)


@pytest.mark.dafny_verify
@pytest.mark.parametrize("target", PASTE_VERIFY_TARGETS)
def test_paste_verified_surface_targets(target: Path) -> None:
    # upstream: none - Verifies the Dafny proof surface rather than an upstream runtime script.
    run_dafny_verify(target)
