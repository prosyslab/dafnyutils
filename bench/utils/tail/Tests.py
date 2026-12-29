"""Check tail line and byte selection parity against GNU coreutils and verify proof surface."""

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

BENCH_TAIL_DLL = bench_dll_path(ROOT, ROOT / "_build" / "bench" / "tail_bench.dll")
COREUTILS_TAIL = coreutils_binary_path(ROOT, ROOT / "_build" / "coreutils" / "src" / "tail")
TAIL_VERIFY_TARGETS = [
    ROOT / "bench" / "utils" / "tail" / "Spec/TailSchema.dfy",
    ROOT / "bench" / "utils" / "tail" / "Impl/TailCore.dfy",
    ROOT / "bench" / "utils" / "tail" / "Spec/TailSpec.dfy",
    ROOT / "bench" / "utils" / "tail" / "Proof/TailProof.dfy",
    ROOT / "bench" / "utils" / "tail" / "Impl/Tail.dfy",
]


@pytest.fixture(scope="session", autouse=True)
def build_tail_once(request: pytest.FixtureRequest) -> None:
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
            not BENCH_TAIL_DLL.exists()
            or latest_bench_utility_source_mtime(ROOT, "tail") > BENCH_TAIL_DLL.stat().st_mtime
        ):
            build_bench_utility(ROOT, "tail")
        if not COREUTILS_TAIL.exists():
            build_coreutils_utility(ROOT, "tail")
        fcntl.flock(lock_file, fcntl.LOCK_UN)


def run_bench_tail(
    args: list[str],
    cwd: Path,
    *,
    input_data: bytes = b"",
) -> tuple[bytes, bytes, int]:
    return run_bench_utility(BENCH_TAIL_DLL, args, cwd, input_data=input_data)


def run_system_tail(
    args: list[str],
    cwd: Path,
    *,
    input_data: bytes = b"",
) -> tuple[bytes, bytes, int]:
    return run_coreutils_utility(COREUTILS_TAIL, "tail", args, cwd, input_data=input_data)


def assert_tail_parity(args: list[str], cwd: Path, *, input_data: bytes = b"") -> None:
    ref = run_system_tail(args, cwd, input_data=input_data)
    bench = run_bench_tail(args, cwd, input_data=input_data)
    assert_result_matches_reference(ref, bench)


# A long single record must reach the last-line selector without stack exhaustion.
def test_long_stdin_record_matches_coreutils() -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        assert_tail_parity(["-n", "1"], Path(tmp_dir), input_data=b"x" * 16_500)


# Default file input emits the last ten lines.
def test_default_last_ten_lines_from_file_matches_coreutils() -> None:
    # upstream: coreutils/tests/tail/tail.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        _ = (cwd / "input.txt").write_bytes(b"1\n2\n3\n4\n5\n6\n7\n8\n9\n10\n11\n")

        assert_tail_parity(["input.txt"], cwd)


# Positive stdin line count emits the last requested lines.
def test_positive_line_count_from_stdin_matches_coreutils() -> None:
    # upstream: coreutils/tests/tail/tail.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_tail_parity(["-n", "2"], cwd, input_data=b"a\nb\nc\nd\n")


# Explicit negative stdin line count emits the last requested lines.
def test_negative_line_count_from_stdin_matches_coreutils() -> None:
    # upstream: coreutils/tests/tail/tail.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_tail_parity(["-n", "-2"], cwd, input_data=b"a\nb\nc\nd\n")


# Plus-prefixed stdin line count emits from the requested start line.
def test_from_start_line_count_from_stdin_matches_coreutils() -> None:
    # upstream: coreutils/tests/tail/tail.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_tail_parity(["-n", "+3"], cwd, input_data=b"a\nb\nc\nd\n")


# Legacy bare negative counts select lines from the end.
def test_legacy_bare_negative_line_count_from_stdin_matches_coreutils() -> None:
    # upstream: coreutils/tests/tail/tail.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_tail_parity(["-1"], cwd, input_data=b"x\ny\n")


# Legacy bare plus counts select lines from the requested start line.
def test_legacy_bare_plus_line_count_from_stdin_matches_coreutils() -> None:
    # upstream: coreutils/tests/tail/tail.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_tail_parity(["+2"], cwd, input_data=b"x\ny\n")


# Legacy c-suffixed plus counts select bytes from the requested start byte.
def test_legacy_plus_byte_count_from_stdin_matches_coreutils() -> None:
    # upstream: coreutils/tests/tail/tail.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_tail_parity(["+2c"], cwd, input_data=b"abcd")


# Legacy c-suffixed negative counts select bytes from the end.
def test_legacy_negative_byte_count_from_stdin_matches_coreutils() -> None:
    # upstream: coreutils/tests/tail/tail.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_tail_parity(["-1c"], cwd, input_data=b"abcd")


# Legacy l-suffixed counts select lines from the end.
def test_legacy_l_suffix_line_count_from_stdin_matches_coreutils() -> None:
    # upstream: coreutils/tests/tail/tail.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_tail_parity(["-1l"], cwd, input_data=b"x\ny\n")


# Legacy -l compatibility selects the default last ten lines.
def test_legacy_l_option_default_count_matches_coreutils() -> None:
    # upstream: coreutils/tests/tail/tail.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_tail_parity(["-l"], cwd, input_data=b"x\n" + (b"y\n" * 10) + b"z")


# Legacy -b compatibility selects ten 512-byte blocks from the end.
def test_legacy_b_option_block_count_matches_coreutils() -> None:
    # upstream: coreutils/tests/tail/tail.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_tail_parity(["-b"], cwd, input_data=(b"x\n" * ((512 * 10 // 2) + 1)))


# Zero-terminated line mode treats NUL as the record delimiter.
def test_zero_terminated_last_records_match_coreutils() -> None:
    # upstream: coreutils/tests/tail/tail.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_tail_parity(["-z", "-n", "2"], cwd, input_data=b"a\0b\0c\0")


# Zero-terminated +NUM starts at the requested one-based record.
def test_zero_terminated_from_record_matches_coreutils() -> None:
    # upstream: coreutils/tests/tail/tail.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_tail_parity(["--zero-terminated", "-n", "+2"], cwd, input_data=b"a\0b\0c\0")


# Positive stdin byte count emits the last requested bytes.
def test_byte_count_option_matches_coreutils() -> None:
    # upstream: coreutils/tests/tail/tail-c.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_tail_parity(["-c", "3"], cwd, input_data=b"123456")


# Long-looking count arguments use GNU's normalized invalid-count diagnostic.
def test_long_option_count_value_diagnostic_matches_coreutils() -> None:
    # upstream: coreutils/tests/tail/tail.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_tail(["-c", "--lines"], cwd)
        bench = run_bench_tail(["-c", "--lines"], cwd)
        assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


# Short-looking count arguments use GNU's normalized invalid-count diagnostic.
def test_short_option_count_value_diagnostic_matches_coreutils() -> None:
    # upstream: coreutils/tests/tail/tail.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_tail(["--bytes", "-n"], cwd)
        bench = run_bench_tail(["--bytes", "-n"], cwd)
        assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


# Earlier invalid counts are reported before a later missing option value.
def test_invalid_count_before_missing_value_matches_coreutils() -> None:
    # upstream: none - Adds tail diagnostic ordering parity for invalid and missing count values.
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_tail(["-q", "-n", "-z", "--lines"], cwd)
        bench = run_bench_tail(["-q", "-n", "-z", "--lines"], cwd)
        assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


# Mixed file and stdin operands print headers around each successful input.
def test_file_and_stdin_operands_with_headers_match_coreutils() -> None:
    # upstream: coreutils/tests/tail/tail.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        _ = (cwd / "first.txt").write_bytes(b"file-a\nfile-b\n")
        _ = (cwd / "second.txt").write_bytes(b"tail-a\ntail-b\n")

        assert_tail_parity(
            ["first.txt", "-", "second.txt"],
            cwd,
            input_data=b"stdin-a\nstdin-b\n",
        )


def write_header_inputs(cwd: Path) -> None:
    _ = (cwd / "first.txt").write_bytes(b"a\nb\n")
    _ = (cwd / "second.txt").write_bytes(b"c\nd\n")


# Multiple file operands print default headers.
def test_default_multifile_headers_match_coreutils() -> None:
    # upstream: coreutils/tests/tail/tail.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        write_header_inputs(cwd)
        assert_tail_parity(["first.txt", "second.txt"], cwd)


# Quiet mode suppresses multiple-file headers.
def test_quiet_header_mode_matches_coreutils() -> None:
    # upstream: coreutils/tests/tail/tail.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        write_header_inputs(cwd)
        assert_tail_parity(["--quiet", "first.txt", "second.txt"], cwd)


# Silent mode suppresses multiple-file headers.
def test_silent_header_mode_matches_coreutils() -> None:
    # upstream: coreutils/tests/tail/tail.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        write_header_inputs(cwd)
        assert_tail_parity(["--silent", "first.txt", "second.txt"], cwd)


# Verbose mode prints a header for a single file.
def test_verbose_header_mode_matches_coreutils() -> None:
    # upstream: coreutils/tests/tail/tail.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        write_header_inputs(cwd)
        assert_tail_parity(["--verbose", "first.txt"], cwd)


def write_count_input(cwd: Path) -> None:
    _ = (cwd / "input.txt").write_bytes(b"a\nb\nc\nd\n")


# Zero line count emits no lines.
def test_zero_line_count_from_file_matches_coreutils() -> None:
    # upstream: coreutils/tests/tail/tail.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        write_count_input(cwd)
        assert_tail_parity(["-n", "0", "input.txt"], cwd)


# Zero line count suppresses empty headers across file and stdin operands.
def test_zero_line_count_multifile_stdin_headers_match_coreutils() -> None:
    # upstream: coreutils/tests/tail/tail.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        write_count_input(cwd)
        assert_tail_parity(["--lines", "0", "input.txt", "-"], cwd, input_data=b"stdin\n")


# Negative zero line count emits no lines.
def test_negative_zero_line_count_from_file_matches_coreutils() -> None:
    # upstream: coreutils/tests/tail/tail.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        write_count_input(cwd)
        assert_tail_parity(["-n", "-0", "input.txt"], cwd)


# Plus zero line count emits from the beginning.
def test_plus_zero_line_count_from_file_matches_coreutils() -> None:
    # upstream: coreutils/tests/tail/tail.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        write_count_input(cwd)
        assert_tail_parity(["-n", "+0", "input.txt"], cwd)


# Long line-count option emits the last requested lines.
def test_long_line_count_option_from_file_matches_coreutils() -> None:
    # upstream: coreutils/tests/tail/tail.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        write_count_input(cwd)
        assert_tail_parity(["--lines=2", "input.txt"], cwd)


# Positive byte count emits the last requested bytes from a file.
def test_positive_byte_count_from_file_matches_coreutils() -> None:
    # upstream: coreutils/tests/tail/tail.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        write_count_input(cwd)
        assert_tail_parity(["-c", "2", "input.txt"], cwd)


# Long byte-count option emits the last requested bytes from a file.
def test_long_byte_count_option_from_file_matches_coreutils() -> None:
    # upstream: coreutils/tests/tail/tail.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        write_count_input(cwd)
        assert_tail_parity(["--bytes=2", "input.txt"], cwd)


# Zero byte count does not read or diagnose missing operands.
def test_zero_byte_count_missing_operand_matches_coreutils() -> None:
    # upstream: coreutils/tests/tail/tail.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_tail_parity(["--bytes", "0", "missing.txt"], cwd)


# Plus-prefixed byte count emits from the requested start byte.
def test_from_start_byte_count_from_file_matches_coreutils() -> None:
    # upstream: coreutils/tests/tail/tail.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        write_count_input(cwd)
        assert_tail_parity(["-c", "+2", "input.txt"], cwd)


# GNU xstrtol regression: tail accepts coreutils multiplier suffixes on counts.
@pytest.mark.parametrize("args", [["-n", "1k"], ["-n", "MiB"], ["-c", "1kB"]])
def test_gnulib_xstrtol_count_suffixes_match_coreutils(args: list[str]) -> None:
    # upstream: coreutils/gnulib-tests/test-xstrtol.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        write_count_input(cwd)
        assert_tail_parity([*args, "input.txt"], cwd)


# GNU count suffixes through exa scale are accepted when the decoded count fits.
def test_gnu_gigabyte_count_suffix_matches_coreutils() -> None:
    # upstream: none - Documents GNU tail usage count suffix behavior.
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        write_count_input(cwd)
        assert_tail_parity(["-c", "1G", "input.txt"], cwd)


# GNU binary count suffixes through exbi scale are accepted when the decoded count fits.
def test_gnu_binary_exabyte_count_suffix_matches_coreutils() -> None:
    # upstream: none - Documents GNU tail usage count suffix behavior.
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        write_count_input(cwd)
        assert_tail_parity(["-c", "1EiB", "input.txt"], cwd)


# GNU xstrtol regression: invalid suffixes are count errors.
@pytest.mark.parametrize(
    "args",
    [
        ["-n", "x"],
        ["-n", "9x"],
        ["-n", "1bB"],
        ["-n", "99999999999999999999999999999999999999999999999999999999999999999999h"],
    ],
)
def test_gnulib_xstrtol_invalid_count_suffixes_match_coreutils(args: list[str]) -> None:
    # upstream: coreutils/gnulib-tests/test-xstrtol.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_tail(args, cwd)
        bench = run_bench_tail(args, cwd)
        assert_result_matches_reference(
            ref,
            bench,
            ignore_stderr_when_exit_nonzero=False,
        )


# Directory operands in line mode report read diagnostics.
def test_directory_operand_line_diagnostic_matches_coreutils() -> None:
    # upstream: coreutils/tests/misc/read-errors.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        (cwd / "dir").mkdir()
        ref = run_system_tail(["-n", "1", "dir"], cwd)
        bench = run_bench_tail(["-n", "1", "dir"], cwd)
        assert_result_matches_reference(
            ref,
            bench,
            ignore_stderr_when_exit_nonzero=False,
        )


# Directory operands in byte mode report read diagnostics.
def test_directory_operand_byte_diagnostic_matches_coreutils() -> None:
    # upstream: coreutils/tests/misc/read-errors.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        (cwd / "dir").mkdir()
        ref = run_system_tail(["-c", "1", "dir"], cwd)
        bench = run_bench_tail(["-c", "1", "dir"], cwd)
        assert_result_matches_reference(
            ref,
            bench,
            ignore_stderr_when_exit_nonzero=False,
        )


# Directory operands still receive multifile headers before read diagnostics.
def test_multifile_directory_header_matches_coreutils() -> None:
    # upstream: coreutils/tests/misc/read-errors.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        _ = (cwd / "input.txt").write_bytes(b"a\nb\n")
        (cwd / "dir").mkdir()
        ref = run_system_tail(["input.txt", "dir"], cwd)
        bench = run_bench_tail(["input.txt", "dir"], cwd)
        assert_result_matches_reference(
            ref,
            bench,
            ignore_stderr_when_exit_nonzero=False,
        )


# Missing operands do not receive multifile headers when open fails.
def test_multifile_missing_operand_omits_header_matches_coreutils() -> None:
    # upstream: none - Adds tail multifile missing-operand header parity.
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        _ = (cwd / "input.txt").write_bytes(b"a\nb\n")
        ref = run_system_tail(["input.txt", "missing.txt"], cwd)
        bench = run_bench_tail(["input.txt", "missing.txt"], cwd)
        assert_result_matches_reference(
            ref,
            bench,
            ignore_stderr_when_exit_nonzero=False,
        )


# Invalid line counts report a count diagnostic.
def test_invalid_line_count_diagnostic_matches_coreutils() -> None:
    # upstream: coreutils/tests/tail/tail.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_tail(["-n", "bad"], cwd)
        bench = run_bench_tail(["-n", "bad"], cwd)
        assert_result_matches_reference(
            ref,
            bench,
            ignore_stderr_when_exit_nonzero=False,
        )


# Invalid byte counts report a count diagnostic.
def test_invalid_byte_count_diagnostic_matches_coreutils() -> None:
    # upstream: coreutils/tests/tail/tail.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_tail(["--bytes=nope"], cwd)
        bench = run_bench_tail(["--bytes=nope"], cwd)
        assert_result_matches_reference(
            ref,
            bench,
            ignore_stderr_when_exit_nonzero=False,
        )


# Help requests print usage information and exit successfully.
def test_help_exits_successfully() -> None:
    # upstream: coreutils/tests/help/help-version.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_tail(["--help"], cwd)
        bench = run_bench_tail(["--help"], cwd)
        assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


# Version requests print version information and exit successfully.
def test_version_exits_successfully() -> None:
    # upstream: coreutils/tests/help/help-version.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_tail(["--version"], cwd)
        bench = run_bench_tail(["--version"], cwd)
        assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


# Deferred upstream regressions are inventoried with their unsupported host effects.
def test_deferred_tail_regressions_inventory() -> None:
    # Not ported: tail.pl f-pipe-1 follow-mode regression; -f is unsupported.
    # Not ported: procfs/sysfs, /dev/zero and /dev/urandom cases. tail reads
    # every input completely before it prints, so an endless input does not end.
    # Not ported: this is a seek/buffering stress regression rather than
    # an observable World-level semantic difference for regular files.
    # upstream: coreutils/tests/tail/tail.pl
    # upstream: coreutils/tests/tail/tail-c.sh
    # upstream: coreutils/tests/tail/basic-seek.sh
    pytest.skip("requires deferred tail options or unmodeled host effects")


# The tail schema module verifies independently.
@pytest.mark.dafny_verify
def test_tail_schema_verifies() -> None:
    # upstream: none - Verifies the Dafny proof surface rather than an upstream runtime script.
    run_dafny_verify(TAIL_VERIFY_TARGETS[0])


# The tail core module verifies independently.
@pytest.mark.dafny_verify
def test_tail_core_verifies() -> None:
    # upstream: none - Verifies the Dafny proof surface rather than an upstream runtime script.
    run_dafny_verify(TAIL_VERIFY_TARGETS[1])


# The tail spec module verifies independently.
@pytest.mark.dafny_verify
def test_tail_spec_verifies() -> None:
    # upstream: none - Verifies the Dafny proof surface rather than an upstream runtime script.
    run_dafny_verify(TAIL_VERIFY_TARGETS[2])


# The tail proof module verifies independently.
@pytest.mark.dafny_verify
def test_tail_proof_verifies() -> None:
    # upstream: none - Verifies the Dafny proof surface rather than an upstream runtime script.
    run_dafny_verify(TAIL_VERIFY_TARGETS[3])


# The tail benchmark item module verifies independently.
@pytest.mark.dafny_verify
def test_tail_benchmark_item_verifies() -> None:
    # upstream: none - Verifies the Dafny proof surface rather than an upstream runtime script.
    run_dafny_verify(TAIL_VERIFY_TARGETS[4])


# Missing file errors always quote names and escape control bytes.
@pytest.mark.parametrize("path", ["a'b", "a\tb", "é", "a\\b"])
def test_open_diagnostic_escaping_matches_coreutils(path: str) -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_tail([path], cwd)
        bench = run_bench_tail([path], cwd)
        assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


# Invalid counts use C-locale quoting after GNU removes a leading minus.
@pytest.mark.parametrize("value", ["a'b", "a\tb", "é", "-a\\b"])
def test_invalid_count_diagnostic_escaping_matches_coreutils(value: str) -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        args = ["-n", value]
        ref = run_system_tail(args, cwd)
        bench = run_bench_tail(args, cwd)
        assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


# Verbose headers preserve the UTF-8 bytes of a Unicode filename.
def test_unicode_filename_header_matches_coreutils() -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        (cwd / "é").write_bytes(b"x\n")
        ref = run_system_tail(["-v", "é"], cwd)
        bench = run_bench_tail(["-v", "é"], cwd)
        assert_result_matches_reference(ref, bench)


def assert_exact_parity(args: list[str], cwd: Path, *, input_data: bytes = b"") -> None:
    ref = run_system_tail(args, cwd, input_data=input_data)
    bench = run_bench_tail(args, cwd, input_data=input_data)
    assert bench == ref


def write_selection_fixture(cwd: Path) -> None:
    (cwd / "a").write_bytes(b"a1\na2\na3\n")
    (cwd / "b").write_bytes(b"b1\nb2")
    (cwd / "long").write_bytes(b"".join(f"{i}\n".encode() for i in range(600)))
    (cwd / "d").mkdir()


# Counts follow gnulib: white space and a sign before the digits, the multipliers and quiet
# overflow.
@pytest.mark.parametrize(
    "count",
    [
        " -5",
        "--5",
        " -0",
        "+-5",
        "",
        "-+2",
        " +2",
        "- 1",
        "-- 1",
        "--x",
        " -5x",
        "--99999999999999999999",
        "+1K",
        "1Q",
        "+0Q",
        "9223372036854775807",
        "+9223372036854775806",
        "+9223372036854775807",
        "99999999999999999999",
        "+99999999999999999999",
        "1kiB",
        "1KD",
        "1mB",
        "1Z",
        "b",
        "1c",
    ],
)
def test_count_forms_match_coreutils(tmp_path: Path, count: str) -> None:
    # upstream: coreutils/tests/tail/tail.pl
    write_selection_fixture(tmp_path)
    assert_exact_parity(["-n", count, "a"], tmp_path)
    assert_exact_parity(["-c", count, "long"], tmp_path)


# A "+" before any count counts from the start for the whole run.
@pytest.mark.parametrize(
    "args",
    [
        ["-n", "+2", "-n", "1", "a"],
        ["-n", "1", "-n", "+2", "a"],
        ["-c", "+3", "-n", "1", "a"],
        ["-n", "+3", "-c", "2", "a"],
        ["-c", "1x", "-n", "y", "a"],
        ["-v", "-n", "0", "a"],
        ["-n", "+0", "-v", "a"],
    ],
)
def test_last_count_and_sticky_start_match_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: coreutils/tests/tail/tail.pl
    write_selection_fixture(tmp_path)
    assert_exact_parity(args, tmp_path)


# A count that can print nothing opens nothing.
@pytest.mark.parametrize(
    "args",
    [
        ["-n", "0", "a", "missing"],
        ["-c", "-0", "d"],
        ["-v", "-n", "+9223372036854775807", "a", "missing"],
        ["-n", "+9223372036854775808", "missing"],
    ],
)
def test_counts_that_print_nothing_match_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: coreutils/tests/tail/tail.pl
    write_selection_fixture(tmp_path)
    assert_exact_parity(args, tmp_path)


# A directory ends the run when GNU counts bytes, or when it has left out the lines before "+NUM".
@pytest.mark.parametrize(
    "args",
    [
        ["d", "a"],
        ["-n", "1", "d", "a"],
        ["-n", "+2", "d", "a"],
        ["-n", "+1", "d", "a"],
        ["-n", "+0", "d", "a"],
        ["-c", "1", "d", "a"],
        ["-c", "100000", "d", "a"],
        ["-c", "+1", "d", "a"],
        ["-c", "+5", "d", "a"],
        ["-q", "-c", "1", "d", "a"],
        ["a", "d", "a"],
        ["-v", "d"],
    ],
)
def test_directory_operands_match_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: coreutils/tests/misc/read-errors.sh
    write_selection_fixture(tmp_path)
    assert_exact_parity(args, tmp_path)


# An old form counts only as the first argument before at most one file; a digit elsewhere is
# refused.
@pytest.mark.parametrize(
    "args",
    [
        ["-5", "long"],
        ["+590", "long"],
        ["+2", "a"],
        ["-l", "long"],
        ["-b", "long"],
        ["+", "long"],
        ["-", "a"],
        ["-2c", "long"],
        ["+2l", "a"],
        ["+3b", "long"],
        ["-05", "long"],
        ["-0", "a"],
        ["+0", "a"],
        ["+c", "long"],
        ["-99999999999999999999999", "a"],
        ["+99999999999999999999999", "a"],
        ["-5", "--", "a"],
        ["-5", "--", "-x"],
        ["+2", "--", "a", "b"],
        ["+2", "a", "b"],
        ["+2", "-"],
        ["+2", "-x"],
        ["+2a", "a"],
        ["+x", "a"],
        ["-cl", "a"],
        ["-c", "a"],
        ["-5", "a", "b"],
        ["-5x", "a"],
        ["-2v", "a"],
        ["-v", "-5", "a"],
        ["-n1", "-5"],
        ["-5", "-n", "3", "a"],
        ["-5", "-v"],
        ["-5", "--help"],
        ["--help", "-5"],
        ["+2", "--help"],
        ["-n", "x", "-5"],
        ["-5", "-n", "x"],
        ["-n", "1", "-5x", "a"],
        ["a", "-5"],
        ["-5", "a", "d"],
        ["--", "+2"],
    ],
)
def test_old_count_forms_match_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: coreutils/tests/tail/tail.pl
    write_selection_fixture(tmp_path)
    assert_exact_parity(args, tmp_path, input_data=b"s1\ns2\ns3\n")


# A bad count ends the run at once; --help before it wins.
@pytest.mark.parametrize(
    "args",
    [
        ["-n", "x", "--help"],
        ["--help", "-n", "x"],
        ["--version", "-n", "x"],
        ["--quiet=3"],
        ["--s", "a"],
        ["--he"],
        ["--v"],
        ["--ver"],
    ],
)
def test_early_exits_match_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: coreutils/tests/misc/usage_vs_getopt.sh
    assert_exact_parity(args, tmp_path)


# Follow mode and the options that only serve it are refused, not reported as invalid.
@pytest.mark.parametrize(
    "args, option",
    [
        (["-f"], "-f"),
        (["-F"], "-F"),
        (["--follow"], "--follow"),
        (["--follow=name"], "--follow"),
        (["--retry"], "--retry"),
        (["--pid=1"], "--pid"),
        (["-s", "1"], "-s"),
        (["--sleep-interval=1"], "--sleep-interval"),
        (["--debug"], "--debug"),
        (["--max-unchanged-stats=2"], "--max-unchanged-stats"),
        (["---disable-inotify"], "---disable-inotify"),
        (["---presume-input-pipe"], "---presume-input-pipe"),
        (["-5f"], "-f"),
        (["+f"], "-f"),
        (["+2bf"], "-f"),
    ],
)
def test_follow_options_are_unsupported(tmp_path: Path, args: list[str], option: str) -> None:
    # upstream: none - The options are declared and refused, as the scope says.
    stdout, stderr, exit_code = run_bench_tail([*args, "a"], tmp_path)
    assert (stdout, exit_code) == (b"", 1)
    assert stderr == f"tail: option '{option}' is not supported by this benchmark\n".encode()


# A bad count or a digit wins over a refused option, as GNU reports it.
@pytest.mark.parametrize("args", [["-f", "-n", "x"], ["--retry", "-5", "a"]])
def test_errors_win_over_unsupported_options(tmp_path: Path, args: list[str]) -> None:
    # upstream: none - GNU stops at these errors.
    assert_exact_parity(args, tmp_path)


# Long count texts and many operands do not exhaust the stack.
def test_long_count_texts_match_coreutils(tmp_path: Path) -> None:
    # upstream: none - Guards the loops that read counts and operands.
    write_selection_fixture(tmp_path)
    assert_exact_parity(["-n", "1" * 30000, "a"], tmp_path)
    assert_exact_parity(["-n", " " * 30000 + "1", "a"], tmp_path)
    assert_exact_parity(["-" + "1" * 30000, "a"], tmp_path)
    assert_exact_parity(["+" + "1" * 30000, "a"], tmp_path)
    assert_exact_parity(["a"] * 3000, tmp_path)


@pytest.mark.parametrize(
    "args",
    [
        ["a"],
        ["-n", "0", "-"],
        ["-c0", "-"],
        ["-n", "+2"],
        ["-c", "2"],
        ["-v", "-c", "2", "-", "a"],
        ["a", "-", "b"],
        ["-c", "1", "-", "d"],
    ],
)
def test_closed_standard_input_matches_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: coreutils/tests/misc/close-stdout.sh
    write_selection_fixture(tmp_path)
    options: dict = {
        "cwd": tmp_path,
        "env": parity_env(),
        "stdout": subprocess.PIPE,
        "stderr": subprocess.PIPE,
        "check": False,
        "timeout": BENCH_COMMAND_TIMEOUT_SEC,
        "preexec_fn": partial(os.close, 0),
    }
    ref = subprocess.run(["tail", *args], executable=str(COREUTILS_TAIL), **options)
    bench = run_candidate(BENCH_TAIL_DLL, args, **options)
    assert (bench.stdout, bench.stderr, bench.returncode) == (
        ref.stdout,
        ref.stderr,
        ref.returncode,
    )


# Runs both programs with `path`, opened with `flags`, as standard input.
def assert_stdin_path_parity(args: list[str], cwd: Path, path: Path, flags: int) -> None:
    options: dict = {
        "cwd": cwd,
        "env": parity_env(),
        "stdout": subprocess.PIPE,
        "stderr": subprocess.PIPE,
        "check": False,
        "timeout": BENCH_COMMAND_TIMEOUT_SEC,
    }
    results = []
    # Each program gets its own descriptor: GNU moves the offset of a directory that it reads.
    for candidate in (False, True):
        descriptor = os.open(path, flags)
        try:
            if candidate:
                done = run_candidate(BENCH_TAIL_DLL, args, stdin=descriptor, **options)
            else:
                done = subprocess.run(
                    ["tail", *args], executable=str(COREUTILS_TAIL), stdin=descriptor, **options
                )
        finally:
            os.close(descriptor)
        results.append((done.stdout, done.stderr, done.returncode))
    assert results[1] == results[0]


# Standard input that is a directory fails at the read, which can end the run.
@pytest.mark.parametrize(
    "args",
    [
        ["-n", "+1", "-", "a"],
        ["-n", "+2", "-", "a"],
        ["-c", "1", "-", "a"],
        ["-n", "1", "-", "a"],
        ["-n", "0"],
    ],
)
def test_directory_standard_input_matches_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: coreutils/tests/misc/read-errors.sh
    write_selection_fixture(tmp_path)
    assert_stdin_path_parity(args, tmp_path, tmp_path / "d", os.O_RDONLY)


# An input that opens but cannot be read ends the run only where GNU copies the rest of the input.
@pytest.mark.parametrize(
    "args",
    [
        ["-c", "1", "-", "a"],
        ["-c", "+1", "-", "a"],
        ["-n", "1", "-", "a"],
        ["-c", "1", "/proc/self/mem", "a"],
        ["-c", "+1", "/proc/self/mem", "a"],
        ["-n", "1", "/proc/self/mem", "a"],
    ],
)
def test_unreadable_input_matches_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: coreutils/tests/misc/read-errors.sh
    write_selection_fixture(tmp_path)
    assert_stdin_path_parity(args, tmp_path, tmp_path / "b", os.O_WRONLY | os.O_APPEND)


# A rejected write is reported at the end of the run, without its reason if a read failed before it.
@pytest.mark.parametrize("failure", [StdoutFailure.FULL, StdoutFailure.CLOSED])
@pytest.mark.parametrize(
    "args",
    [
        ["a"],
        ["a", "d"],
        ["nofile", "a", "nofile"],
        ["-c", "1", "d", "a"],
        ["-n", "1", "a", "d"],
        ["-c", "1", "a", "d"],
        ["-n0", "-v", "a"],
        ["-n", "0", "a"],
        ["--help"],
        ["--version"],
        ["-n", "x"],
        ["-5", "a", "b"],
    ],
)
def test_failing_stdout_matches_coreutils(
    tmp_path: Path, args: list[str], failure: StdoutFailure
) -> None:
    # upstream: coreutils/tests/misc/write-errors.sh
    write_selection_fixture(tmp_path)
    assert_failing_stdout_matches_reference(
        COREUTILS_TAIL, BENCH_TAIL_DLL, "tail", args, tmp_path, failure
    )
