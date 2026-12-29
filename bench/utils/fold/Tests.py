"""Check fold line wrapping parity against GNU coreutils and verify proof surface."""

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

BENCH_FOLD_DLL = bench_dll_path(ROOT, ROOT / "_build" / "bench" / "fold_bench.dll")
COREUTILS_FOLD = coreutils_binary_path(ROOT, ROOT / "_build" / "coreutils" / "src" / "fold")


def build_fold_once_if_needed() -> None:
    lock_path = ROOT / "_build" / "bench" / ".build_bench_lock"
    lock_path.parent.mkdir(parents=True, exist_ok=True)
    with lock_path.open("w", encoding="utf-8") as lock_file:
        fcntl.flock(lock_file, fcntl.LOCK_EX)
        if (
            not BENCH_FOLD_DLL.exists()
            or latest_bench_utility_source_mtime(ROOT, "fold") > BENCH_FOLD_DLL.stat().st_mtime
        ):
            build_bench_utility(ROOT, "fold")
        if not COREUTILS_FOLD.exists():
            build_coreutils_utility(ROOT, "fold")
        fcntl.flock(lock_file, fcntl.LOCK_UN)


def run_bench_fold(
    args: list[str],
    cwd: Path,
    *,
    input_data: bytes = b"",
) -> tuple[bytes, bytes, int]:
    return run_bench_utility(BENCH_FOLD_DLL, args, cwd, input_data=input_data)


def run_system_fold(
    args: list[str],
    cwd: Path,
    *,
    input_data: bytes = b"",
) -> tuple[bytes, bytes, int]:
    return run_coreutils_utility(COREUTILS_FOLD, "fold", args, cwd, input_data=input_data)


def assert_fold_parity(args: list[str], cwd: Path, *, input_data: bytes = b"") -> None:
    ref = run_system_fold(args, cwd, input_data=input_data)
    bench = run_bench_fold(args, cwd, input_data=input_data)
    assert_result_matches_reference(ref, bench)


# Default width wraps long stdin lines at 80 bytes.
def test_default_width_wraps_long_stdin_line_matches_coreutils() -> None:
    # upstream: coreutils/tests/fold/fold.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        build_fold_once_if_needed()
        assert_fold_parity([], cwd, input_data=b"a" * 85 + b"\n")


# The width option wraps file input at the requested byte count.
def test_width_option_wraps_file_line_matches_coreutils() -> None:
    # upstream: coreutils/tests/fold/fold.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        (cwd / "input.txt").write_bytes(b"abcdef\nghijkl")
        build_fold_once_if_needed()
        assert_fold_parity(["-b", "-w", "4", "input.txt"], cwd)


# A historical numeric option sets the wrap width, including four-digit widths.
@pytest.mark.parametrize(("option", "length"), [("-7", 10), ("-7022", 7030)])
def test_historical_numeric_width_wraps_line_matches_coreutils(option: str, length: int) -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        build_fold_once_if_needed()
        assert_fold_parity([option], cwd, input_data=b"x" * length + b"\n")


# Spaces mode wraps at the last blank that fits before the width boundary.
def test_spaces_mode_wraps_at_previous_blank_matches_coreutils() -> None:
    # upstream: coreutils/tests/fold/fold.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        build_fold_once_if_needed()
        assert_fold_parity(["-s", "-w", "8"], cwd, input_data=b"aa bb ccdd\n")


# Default mode treats C-locale control bytes as columns, not raw bytes.
def test_default_column_controls_match_coreutils() -> None:
    # upstream: none - coreutils/src/fold.c adjust_column; no upstream runtime coverage
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        payload = (
            b"\x08\t"
            + bytes(range(11, 32))
            + b" !\"#$%&'()*+,-./0123456789:;<=>?@ABCDEFGHIJKLMNOPQRSTUVWXYZ[\\]^_`abcd"
        )
        (cwd / "a.txt").write_bytes(payload)
        build_fold_once_if_needed()
        assert_fold_parity(["a.txt"], cwd)


# The vendored scanner stops at byte 0xff before later bytes are folded.
def test_ff_byte_terminates_scanner_matches_coreutils() -> None:
    # upstream: none - coreutils/src/fold.c mbbuf_get_char; no upstream runtime coverage
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        (cwd / "a.txt").write_bytes(bytes([0xFE, 0xFF, 0x00, 0x01, ord("A")]))
        build_fold_once_if_needed()
        assert_fold_parity(["a.txt"], cwd)


# Default column mode treats NUL as zero-width in the vendored LC_ALL=C build.
def test_default_nul_is_zero_width_matches_coreutils() -> None:
    # upstream: none - coreutils/src/fold.c adjust_column; no upstream runtime coverage
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        (cwd / "a.txt").write_bytes((b"\x00" * 90) + (b"A" * 80))
        build_fold_once_if_needed()
        assert_fold_parity(["a.txt"], cwd)


# Nonnumeric width values use GNU's short invalid-number diagnostic.
def test_nonnumeric_width_diagnostic_matches_coreutils() -> None:
    # upstream: coreutils/gnulib-tests/test-xstrtol.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        build_fold_once_if_needed()
        ref = run_system_fold(["--width", "-b"], cwd)
        bench = run_bench_fold(["--width", "-b"], cwd)
        assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


# Invalid widths use C-locale byte escapes, including apostrophes and UTF-8 bytes.
@pytest.mark.parametrize(
    "value",
    [".z'0h", "bad\\width", "bad\twidth", "bad\nwidth", "bad\x01width", 'bad"width', "폭", ""],
)
def test_quoted_width_diagnostic_matches_coreutils(value: str) -> None:
    # upstream: coreutils/gnulib-tests/test-xstrtol.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        build_fold_once_if_needed()
        args = ["-w", value]
        assert_result_matches_reference(
            run_system_fold(args, cwd),
            run_bench_fold(args, cwd),
            ignore_stderr_when_exit_nonzero=False,
        )


# Quoted numeric widths retain the GNU out-of-range errno suffix.
@pytest.mark.parametrize("value", ["0", "000"])
def test_quoted_width_range_diagnostic_matches_coreutils(value: str) -> None:
    # upstream: coreutils/gnulib-tests/test-xstrtol.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        build_fold_once_if_needed()
        args = ["--width", value]
        assert_result_matches_reference(
            run_system_fold(args, cwd),
            run_bench_fold(args, cwd),
            ignore_stderr_when_exit_nonzero=False,
        )


# Earlier invalid widths are reported before a later missing width value.
def test_invalid_width_before_missing_width_value_matches_coreutils() -> None:
    # upstream: none - Adds fold diagnostic ordering parity for invalid and missing width values.
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        build_fold_once_if_needed()
        ref = run_system_fold(["-w", "-w", "-b", "-w"], cwd)
        bench = run_bench_fold(["-w", "-w", "-b", "-w"], cwd)
        assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


# Multiple file operands continue after a missing file and preserve input order.
def test_multiple_files_are_processed_in_order_matches_coreutils() -> None:
    # upstream: coreutils/tests/fold/multiple-files.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        (cwd / "file1").write_bytes(b"a\n")
        (cwd / "file2").write_bytes(b"b\n")
        build_fold_once_if_needed()
        ref = run_system_fold(["file1", "missing", "file2"], cwd)
        bench = run_bench_fold(["file1", "missing", "file2"], cwd)
        assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


# Missing paths containing shell-special bytes use GNU's quoted diagnostic.
def test_missing_path_with_space_is_quoted_matches_coreutils() -> None:
    # upstream: coreutils/tests/fold/multiple-files.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        build_fold_once_if_needed()
        ref = run_system_fold(["next monday"], cwd)
        bench = run_bench_fold(["next monday"], cwd)
        assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


# Each named file starts with a fresh wrap column even when the previous file lacks a newline.
def test_file_operand_boundary_resets_wrap_column_matches_coreutils() -> None:
    # upstream: coreutils/tests/fold/multiple-files.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        (cwd / "file1").write_bytes(b"abcde")
        (cwd / "file2").write_bytes(b"fghi")
        build_fold_once_if_needed()
        assert_fold_parity(["-w", "4", "file1", "file2"], cwd)


# Help output matches GNU byte for byte.
def test_help_exit_successfully_matches_coreutils() -> None:
    # upstream: coreutils/tests/help/help-version.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        build_fold_once_if_needed()
        assert_result_matches_reference(
            run_system_fold(["--help"], cwd),
            run_bench_fold(["--help"], cwd),
        )


# Version output matches GNU byte for byte.
def test_version_exit_successfully_matches_coreutils() -> None:
    # upstream: coreutils/tests/help/help-version.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        build_fold_once_if_needed()
        assert_result_matches_reference(
            run_system_fold(["--version"], cwd),
            run_bench_fold(["--version"], cwd),
        )


# A backspace goes back by the width of the last other byte, which is 0 after NUL or at the start.
@pytest.mark.parametrize(
    ("data", "width"),
    [
        (b"\t\x08xx\n", "9"),
        (b"aa\x00\x08bb\n", "3"),
        (b"\x08\x08\x08ab\n", "2"),
        (b"abc\n\x08\x08xyz\n", "2"),
        (b"ab\r\rcd\n", "2"),
    ],
)
def test_backspace_and_return_columns_match_coreutils(
    tmp_path: Path, data: bytes, width: str
) -> None:
    # upstream: coreutils/tests/fold/fold.pl
    build_fold_once_if_needed()
    assert_fold_parity(["-w", width], tmp_path, input_data=data)


# The backspace width stays from one file to the next.
def test_backspace_width_across_files_matches_coreutils(tmp_path: Path) -> None:
    build_fold_once_if_needed()
    (tmp_path / "p").write_bytes(b"a\x00")
    (tmp_path / "q").write_bytes(b"\t\x08\x08bcdefgh\n")
    assert_fold_parity(["-w9", "p", "q"], tmp_path)


# After a fold at a blank, the moved part is measured again, without a width check, and its high
# bytes take no column.
@pytest.mark.parametrize(
    "data",
    [
        b"a " + b"\xbd" * 30 + b"\n",
        b"a \xed\x95\x9c\xea\xb8\x80 \xed\x95\x9c\xea\xb8\x80 abc\n",
        b"a \xee\x10\t\t*\x89 \t\x08\x89\xb0\x10 \r\x17\xee*\x00a\x17\x17\x10*\x10\x17\n",
        b" " + b"\x80\x08\x08x" * 3 + b"zz\n",
        b" " + b"\x80\x08\x08x" * 10 + b"zzzzzzz\n",
    ],
)
def test_spaces_mode_remeasures_high_bytes_matches_coreutils(tmp_path: Path, data: bytes) -> None:
    build_fold_once_if_needed()
    for width in ("2", "4", "5", "8"):
        assert_fold_parity(["-s", "-w", width], tmp_path, input_data=data)


# GNU takes white space and a "+" before the digits of a width and has an upper limit.
@pytest.mark.parametrize(
    "value",
    [
        "+5",
        " 5",
        "\t5",
        "5 ",
        "-0",
        "010",
        "18446744073709551606",
        "18446744073709551607",
        "9" * 23,
    ],
)
def test_width_forms_match_coreutils(tmp_path: Path, value: str) -> None:
    # upstream: coreutils/tests/fold/fold.pl
    build_fold_once_if_needed()
    args = ["-w", value]
    assert_result_matches_reference(
        run_system_fold(args, tmp_path, input_data=b"abcdefghij\n"),
        run_bench_fold(args, tmp_path, input_data=b"abcdefghij\n"),
        ignore_stderr_when_exit_nonzero=False,
    )


# The historical digit form takes the rest of its argument.
@pytest.mark.parametrize("option", ["-s5", "-5s", "-05", "-5x", "-0"])
def test_historical_width_forms_match_coreutils(tmp_path: Path, option: str) -> None:
    build_fold_once_if_needed()
    assert_result_matches_reference(
        run_system_fold([option], tmp_path, input_data=b"abc def ghi\n"),
        run_bench_fold([option], tmp_path, input_data=b"abc def ghi\n"),
        ignore_stderr_when_exit_nonzero=False,
    )


# A standard input that was never open fails to read and to close.
@pytest.mark.parametrize("args", [[], ["-"], ["-", "-"], ["a", "-"], ["a"]])
def test_closed_stdin_matches_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: coreutils/tests/misc/write-errors.sh
    build_fold_once_if_needed()
    (tmp_path / "a").write_bytes(b"ab cd\n")
    options = {
        "cwd": tmp_path,
        "env": parity_env(),
        "stdin": subprocess.DEVNULL,
        "preexec_fn": partial(os.close, 0),
        "stdout": subprocess.PIPE,
        "stderr": subprocess.PIPE,
        "check": False,
        "timeout": BENCH_COMMAND_TIMEOUT_SEC,
    }
    expected = subprocess.run(["fold", *args], executable=str(COREUTILS_FOLD), **options)
    actual = run_candidate(BENCH_FOLD_DLL, args, **options)
    assert (actual.stdout, actual.stderr, actual.returncode) == (
        expected.stdout,
        expected.stderr,
        expected.returncode,
    )


# A failed write is reported after the diagnostics, with a reason only if output was still pending.
@pytest.mark.parametrize(
    "args", [["--help"], ["a"], ["a", "missing"], ["missing", "a"], ["missing"], ["empty"]]
)
def test_full_stdout_matches_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: coreutils/tests/misc/write-errors.sh
    build_fold_once_if_needed()
    (tmp_path / "a").write_bytes(b"abc\n")
    (tmp_path / "empty").write_bytes(b"")
    assert_failing_stdout_matches_reference(
        COREUTILS_FOLD, BENCH_FOLD_DLL, "fold", args, tmp_path, StdoutFailure.FULL
    )


# A width that GNU refuses ends the run where it is read; the last width counts.
@pytest.mark.parametrize(
    "args",
    [
        ["-w", "x", "--help"],
        ["--help", "-w", "x"],
        ["-w", "x", "--bogus"],
        ["--bogus", "-w", "x"],
        ["-w", "3", "-w", "0", "--version"],
        ["-w", "0", "-w", "y"],
        ["-w", "x", "-c"],
        ["-w", "9", "-3"],
        ["-3", "-w", "9"],
    ],
)
def test_widths_across_options_match_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: none - follows coreutils/src/fold.c getopt_long loop
    assert_result_matches_reference(
        run_system_fold(args, tmp_path, input_data=b"abcdefgh ij\n"),
        run_bench_fold(args, tmp_path, input_data=b"abcdefgh ij\n"),
        ignore_stderr_when_exit_nonzero=False,
    )


# The stack that a width takes does not grow with its length.
@pytest.mark.parametrize(
    "value",
    ["0" * 40000 + "5", "9" * 40000, " " * 40000 + "+5"],
    ids=["leading-zeros", "too-large", "blanks"],
)
def test_long_width_matches_coreutils(tmp_path: Path, value: str) -> None:
    # upstream: none - follows coreutils/src/fold.c xnumtoumax call
    assert_result_matches_reference(
        run_system_fold(["-w", value], tmp_path, input_data=b"abcdefgh ij\n"),
        run_bench_fold(["-w", value], tmp_path, input_data=b"abcdefgh ij\n"),
        ignore_stderr_when_exit_nonzero=False,
    )


# The fold CLI schema module verifies independently.
@pytest.mark.dafny_verify
def test_fold_schema_verifies() -> None:
    # upstream: none - Verifies the Dafny proof surface rather than an upstream runtime script.
    run_dafny_verify(ROOT / "bench" / "utils" / "fold" / "Spec/FoldSchema.dfy")


# The fold executable core module verifies independently.
@pytest.mark.dafny_verify
def test_fold_core_verifies() -> None:
    # upstream: none - Verifies the Dafny proof surface rather than an upstream runtime script.
    run_dafny_verify(ROOT / "bench" / "utils" / "fold" / "Impl/FoldCore.dfy")


# The fold world-transition spec module verifies independently.
@pytest.mark.dafny_verify
def test_fold_spec_verifies() -> None:
    # upstream: none - Verifies the Dafny proof surface rather than an upstream runtime script.
    run_dafny_verify(ROOT / "bench" / "utils" / "fold" / "Spec/FoldSpec.dfy")


# The fold proof bridge module verifies independently.
@pytest.mark.dafny_verify
def test_fold_proof_verifies() -> None:
    # upstream: none - Verifies the Dafny proof surface rather than an upstream runtime script.
    run_dafny_verify(ROOT / "bench" / "utils" / "fold" / "Proof/FoldProof.dfy")


# The fold benchmark item module verifies independently.
@pytest.mark.dafny_verify
def test_fold_benchmark_item_verifies() -> None:
    # upstream: none - Verifies the Dafny proof surface rather than an upstream runtime script.
    run_dafny_verify(ROOT / "bench" / "utils" / "fold" / "Impl/Fold.dfy")
