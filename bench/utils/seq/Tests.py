"""Check seq parity for fixed-point decimal scenarios and its Dafny proof surface."""

import fcntl
import tempfile
from pathlib import Path

import pytest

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

BENCH_SEQ_DLL = bench_dll_path(ROOT, ROOT / "_build" / "bench" / "seq_bench.dll")
COREUTILS_SEQ = coreutils_binary_path(ROOT, ROOT / "_build" / "coreutils" / "src" / "seq")
SEQ_VERIFY_TARGETS = [
    ROOT / "bench" / "utils" / "seq" / "Impl/SeqCore.dfy",
    ROOT / "bench" / "utils" / "seq" / "Proof/SeqProof.dfy",
    ROOT / "bench" / "utils" / "seq" / "Impl/Seq.dfy",
]


@pytest.fixture(scope="session", autouse=True)
def build_seq_once(request: pytest.FixtureRequest) -> None:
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
            not BENCH_SEQ_DLL.exists()
            or latest_bench_utility_source_mtime(ROOT, "seq") > BENCH_SEQ_DLL.stat().st_mtime
        ):
            build_bench_utility(ROOT, "seq")
        if not COREUTILS_SEQ.exists():
            build_coreutils_utility(ROOT, "seq")
        fcntl.flock(lock_file, fcntl.LOCK_UN)


def run_bench_seq(args: list[str], cwd: Path) -> tuple[bytes, bytes, int]:
    return run_bench_utility(BENCH_SEQ_DLL, args, cwd, env=parity_env())


def run_system_seq(args: list[str], cwd: Path) -> tuple[bytes, bytes, int]:
    return run_coreutils_utility(COREUTILS_SEQ, "seq", args, cwd, env=parity_env())


def verify_seq_module(target: Path) -> None:
    run_dafny_verify(target)


def assert_same_result(
    ref_result: tuple[bytes, bytes, int],
    bench_result: tuple[bytes, bytes, int],
) -> None:
    assert_result_matches_reference(ref_result, bench_result, ignore_stderr_when_exit_nonzero=False)


# A sequence of many terms must render completely without stack exhaustion.
def test_long_integer_sequence_matches_coreutils() -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_same_result(run_system_seq(["12000"], cwd), run_bench_seq(["12000"], cwd))


@pytest.mark.parametrize(
    "args",
    [
        ["3"],
        ["1", "2", "5"],
        ["0"],
        ["--", "1", "-1", "-2"],
        ["--", "-0", "2"],
    ],
)
def test_integer_sequences_match_coreutils(args: list[str]) -> None:
    # upstream: coreutils/tests/seq/seq.pl
    # upstream: coreutils/tests/seq/seq-extra-number.sh
    # upstream: coreutils/tests/seq/seq-precision.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_seq(args, cwd)
        bench = run_bench_seq(args, cwd)
        assert_same_result(ref, bench)


# A leading negative number stops option parsing without requiring an explicit `--`.
@pytest.mark.parametrize("args", [["-2"], ["-.5", ".5", "1"]])
def test_leading_negative_operand_matches_coreutils(args: list[str]) -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_same_result(run_system_seq(args, cwd), run_bench_seq(args, cwd))


@pytest.mark.parametrize(
    "args",
    [
        [".8", ".01", ".81"],
        ["1", ".5", "2"],
        ["01.50", ".25", "02.00"],
        ["--", "-0", "0.5", "1"],
    ],
)
def test_fixed_point_decimal_sequences_match_coreutils(args: list[str]) -> None:
    # upstream: coreutils/tests/seq/seq.pl
    # upstream: coreutils/tests/seq/seq-extra-number.sh
    # upstream: coreutils/tests/seq/seq-precision.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_seq(args, cwd)
        bench = run_bench_seq(args, cwd)
        assert_same_result(ref, bench)


# GNU xstrtod regression: accepted sign and trailing-dot forms remain seq operands.
@pytest.mark.parametrize(
    "args",
    [
        ["+1"],
        ["1."],
        ["+1", "+1", "+3"],
        ["1.", "1.", "3."],
    ],
)
def test_gnulib_xstrtod_accepted_decimal_forms_match_coreutils(args: list[str]) -> None:
    # upstream: coreutils/gnulib-tests/test-xstrtod
    # upstream: coreutils/gnulib-tests/test-xstrtold
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_seq(args, cwd)
        bench = run_bench_seq(args, cwd)
        assert_same_result(ref, bench)


# GNU xstrtod regression: incomplete decimal spellings are rejected as numbers.
@pytest.mark.parametrize("args", [["."], ["+.e-0"]])
def test_gnulib_xstrtod_incomplete_decimal_forms_match_coreutils(args: list[str]) -> None:
    # upstream: coreutils/gnulib-tests/test-xstrtod
    # upstream: coreutils/gnulib-tests/test-xstrtold
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_seq(args, cwd)
        bench = run_bench_seq(args, cwd)
        assert_same_result(ref, bench)


@pytest.mark.parametrize("args", [[".9e2"], ["1e0", "1e0", "3e0"], ["1e-1", "1e-1", "3e-1"]])
def test_scientific_notation_numbers_match_coreutils(args: list[str]) -> None:
    # upstream: coreutils/gnulib-tests/test-xstrtod
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_seq(args, cwd)
        bench = run_bench_seq(args, cwd)
        assert_same_result(ref, bench)


# Custom separators preserve their exact UTF-8 bytes in emitted output.
@pytest.mark.parametrize(
    "args",
    [
        ["-s,", "1", "3"],
        ["--separator=é", "1", "3"],
        ["--separator=::", "1", "3"],
        ["-s", "-", "1", "3"],
    ],
)
def test_separator_option_matches_coreutils(args: list[str]) -> None:
    # upstream: coreutils/tests/seq/seq.pl
    # upstream: coreutils/tests/seq/seq-extra-number.sh
    # upstream: coreutils/tests/seq/seq-precision.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_seq(args, cwd)
        bench = run_bench_seq(args, cwd)
        assert_same_result(ref, bench)


@pytest.mark.parametrize(
    "args",
    [
        ["-w", "8", "10"],
        ["--equal-width", "1", ".5", "2"],
        ["-w", "--", "-1", "1", "1"],
    ],
)
def test_equal_width_option_matches_coreutils(args: list[str]) -> None:
    # upstream: coreutils/tests/seq/seq.pl
    # upstream: coreutils/tests/seq/seq-extra-number.sh
    # upstream: coreutils/tests/seq/seq-precision.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_seq(args, cwd)
        bench = run_bench_seq(args, cwd)
        assert_same_result(ref, bench)


@pytest.mark.parametrize(
    "args",
    [
        [],
        ["1", "0", "3"],
        ["a"],
        ["--", " 1 "],
        ["1", "2", "3", "4"],
        ["1", "-s,", "3"],
    ],
)
def test_error_scenarios_match_coreutils_status_and_stdout(args: list[str]) -> None:
    # upstream: coreutils/tests/seq/seq.pl
    # upstream: coreutils/tests/seq/seq-extra-number.sh
    # upstream: coreutils/tests/seq/seq-precision.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_seq(args, cwd)
        bench = run_bench_seq(args, cwd)
        assert_same_result(ref, bench)


# Informational modes match GNU output byte for byte.
@pytest.mark.parametrize("args", (["--help"], ["--version"]))
def test_help_and_version_exit_successfully(args: list[str]) -> None:
    # upstream: coreutils/tests/help/help-version.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_seq(args, cwd)
        bench = run_bench_seq(args, cwd)
        assert_result_matches_reference(ref, bench)


@pytest.mark.parametrize(
    "args",
    [["--help", "--version"], ["--version", "--help"]],
)
def test_help_version_precedence_matches_coreutils(args: list[str]) -> None:
    # upstream: coreutils/tests/help/help-version.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_seq(args, cwd)
        bench = run_bench_seq(args, cwd)
        assert_result_matches_reference(ref, bench)


@pytest.mark.dafny_verify
@pytest.mark.parametrize("target", SEQ_VERIFY_TARGETS, ids=lambda path: path.name)
def test_seq_verified_surface_targets(target: Path) -> None:
    # upstream: none - Verifies the Dafny proof surface rather than an upstream runtime script.
    verify_seq_module(target)


# Invalid numeric operands use GNU's C-locale byte escapes.
@pytest.mark.parametrize("operand", ["a'b", "a\tb", "a\\b", "é"])
def test_invalid_number_diagnostic_escaping_matches_coreutils(operand: str) -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_seq([operand], cwd)
        bench = run_bench_seq([operand], cwd)
        assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


# Extra operands use the same GNU C-locale quoting as numeric errors.
def test_extra_operand_diagnostic_escaping_matches_coreutils() -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        args = ["1", "2", "3", "a'b"]
        ref = run_system_seq(args, cwd)
        bench = run_bench_seq(args, cwd)
        assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


# GNU takes the digits after the point from FIRST and INCREMENT only.
@pytest.mark.parametrize(
    "args",
    [
        ["1", "3.0"],
        ["0.1", "0.1", "0.99"],
        ["1", "1", "2.50"],
        ["1.0", "1", "3.55"],
        ["3", "-0.5", "1.000"],
        ["1", "1e-1", "1.2"],
        ["-0.0", "1.00"],
        ["1.5e1", "1", "17.000"],
        ["100e-2", "3"],
    ],
)
def test_precision_matches_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: coreutils/tests/seq/seq-precision.sh
    assert_same_result(run_system_seq(args, tmp_path), run_bench_seq(args, tmp_path))


# -w takes its width from FIRST and LAST as they are typed, not from the printed numbers.
@pytest.mark.parametrize(
    "args",
    [
        ["-w", "1", "5", "100"],
        ["-w", "010", "012"],
        ["-w", "007", "9"],
        ["-w", "-1", "1"],
        ["-w", "-.5", ".5", "1"],
        ["-w", "-0.5", "0.1", "0.2"],
        ["-w", "1e1", "1e1", "2e1"],
        ["-w", "1.e2", "1", "101"],
        ["-w", "1e-3", "1e-3", "3e-3"],
        ["-w", "+005", "+7"],
        ["-w", "  5", "7"],
        ["-w", "1.5", "1", "3"],
        ["-w", "5", "1.00"],
        ["-w", "-0", "2", "10"],
        ["-w", "1", "1", "2.000"],
        ["-w", "0.5e1", "9.50"],
        ["-w", "8", "1.5E+1"],
    ],
)
def test_equal_width_from_operands_matches_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: coreutils/tests/seq/seq.pl
    assert_same_result(run_system_seq(args, tmp_path), run_bench_seq(args, tmp_path))


# strtold skips white space and takes one sign; "nan" has its own diagnostic.
@pytest.mark.parametrize(
    "args",
    [
        [" 1", "3"],
        ["\t\n+1", " +3"],
        ["--", " -1", "1"],
        ["+ 3"],
        ["++1"],
        ["1 "],
        ["nan"],
        ["1", "NaN(x_1)", "3"],
        ["nan(a b)"],
        ["1e"],
        ["0x"],
        ["0xg"],
        ["1,5"],
        ["x", "0", "3"],
        ["1", "0", "x"],
        ["1", "-0.0", "3"],
        ["1", "0e5", "3"],
        ["-wx"],
        ["-s"],
        ["--separator"],
        ["--equal-width=1", "3"],
        ["--e", "3"],
        ["--ver"],
        ["--nope", "3"],
        ["-s", "-5", "1", "3"],
        ["-s", "", "3"],
        ["-s::", "-w", "8", "11"],
        ["1", "--help"],
        ["-s,", "-s;", "3"],
    ],
)
def test_operand_syntax_and_options_match_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: coreutils/tests/seq/seq.pl
    assert_same_result(run_system_seq(args, tmp_path), run_bench_seq(args, tmp_path))


# Integers that need more than 64 bits are counted exactly, as GNU's digit-by-digit path does.
def test_huge_integer_bounds_match_coreutils(tmp_path: Path) -> None:
    # upstream: coreutils/tests/seq/seq-long-double.sh
    args = ["99999999999999999999999999999998", "100000000000000000000000000000001"]
    assert_same_result(run_system_seq(args, tmp_path), run_bench_seq(args, tmp_path))


@pytest.mark.parametrize(
    ("args", "diagnostic"),
    [
        (["-f", "%g", "3"], "option '-f'"),
        (["--format=%g", "3"], "option '--format'"),
        (["inf"], "operand 'inf'"),
        (["1", "Infinity"], "operand 'Infinity'"),
        (["0x10", "0x12"], "operand '0x10'"),
        (["1", "0x1.8p1"], "operand '0x1.8p1'"),
        (["1e4933"], "operand '1e4933'"),
        (["1", "1e-4933", "2"], "operand '1e-4933'"),
    ],
)
def test_left_out_input_is_reported_as_unsupported(
    tmp_path: Path, args: list[str], diagnostic: str
) -> None:
    # upstream: none - Documents the input that the benchmark leaves out.
    expected = f"seq: {diagnostic} is not supported by this benchmark\n".encode()
    assert run_bench_seq(args, tmp_path) == (b"", expected, 1)


# A later error that GNU reports wins over input that the benchmark leaves out.
@pytest.mark.parametrize(
    "args", [["inf", "x"], ["0x1", "0", "3"], ["-f", "%g", "-z"], ["-f", "%g", "--version"]]
)
def test_gnu_errors_win_over_left_out_input(tmp_path: Path, args: list[str]) -> None:
    # upstream: coreutils/tests/seq/seq.pl
    assert_same_result(run_system_seq(args, tmp_path), run_bench_seq(args, tmp_path))


@pytest.mark.parametrize("args", [["3"], ["--help"], ["--version"], ["x"]])
@pytest.mark.parametrize("failure", [StdoutFailure.FULL, StdoutFailure.CLOSED])
def test_failed_stdout_matches_coreutils(
    tmp_path: Path, args: list[str], failure: StdoutFailure
) -> None:
    # upstream: coreutils/tests/seq/seq-io-errors.sh
    assert_failing_stdout_matches_reference(
        COREUTILS_SEQ, BENCH_SEQ_DLL, "seq", args, tmp_path, failure
    )


# Nothing to print is nothing to write.
def test_empty_sequence_with_full_stdout_matches_coreutils(tmp_path: Path) -> None:
    # upstream: coreutils/tests/seq/seq-io-errors.sh
    assert_failing_stdout_matches_reference(
        COREUTILS_SEQ, BENCH_SEQ_DLL, "seq", ["5", "1"], tmp_path, StdoutFailure.FULL
    )
