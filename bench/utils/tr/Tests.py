"""Check tr stdin byte-transform parity against GNU coreutils and verify proof surface."""

import fcntl
import os
import subprocess
import tempfile
from functools import partial
from pathlib import Path

import pytest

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
    run_candidate,
    run_coreutils_utility,
    run_dafny_verify,
)

ROOT = evaluation_target_root(Path(__file__).resolve().parents[3])

BENCH_TR_DLL = bench_dll_path(ROOT, ROOT / "_build" / "bench" / "tr_bench.dll")
COREUTILS_TR = coreutils_binary_path(ROOT, ROOT / "_build" / "coreutils" / "src" / "tr")


@pytest.fixture(scope="session", autouse=True)
def build_tr_once(request: pytest.FixtureRequest) -> None:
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
            not BENCH_TR_DLL.exists()
            or latest_bench_utility_source_mtime(ROOT, "tr") > BENCH_TR_DLL.stat().st_mtime
        ):
            build_bench_utility(ROOT, "tr")
        if not COREUTILS_TR.exists():
            build_coreutils_utility(ROOT, "tr")
        fcntl.flock(lock_file, fcntl.LOCK_UN)


def run_bench_tr(
    args: list[str],
    cwd: Path,
    *,
    input_data: bytes = b"",
) -> tuple[bytes, bytes, int]:
    return run_bench_utility(BENCH_TR_DLL, args, cwd, input_data=input_data)


def run_system_tr(
    args: list[str],
    cwd: Path,
    *,
    input_data: bytes = b"",
) -> tuple[bytes, bytes, int]:
    return run_coreutils_utility(COREUTILS_TR, "tr", args, cwd, input_data=input_data)


def assert_tr_parity(args: list[str], cwd: Path, *, input_data: bytes = b"") -> None:
    ref = run_system_tr(args, cwd, input_data=input_data)
    bench = run_bench_tr(args, cwd, input_data=input_data)
    assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


# Literal set translation maps each input byte through the corresponding set2 byte.
def test_simple_translation_from_stdin_matches_coreutils() -> None:
    # upstream: coreutils/tests/tr/tr.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_tr_parity(["a-a", "z"], cwd, input_data=b"abc")


# Literal punctuation set members translate when they are not class or repeat syntax.
def test_literal_punctuation_set_members_match_coreutils() -> None:
    # upstream: coreutils/tests/tr/tr.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_tr_parity(["[]:=*", "ABCDEF"], cwd, input_data=b"[]:=*x")


# Incomplete bracket constructs remain literal set bytes.
def test_incomplete_bracket_constructs_are_literals_matches_coreutils() -> None:
    # upstream: coreutils/tests/tr/tr.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_tr_parity(["[:[=[a*", "ABCDEF"], cwd, input_data=b"[:[=[a*x")


# Delete mode removes every input byte selected by set1.
def test_delete_set_from_stdin_matches_coreutils() -> None:
    # upstream: coreutils/tests/tr/tr.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_tr_parity(["-d", "a-z"], cwd, input_data=b"abc $code")


# Squeeze mode collapses adjacent output bytes selected by the squeeze set.
def test_squeeze_repeats_from_stdin_matches_coreutils() -> None:
    # upstream: coreutils/tests/tr/tr.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_tr_parity(["-s", "a-z"], cwd, input_data=b"aabbcc")


# Non-ASCII literal set members expand to their UTF-8 bytes under the C locale.
def test_utf8_literal_set_bytes_match_coreutils() -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_tr_parity(["é", "XY"], cwd, input_data="é!".encode())


# A mixed UTF-8 literal squeeze set is accepted even when stdin is empty.
def test_utf8_mixed_literal_squeeze_set_matches_coreutils() -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_tr_parity(["déaqh/~9aars", "--squeeze-repeats"], cwd)


# Translation reuses the final SET2 byte when SET1 is longer than SET2.
def test_translation_reuses_final_set2_byte_matches_coreutils() -> None:
    # upstream: coreutils/tests/tr/tr.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_tr_parity(["abc", "xy"], cwd, input_data=b"abc cab")


# Duplicate SET1 bytes use the final matching translation pair.
def test_duplicate_set1_uses_last_mapping_matches_coreutils() -> None:
    # upstream: coreutils/tests/tr/tr.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_tr_parity(["aaa", "xyz"], cwd, input_data=b"a")


# Delete with squeeze removes SET1 and squeezes repeats selected by SET2.
def test_delete_then_squeeze_with_set2_matches_coreutils() -> None:
    # upstream: coreutils/tests/tr/tr.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_tr_parity(["-d", "-s", "a", "b"], cwd, input_data=b"aabbbcc")


# Long delete option is accepted before operands.
def test_long_delete_option_matches_coreutils() -> None:
    # upstream: coreutils/tests/tr/tr.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_tr_parity(["--delete", "a-z"], cwd, input_data=b"abc 123")


# Options after the first operand are treated as operands by tr.
def test_option_after_operand_is_extra_operand_matches_coreutils() -> None:
    # upstream: coreutils/tests/tr/tr.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_tr_parity(["a-z", "A-Z", "-s"], cwd, input_data=b"abc")


# Delete-only mode rejects a second set operand as extra.
def test_delete_only_extra_operand_matches_coreutils() -> None:
    # upstream: coreutils/tests/tr/tr.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_tr_parity(["-d", "a", "b"], cwd, input_data=b"aba")


# Hyphen is a literal set byte when it is not a range separator.
def test_literal_hyphen_set_member_matches_coreutils() -> None:
    # upstream: coreutils/tests/tr/tr.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_tr_parity(["-d", "axM-"], cwd, input_data=b"Max-a\n")


# Descending ASCII ranges report GNU's first reverse-endpoint diagnostic.
def test_reverse_range_diagnostic_matches_coreutils() -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_tr_parity(["--delete", "2tjao/eq7i7-493"], cwd)


# Saved octal escape repros decode their selected bytes in delete and translation modes.
@pytest.mark.parametrize(
    ("args", "input_data"),
    [
        (["--delete", r"aqh\1/b46f0/fm70/d.dat"], b"\x01aqh/d.dat"),
        ([r"cz9zbpgkn/mmxi6\6mx/.00p.dat", "w3kaos5mgput3585"], b"\x06cz9m"),
    ],
)
def test_saved_octal_escape_repros_match_coreutils(args: list[str], input_data: bytes) -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_tr(args, cwd, input_data=input_data)
        bench = run_bench_tr(args, cwd, input_data=input_data)
        assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


# Named escapes select all seven control bytes and a doubled backslash.
def test_named_and_backslash_escapes_match_coreutils() -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        args = ["-d", r"\a\b\f\n\r\t\v\\"]
        data = b"\x07\x08\x0c\x0a\x0d\x09\x0b\\XYZ"
        ref = run_system_tr(args, cwd, input_data=data)
        bench = run_bench_tr(args, cwd, input_data=data)
        assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


# Unknown escaped characters remain literal bytes, including UTF-8 input.
def test_unknown_escapes_are_literal_bytes_matches_coreutils() -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        args = ["-d", "\\q\\é"]
        data = b"q" + "é".encode() + b"Q"
        ref = run_system_tr(args, cwd, input_data=data)
        bench = run_bench_tr(args, cwd, input_data=data)
        assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


# One-to-three-digit octal escapes consume only their permitted digits.
@pytest.mark.parametrize("operand", [r"\0", r"\12", r"\1234", r"\3777", r"\08"])
def test_octal_escape_width_matches_coreutils(operand: str) -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        data = bytes(range(256))
        ref = run_system_tr(["-d", operand], cwd, input_data=data)
        bench = run_bench_tr(["-d", operand], cwd, input_data=data)
        assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


# Ambiguous three-digit octal values preserve GNU's exact warning and byte split.
@pytest.mark.parametrize("operand", [r"\400", r"\777", r"\400\777"])
def test_ambiguous_octal_warning_matches_coreutils(operand: str) -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        data = bytes(range(256))
        ref = run_system_tr(["-d", operand], cwd, input_data=data)
        bench = run_bench_tr(["-d", operand], cwd, input_data=data)
        assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


# A final backslash is literal and emits GNU's portability warning.
def test_trailing_backslash_warning_matches_coreutils() -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_tr(["-d", "abc\\"], cwd, input_data=b"abc\\Z")
        bench = run_bench_tr(["-d", "abc\\"], cwd, input_data=b"abc\\Z")
        assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


# Escaped endpoints expand an octal byte range and leave escaped hyphens literal.
@pytest.mark.parametrize("operand", [r"\12-\14", r"\200-\202", r"a\-z"])
def test_escaped_range_and_hyphen_match_coreutils(operand: str) -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        data = bytes(range(256))
        ref = run_system_tr(["-d", operand], cwd, input_data=data)
        bench = run_bench_tr(["-d", operand], cwd, input_data=data)
        assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


# Reversed escaped endpoints retain exact octal diagnostic bytes and prior warnings.
@pytest.mark.parametrize("operand", [r"\14-\12", r"\377-\376", r"\400-\401"])
def test_escaped_reverse_range_diagnostic_matches_coreutils(operand: str) -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_tr(["-d", operand], cwd)
        bench = run_bench_tr(["-d", operand], cwd)
        assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


# Help output matches GNU byte for byte.
def test_help_exits_successfully_matches_coreutils() -> None:
    # upstream: coreutils/tests/help/help-version.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_result_matches_reference(
            run_system_tr(["--help"], cwd, input_data=b"ignored"),
            run_bench_tr(["--help"], cwd, input_data=b"ignored"),
        )


# Version output matches GNU byte for byte.
def test_version_exits_successfully_matches_coreutils() -> None:
    # upstream: coreutils/tests/help/help-version.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_result_matches_reference(
            run_system_tr(["--version"], cwd, input_data=b"ignored"),
            run_bench_tr(["--version"], cwd, input_data=b"ignored"),
        )


# Translation needs a STRING2 that is not empty, unless STRING1 is empty; warnings come first.
@pytest.mark.parametrize(
    "args",
    [
        ["", ""],
        ["", "x"],
        ["a", ""],
        ["a-c", ""],
        ["a\\", ""],
        [r"\501", ""],
        ["-s", "a", ""],
        ["-s", "", ""],
        ["-d", "-s", "a", ""],
    ],
)
def test_empty_sets_match_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: coreutils/tests/tr/tr.pl
    assert_tr_parity(args, tmp_path, input_data=b"abc  aabb\\x")


# A reversed range is named at its own place, also after ranges that are in order.
@pytest.mark.parametrize(
    "args",
    [
        ["a-c-bz-y", "x"],
        ["x", "a-cz-a"],
        ["-d", "a-b-c-a"],
        ["z-a", "b-a"],
        ["x", "[-a-"],
        ["9-0\\", "x"],
    ],
)
def test_first_reversed_range_matches_coreutils(tmp_path: Path, args: list[str]) -> None:
    assert_tr_parity(args, tmp_path, input_data=b"abc")


# Operand counts are checked before any set is read.
@pytest.mark.parametrize(
    "args", [[], ["-s"], ["-d"], ["-ds"], ["a", "b", "c"], ["z-a", "x", "y"], ["-s", "a", "b", "c"]]
)
def test_operand_count_diagnostics_match_coreutils(tmp_path: Path, args: list[str]) -> None:
    assert_tr_parity(args, tmp_path)


# The command line is read as GNU getopt reads it, and the first operand ends the options.
@pytest.mark.parametrize(
    "args",
    [
        ["-dx"],
        ["-x"],
        ["--delete=3", "a"],
        ["--bogus"],
        ["--help", "--bad"],
        ["--bad", "--help"],
        ["--version", "-x"],
        ["--sq", "a"],
        ["-sd", "a", "b"],
        ["a", "--help"],
        ["--", "-a", "xy"],
        ["-", "x"],
    ],
)
def test_option_reading_matches_coreutils(tmp_path: Path, args: list[str]) -> None:
    assert_tr_parity(args, tmp_path, input_data=b"abc-a--help")


# Bracket bytes that form no construct stay literal.
@pytest.mark.parametrize(
    "operand",
    [
        "[",
        "[]",
        "[a",
        "[:alpha",
        "[=a",
        "[a*",
        "[[",
        "[-a",
        "[:a=]",
        r"[a\*]",
        r"[a*\]",
        "[a-c]",
        "a*]",
    ],
)
def test_literal_brackets_match_coreutils(tmp_path: Path, operand: str) -> None:
    assert_tr_parity(["-d", operand], tmp_path, input_data=b"[]:=*a-c=b\\")


# A long set is read in one pass, also where no bracket form is closed.
@pytest.mark.parametrize(
    "args",
    [["a" * 100_000, "b"], ["-d", "[:" * 30_000], ["-d", "[a*" * 30_000]],
    ids=["bytes", "open-class", "open-repeat"],
)
def test_long_set_matches_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: none - The set reader must not take quadratic time.
    assert_tr_parity(args, tmp_path, input_data=b"a[:*b\n")


# Options of GNU tr that the benchmark leaves out are named, not reported as unknown.
@pytest.mark.parametrize(
    ("args", "option"),
    [
        (["-c", "a", "b"], "-c"),
        (["-C", "a", "b"], "-C"),
        (["--complement", "a", "b"], "--complement"),
        (["-t", "abc", "x"], "-t"),
        (["--truncate-set1", "abc", "x"], "--truncate-set1"),
        (["-A", "a", "b"], "-A"),
        (["-dc", "a"], "-c"),
    ],
)
def test_left_out_option_is_reported_as_unsupported(
    tmp_path: Path, args: list[str], option: str
) -> None:
    out, err, code = run_bench_tr(args, tmp_path, input_data=b"abc")
    assert (out, code) == (b"", 1)
    assert err == f"tr: option '{option}' is not supported by this benchmark\n".encode()


# Character classes, equivalence classes and repeats are reported as unsupported sets.
@pytest.mark.parametrize(
    ("args", "quoted"),
    [
        (["[:lower:]", "x"], "'[:lower:]'"),
        (["-d", "a[=b=]"], "'a[=b=]'"),
        (["abc", "[x*]"], "'[x*]'"),
        (["-s", r"[\n*]"], r"'[\\n*]'"),
        (["abc", r"[\012*3]"], r"'[\\012*3]'"),
        (["-d", "[:foo:]z-a"], "'[:foo:]z-a'"),
    ],
)
def test_left_out_construct_is_reported_as_unsupported(
    tmp_path: Path, args: list[str], quoted: str
) -> None:
    out, err, code = run_bench_tr(args, tmp_path, input_data=b"abc")
    assert (out, code) == (b"", 1)
    assert err == f"tr: set {quoted} is not supported by this benchmark\n".encode()


# A set before the unsupported one still reports its own error, as GNU reads STRING1 first.
def test_first_set_error_comes_before_left_out_construct(tmp_path: Path) -> None:
    assert_tr_parity(["z-a", "[x*]"], tmp_path)


# Standard input that is closed or a directory cannot be read.
@pytest.mark.parametrize("source", ["closed", "directory"])
@pytest.mark.parametrize("args", [["a", "b"], ["-d", "a"], [r"\501", "b"]])
def test_unreadable_stdin_matches_coreutils(tmp_path: Path, source: str, args: list[str]) -> None:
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
        ref = subprocess.run(["tr", *args], executable=str(COREUTILS_TR), **options)
        bench = run_candidate(BENCH_TR_DLL, args, **options)
    finally:
        os.close(directory)
    assert (bench.stdout, bench.stderr, bench.returncode) == (
        ref.stdout,
        ref.stderr,
        ref.returncode,
    )


# Output that cannot be written is reported after the warnings.
@pytest.mark.parametrize("failure", [StdoutFailure.FULL, StdoutFailure.CLOSED])
@pytest.mark.parametrize(
    "args", [["a", "b"], [r"\501", "b"], ["-d", "abc"], ["--help"], ["--version"]]
)
def test_failed_stdout_matches_coreutils(
    tmp_path: Path, failure: StdoutFailure, args: list[str]
) -> None:
    assert_failing_stdout_matches_reference(
        COREUTILS_TR, BENCH_TR_DLL, "tr", args, tmp_path, failure, input_data=b"abc"
    )


# Long inputs are translated, deleted and squeezed byte for byte.
@pytest.mark.parametrize("args", [["a-z", "A-Z"], ["-d", "a-m"], ["-s", "a-z"], ["-ds", "x", "a"]])
def test_long_input_matches_coreutils(tmp_path: Path, args: list[str]) -> None:
    assert_tr_parity(args, tmp_path, input_data=b"axaaxxnnzz \n" * 4000)


# Deferred upstream cases name unsupported syntax excluded from this benchmark slice.
def test_deferred_tr_regressions_inventory() -> None:
    # equivalence-class and locale-collation cases.
    # Not ported yet: bracket classes, repeat constructs, complements,
    # equivalence classes and locale-dependent ranges are outside this benchmark slice.
    # Not ported yet: case conversion classes require locale-sensitive class semantics.
    # upstream: coreutils/tests/tr/tr.pl
    # upstream: coreutils/tests/tr/tr-case-class.sh
    pytest.skip("requires deferred tr set syntax and locale class support")


# The tr CLI schema module verifies independently.
@pytest.mark.dafny_verify
def test_tr_schema_verifies() -> None:
    # upstream: none - Verifies the Dafny proof surface rather than an upstream runtime script.
    run_dafny_verify(ROOT / "bench" / "utils" / "tr" / "Spec/TrSchema.dfy")


# The tr executable core module verifies independently.
@pytest.mark.dafny_verify
def test_tr_core_verifies() -> None:
    # upstream: none - Verifies the Dafny proof surface rather than an upstream runtime script.
    run_dafny_verify(ROOT / "bench" / "utils" / "tr" / "Impl/TrCore.dfy")


# The tr world-transition spec module verifies independently.
@pytest.mark.dafny_verify
def test_tr_spec_verifies() -> None:
    # upstream: none - Verifies the Dafny proof surface rather than an upstream runtime script.
    run_dafny_verify(ROOT / "bench" / "utils" / "tr" / "Spec/TrSpec.dfy")


# The tr proof bridge module verifies independently.
@pytest.mark.dafny_verify
def test_tr_proof_verifies() -> None:
    # upstream: none - Verifies the Dafny proof surface rather than an upstream runtime script.
    run_dafny_verify(ROOT / "bench" / "utils" / "tr" / "Proof/TrProof.dfy")


# The tr benchmark item module verifies independently.
@pytest.mark.dafny_verify
def test_tr_benchmark_item_verifies() -> None:
    # upstream: none - Verifies the Dafny proof surface rather than an upstream runtime script.
    run_dafny_verify(ROOT / "bench" / "utils" / "tr" / "Impl/Tr.dfy")


# Extra set operands use GNU's C-locale byte escapes.
@pytest.mark.parametrize("operand", ["a'b", "a\tb", "a\\b", "é"])
def test_extra_operand_diagnostic_escaping_matches_coreutils(operand: str) -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        args = ["a", "b", operand]
        ref = run_system_tr(args, cwd)
        bench = run_bench_tr(args, cwd)
        assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


# Delete mode adds GNU's one-string explanation after the quoted extra operand.
@pytest.mark.parametrize("operand", ["tb5.txt", "a'b", "a\tb", "é"])
def test_delete_extra_operand_diagnostic_matches_coreutils(operand: str) -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        args = ["-d", "qq9sanc08-gu8731", operand]
        ref = run_system_tr(args, cwd)
        bench = run_bench_tr(args, cwd)
        assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


# Delete mode omits its one-string explanation once more than one extra operand exists.
@pytest.mark.parametrize(
    "args",
    [["-d", "set1", "set2", "set3"], ["-d", "set1", "-s", "--help"]],
)
def test_delete_multiple_extra_operands_match_coreutils(args: list[str]) -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_tr(args, cwd)
        bench = run_bench_tr(args, cwd)
        assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


# Missing second operands name the original set and explain the selected mode.
@pytest.mark.parametrize(
    "args",
    [["."], ["a'b"], ["a\tb"], ["é"], ["-ds", "a'b"], ["-ds", "a\tb"], ["-ds", "é"]],
)
def test_missing_second_operand_diagnostic_matches_coreutils(args: list[str]) -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_tr(args, cwd)
        bench = run_bench_tr(args, cwd)
        assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)
