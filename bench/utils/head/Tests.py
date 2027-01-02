"""Check head line and byte selection parity against GNU coreutils and verify proof surface."""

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

BENCH_HEAD_DLL = bench_dll_path(ROOT, ROOT / "_build" / "bench" / "head_bench.dll")
COREUTILS_HEAD = coreutils_binary_path(ROOT, ROOT / "_build" / "coreutils" / "src" / "head")
HEAD_VERIFY_TARGETS = [
    ROOT / "bench" / "utils" / "head" / "Spec/HeadSchema.dfy",
    ROOT / "bench" / "utils" / "head" / "Impl/HeadCore.dfy",
    ROOT / "bench" / "utils" / "head" / "Spec/HeadSpec.dfy",
    ROOT / "bench" / "utils" / "head" / "Proof/HeadProof.dfy",
    ROOT / "bench" / "utils" / "head" / "Impl/Head.dfy",
]


@pytest.fixture(scope="session", autouse=True)
def build_head_once(request: pytest.FixtureRequest) -> None:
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
            not BENCH_HEAD_DLL.exists()
            or latest_bench_utility_source_mtime(ROOT, "head") > BENCH_HEAD_DLL.stat().st_mtime
        ):
            build_bench_utility(ROOT, "head")
        if not COREUTILS_HEAD.exists():
            build_coreutils_utility(ROOT, "head")
        fcntl.flock(lock_file, fcntl.LOCK_UN)


def run_bench_head(
    args: list[str],
    cwd: Path,
    *,
    input_data: bytes = b"",
) -> tuple[bytes, bytes, int]:
    return run_bench_utility(BENCH_HEAD_DLL, args, cwd, input_data=input_data)


def run_system_head(
    args: list[str],
    cwd: Path,
    *,
    input_data: bytes = b"",
) -> tuple[bytes, bytes, int]:
    return run_coreutils_utility(COREUTILS_HEAD, "head", args, cwd, input_data=input_data)


def assert_head_parity(args: list[str], cwd: Path, *, input_data: bytes = b"") -> None:
    ref = run_system_head(args, cwd, input_data=input_data)
    bench = run_bench_head(args, cwd, input_data=input_data)
    assert_result_matches_reference(ref, bench)


@pytest.mark.parametrize(
    "payload",
    [
        b"",
        b"a",
        b"\n",
        b"a\n",
        b"1\n2\n3\n4\n5\n6\n7\n8\n9\n0\n",
        b"1\n2\n3\n4\n5\n6\n7\n8\n9\n0\nb\n",
    ],
)
def test_stdin_default_first_ten_lines_match_coreutils(payload: bytes) -> None:
    # upstream: coreutils/tests/head/head.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_head_parity([], cwd, input_data=payload)


def test_single_file_default_first_ten_lines_match_coreutils() -> None:
    # upstream: coreutils/tests/head/head.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        _ = (cwd / "input.txt").write_bytes(b"1\n2\n3\n4\n5\n6\n7\n8\n9\n0\nb\n")

        assert_head_parity(["input.txt"], cwd)


def test_file_and_stdin_operands_with_headers_match_coreutils() -> None:
    # upstream: coreutils/tests/head/head.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        _ = (cwd / "first.txt").write_bytes(b"file-a\nfile-b\n")
        _ = (cwd / "second.txt").write_bytes(b"tail-a\ntail-b\n")

        assert_head_parity(
            ["first.txt", "-", "second.txt"],
            cwd,
            input_data=b"stdin-a\nstdin-b\n",
        )


def test_repeated_dash_consumes_stdin_once_match_coreutils() -> None:
    # upstream: coreutils/tests/head/head.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_head_parity(["-n", "2", "-", "-"], cwd, input_data=b"a\nb\nc\n")


@pytest.mark.parametrize(
    "args",
    [
        ["first.txt", "second.txt"],
        ["--quiet", "first.txt", "second.txt"],
        ["--silent", "first.txt", "second.txt"],
        ["--verbose", "first.txt"],
    ],
)
def test_header_modes_match_coreutils(args: list[str]) -> None:
    # upstream: coreutils/tests/head/head.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        _ = (cwd / "first.txt").write_bytes(b"a\nb\n")
        _ = (cwd / "second.txt").write_bytes(b"c\nd\n")

        assert_head_parity(args, cwd)


@pytest.mark.parametrize(
    "args",
    [
        ["-n", "2", "input.txt"],
        ["--lines=2", "input.txt"],
        ["-n", "0", "input.txt"],
        ["-n", "08", "input.txt"],
        ["--lines=-1", "input.txt"],
        ["-n", "-0", "input.txt"],
    ],
)
def test_line_count_options_match_coreutils(args: list[str]) -> None:
    # upstream: coreutils/tests/head/head.pl
    # upstream: coreutils/tests/head/head-elide-tail.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        _ = (cwd / "input.txt").write_bytes(b"a\nb\nc\nd")

        assert_head_parity(args, cwd)


@pytest.mark.parametrize(
    "args",
    [
        ["-c", "3", "input.bin"],
        ["--bytes=3", "input.bin"],
        ["-c", "0", "input.bin"],
        ["-c", "08", "input.bin"],
        ["--bytes=-2", "input.bin"],
        ["-c", "-0", "input.bin"],
    ],
)
def test_byte_count_options_match_coreutils(args: list[str]) -> None:
    # upstream: coreutils/tests/head/head.pl
    # upstream: coreutils/tests/head/head-elide-tail.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        _ = (cwd / "input.bin").write_bytes(b"abcdefghij")

        assert_head_parity(args, cwd)


# Obsolete first-option line counts select the requested decimal line prefix.
def test_legacy_line_count_first_option_matches_coreutils() -> None:
    # upstream: coreutils/tests/head/head.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_head_parity(["-08"], cwd, input_data=b"\n" * 12)


# Obsolete first-option byte counts match GNU's documented legacy forms.
@pytest.mark.parametrize("args", [["-1c"], ["-2b"], ["-1k"]])
def test_legacy_byte_count_first_option_matches_coreutils(args: list[str]) -> None:
    # upstream: coreutils/tests/head/head.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        payload = b"".join(f"{i}\n".encode() for i in range(601))
        assert_head_parity(args, cwd, input_data=payload)


# Obsolete first-option header suffixes match GNU quiet and verbose behavior.
@pytest.mark.parametrize("args", [["-1q", "first.txt", "second.txt"], ["-1v", "first.txt"]])
def test_legacy_header_suffixes_first_option_match_coreutils(args: list[str]) -> None:
    # upstream: none - Documents GNU head obsolete first-option suffix behavior.
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        _ = (cwd / "first.txt").write_bytes(b"a\nb\n")
        _ = (cwd / "second.txt").write_bytes(b"c\nd\n")

        assert_head_parity(args, cwd)


# Multiplier suffixes on modern count options use GNU finite stream semantics.
def test_multiplier_count_suffixes_match_coreutils() -> None:
    # upstream: coreutils/tests/head/head.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        _ = (cwd / "input.bin").write_bytes(b"x" * 1500)

        assert_head_parity(["-c", "2b", "input.bin"], cwd)


# Zero-terminated line mode treats NUL as the record delimiter.
def test_zero_terminated_first_records_match_coreutils() -> None:
    # upstream: coreutils/tests/head/head.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_head_parity(["-z", "-n", "2"], cwd, input_data=b"a\0b\0c\0")


# Negative zero-terminated line mode elides records from the end.
def test_zero_terminated_all_but_last_record_matches_coreutils() -> None:
    # upstream: coreutils/tests/head/head.pl
    # upstream: coreutils/tests/head/head-elide-tail.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_head_parity(["--zero-terminated", "-n", "-1"], cwd, input_data=b"a\0b\0c\0")


def test_missing_file_continues_to_later_operand_match_coreutils() -> None:
    # upstream: coreutils/tests/head/head.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        _ = (cwd / "input.txt").write_bytes(b"ok\n")

        assert_head_parity(["missing.txt", "input.txt"], cwd)


def test_missing_file_with_space_operand_quotes_diagnostic_matches_coreutils() -> None:
    # upstream: coreutils/tests/head/head.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        args = ["a b"]
        ref = run_system_head(args, cwd)
        bench = run_bench_head(args, cwd)
        assert_result_matches_reference(
            ref,
            bench,
            ignore_stderr_when_exit_nonzero=False,
        )


@pytest.mark.parametrize("args", [["-n", "1", "dir"], ["-n", "-1", "dir"], ["-c", "1", "dir"]])
def test_directory_operand_diagnostic_matches_coreutils(args: list[str]) -> None:
    # upstream: coreutils/tests/misc/read-errors.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        (cwd / "dir").mkdir()
        ref = run_system_head(args, cwd)
        bench = run_bench_head(args, cwd)
        assert_result_matches_reference(
            ref,
            bench,
            ignore_stderr_when_exit_nonzero=False,
        )


@pytest.mark.parametrize("args", [["-n", "bad"], ["--bytes=nope"]])
def test_invalid_count_diagnostic_matches_coreutils(args: list[str]) -> None:
    # upstream: coreutils/tests/head/head.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_head(args, cwd)
        bench = run_bench_head(args, cwd)
        assert_result_matches_reference(
            ref,
            bench,
            ignore_stderr_when_exit_nonzero=False,
        )


# Earlier invalid counts are reported before a later missing option value.
def test_invalid_count_before_missing_value_matches_coreutils() -> None:
    # upstream: none - Adds head diagnostic ordering parity for invalid and missing count values.
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_head(["-q", "-n", "-z", "--lines"], cwd)
        bench = run_bench_head(["-q", "-n", "-z", "--lines"], cwd)
        assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


def test_help_and_version_exit_successfully() -> None:
    # upstream: coreutils/tests/help/help-version.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        for args in (["--help"], ["--version"]):
            ref = run_system_head(args, cwd)
            bench = run_bench_head(args, cwd)
            assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


def test_deferred_head_regressions_inventory() -> None:
    # Not ported: `head -z -n-1 /dev/zero` in write-errors.sh. head reads every
    # input completely before it prints, so an endless input does not end.
    # Not ported: head-c shell sequencing, stdin file offsets shared between
    # commands, memory limits for huge negative byte counts, procfs/sysfs
    # quasi-seekable files and the descriptor position after `head` exits.
    # Not ported: large seekable-file positioning and `---presume-input-pipe`,
    # which is refused as unsupported.
    # Not ported: closed pipes and injected EIO in io-errors.sh and
    # head-write-error.sh.
    # upstream: coreutils/tests/head/head-c.sh
    # upstream: coreutils/tests/head/head-elide-tail.pl
    # upstream: coreutils/tests/head/head-pos.sh
    # upstream: coreutils/tests/head/head-write-error.sh
    # upstream: coreutils/tests/misc/io-errors.sh
    # upstream: coreutils/tests/misc/write-errors.sh
    pytest.skip("requires deferred head options or unmodeled host effects")


@pytest.mark.dafny_verify
@pytest.mark.parametrize("target", HEAD_VERIFY_TARGETS)
def test_head_verified_surface_targets(target: Path) -> None:
    # upstream: none - Verifies the Dafny proof surface rather than an upstream runtime script.
    run_dafny_verify(target)


# Invalid counts use GNU's C-locale byte quoting.
@pytest.mark.parametrize("value", ["x'y", "é"])
def test_escape_audit_invalid_count(value: str) -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_head(["-n", value], cwd)
        bench = run_bench_head(["-n", value], cwd)
        assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


# File-open errors use GNU's always-quoted shell rendering.
@pytest.mark.parametrize("path", ["x'y", "x;y", "é"])
def test_escape_audit_missing_file(path: str) -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        ref = run_system_head([path], cwd)
        bench = run_bench_head([path], cwd)
        assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


def assert_exact_parity(args: list[str], cwd: Path, *, input_data: bytes = b"") -> None:
    ref = run_system_head(args, cwd, input_data=input_data)
    bench = run_bench_head(args, cwd, input_data=input_data)
    assert bench == ref


def write_count_fixture(cwd: Path) -> None:
    (cwd / "a").write_bytes(b"a1\na2\na3\n")
    (cwd / "b").write_bytes(b"b1\nb2")
    (cwd / "big").write_bytes(b"0123456789\n" * 300)
    (cwd / "d").mkdir()


# Counts follow gnulib: white space and "+" before the digits, the multipliers and quiet overflow.
@pytest.mark.parametrize(
    "count",
    [
        " 2",
        "+2",
        "-+2",
        "- 1",
        "010",
        "1mB",
        "1kiB",
        "1KD",
        "1KiB",
        "b",
        "K",
        "-K",
        "0Q",
        "18446744073709551616",
        "99999999999999999999Q",
        "",
        "1c",
        "1w",
        "0x1",
        " -1",
        "--",
    ],
)
def test_count_forms_match_coreutils(tmp_path: Path, count: str) -> None:
    # upstream: coreutils/tests/head/head.pl
    write_count_fixture(tmp_path)
    assert_exact_parity(["-n", count, "a"], tmp_path)
    assert_exact_parity(["-c", count, "big"], tmp_path)


# A count of zero, or "all but" the largest count, reads nothing, so a directory is no error.
@pytest.mark.parametrize(
    "args",
    [
        ["-n0", "d"],
        ["-c0", "d"],
        ["-n", "-18446744073709551615", "a", "d"],
        ["-c", "-18446744073709551615", "d"],
        ["-n", "-18446744073709551614", "d"],
        ["-n0", "-v", "d"],
        ["-n", "0", "a", "d", "b"],
        ["-n", "0", "nofile"],
    ],
)
def test_zero_counts_match_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: coreutils/tests/head/head.pl
    write_count_fixture(tmp_path)
    assert_exact_parity(args, tmp_path)


# Every input that can be opened gets its header, also if reading it fails.
@pytest.mark.parametrize(
    "args", [["-v", "d"], ["a", "d", "a"], ["d", "a"], ["nofile", "a", "nofile"]]
)
def test_headers_of_unreadable_inputs_match_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: coreutils/tests/misc/read-errors.sh
    write_count_fixture(tmp_path)
    assert_exact_parity(args, tmp_path)


# The old form -NUM[bkmclqvz] counts only as the first argument.
@pytest.mark.parametrize(
    "args",
    [
        ["-2", "a"],
        ["-1c", "a"],
        ["-1k", "big"],
        ["-2v", "a"],
        ["-2q", "a", "b"],
        ["-2qv", "a"],
        ["-2q", "-v", "a"],
        ["-2v", "-q", "a"],
        ["-5bl", "a"],
        ["-2bl", "big"],
        ["-3ck", "big"],
        ["-1zq", "a"],
        ["-1", "-n", "2", "a"],
        ["-1c", "-n", "1", "a"],
        ["-0", "-v", "a"],
        ["-99999999999999999999", "a"],
        ["-1x", "--help"],
        ["--help", "-5"],
        ["-q", "-5", "a"],
        ["-5", "-n", "1", "a"],
        ["-n", "5", "-1", "a"],
        ["-n1", "-5", "--help"],
    ],
)
def test_old_count_forms_match_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: coreutils/tests/head/head.pl
    write_count_fixture(tmp_path)
    assert_exact_parity(args, tmp_path)


# A bad count ends the run at once; --help before it wins.
@pytest.mark.parametrize(
    "args",
    [
        ["-n", "x", "--help"],
        ["--help", "-n", "x"],
        ["--version", "-n", "x"],
        ["--quiet=3"],
        ["--he"],
        ["--v"],
        ["--ver"],
        ["---presume-input-pipe", "--help"],
        ["-n", "x", "--bogus"],
        ["-c", "1z", "-Z"],
        ["-n", "1", "-n", "x", "-n"],
        ["-c", "99999999999999999999999", "--bogus"],
        ["-1x", "--bogus"],
        ["-n", "-", "--bogus"],
        ["-n", "1", "--bogus"],
        ["--bogus", "-n", "x"],
        ["-Z", "--help"],
    ],
)
def test_early_exits_match_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: coreutils/tests/misc/usage_vs_getopt.sh
    assert_exact_parity(args, tmp_path)


def test_presume_input_pipe_is_unsupported(tmp_path: Path) -> None:
    # upstream: none - The option is declared and refused, as the scope says.
    stdout, stderr, exit_code = run_bench_head(["---presume-input-pipe"], tmp_path)
    assert (stdout, exit_code) == (b"", 1)
    assert stderr == b"head: option '---presume-input-pipe' is not supported by this benchmark\n"


# Long count texts and many operands do not exhaust the stack.
def test_long_count_texts_match_coreutils(tmp_path: Path) -> None:
    # upstream: none - Guards the loops that read counts and operands.
    write_count_fixture(tmp_path)
    assert_exact_parity(["-n", "1" * 30000, "a"], tmp_path)
    assert_exact_parity(["-n", " " * 30000 + "1", "a"], tmp_path)
    assert_exact_parity(["-" + "1" * 30000, "a"], tmp_path)
    assert_exact_parity(["-1" + "q" * 30000, "a", "b"], tmp_path)
    assert_exact_parity(["a"] * 3000, tmp_path)


@pytest.mark.parametrize(
    "args",
    [
        ["a"],
        ["-v", "-"],
        ["-n0", "-"],
        ["-c0", "-"],
        ["-n", "-1"],
        ["-c", "-1", "-", "a"],
        ["-v", "-", "a"],
        ["a", "-", "b"],
        ["-n", "-99999999999999999999"],
    ],
)
def test_closed_standard_input_matches_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: coreutils/tests/misc/close-stdout.sh
    write_count_fixture(tmp_path)
    options: dict = {
        "cwd": tmp_path,
        "env": parity_env(),
        "stdout": subprocess.PIPE,
        "stderr": subprocess.PIPE,
        "check": False,
        "timeout": BENCH_COMMAND_TIMEOUT_SEC,
        "preexec_fn": partial(os.close, 0),
    }
    ref = subprocess.run(["head", *args], executable=str(COREUTILS_HEAD), **options)
    bench = run_candidate(BENCH_HEAD_DLL, args, **options)
    assert (bench.stdout, bench.stderr, bench.returncode) == (
        ref.stdout,
        ref.stderr,
        ref.returncode,
    )


# A rejected write is reported at the end of the run, without its reason if a read failed before it.
@pytest.mark.parametrize("failure", [StdoutFailure.FULL, StdoutFailure.CLOSED])
@pytest.mark.parametrize(
    "args",
    [
        ["a"],
        ["a", "d"],
        ["nofile", "a", "nofile"],
        ["-n0", "-v", "a"],
        ["-n0", "a"],
        ["--help"],
        ["--version"],
        ["-n", "x"],
        ["-1x"],
    ],
)
def test_failing_stdout_matches_coreutils(
    tmp_path: Path, args: list[str], failure: StdoutFailure
) -> None:
    # upstream: coreutils/tests/misc/write-errors.sh
    write_count_fixture(tmp_path)
    assert_failing_stdout_matches_reference(
        COREUTILS_HEAD, BENCH_HEAD_DLL, "head", args, tmp_path, failure
    )
