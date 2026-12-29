"""Check csplit numeric split parity and verify its Dafny proof surface."""

from __future__ import annotations

import fcntl
import os
import re
import resource
import signal
import stat
import subprocess
import tempfile
from pathlib import Path

import pytest

from tools.execution import run_candidate
from tools.test_support import (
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

BENCH_CSPLIT_DLL = bench_dll_path(ROOT, ROOT / "_build" / "bench" / "csplit_bench.dll")
COREUTILS_CSPLIT = coreutils_binary_path(ROOT, ROOT / "_build" / "coreutils" / "src" / "csplit")
CSPLIT_VERIFY_TARGETS = [
    ROOT / "bench" / "utils" / "csplit" / "Spec/CsplitSchema.dfy",
    ROOT / "bench" / "utils" / "csplit" / "Impl/CsplitCore.dfy",
    ROOT / "bench" / "utils" / "csplit" / "Spec/CsplitSpec.dfy",
    ROOT / "bench" / "utils" / "csplit" / "Proof/CsplitProof.dfy",
    ROOT / "bench" / "utils" / "csplit" / "Impl/Csplit.dfy",
]


@pytest.fixture(scope="session", autouse=True)
def build_csplit_once(request: pytest.FixtureRequest) -> None:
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
            not BENCH_CSPLIT_DLL.exists()
            or latest_bench_utility_source_mtime(ROOT, "csplit") > BENCH_CSPLIT_DLL.stat().st_mtime
        ):
            build_bench_utility(ROOT, "csplit")
        if not COREUTILS_CSPLIT.exists():
            build_coreutils_utility(ROOT, "csplit")
        fcntl.flock(lock_file, fcntl.LOCK_UN)


def run_bench_csplit(
    args: list[str],
    cwd: Path,
    *,
    input_data: bytes = b"",
) -> tuple[bytes, bytes, int]:
    return run_bench_utility(BENCH_CSPLIT_DLL, args, cwd, input_data=input_data)


def run_system_csplit(
    args: list[str],
    cwd: Path,
    *,
    input_data: bytes = b"",
) -> tuple[bytes, bytes, int]:
    return run_coreutils_utility(COREUTILS_CSPLIT, "csplit", args, cwd, input_data=input_data)


def write_inputs(cwd: Path, files: dict[str, bytes]) -> None:
    for name, data in files.items():
        path = cwd / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)


def generated_regular_files(cwd: Path) -> dict[str, bytes]:
    return {path.name: path.read_bytes() for path in sorted(cwd.glob("xx*")) if path.is_file()}


def normalize_csplit_stderr(stderr: bytes) -> bytes:
    text = stderr.decode("latin1")
    text = re.sub(
        r"Try '.*csplit --help' for more information\.\n",
        "Try 'csplit --help' for more information.\n",
        text,
    )
    return text.encode("latin1")


def assert_csplit_parity(
    args: list[str],
    *,
    files: dict[str, bytes] | None = None,
    input_data: bytes = b"",
    ignore_stderr_when_exit_nonzero: bool = True,
) -> None:
    with tempfile.TemporaryDirectory() as ref_dir, tempfile.TemporaryDirectory() as bench_dir:
        ref_cwd = Path(ref_dir)
        bench_cwd = Path(bench_dir)
        write_inputs(ref_cwd, files or {})
        write_inputs(bench_cwd, files or {})

        ref = run_system_csplit(args, ref_cwd, input_data=input_data)
        bench = run_bench_csplit(args, bench_cwd, input_data=input_data)

        assert_result_matches_reference(
            ref,
            bench,
            ignore_stderr_when_exit_nonzero=ignore_stderr_when_exit_nonzero,
            stderr_normalizer=normalize_csplit_stderr,
        )
        assert generated_regular_files(bench_cwd) == generated_regular_files(ref_cwd)


def tree(directory: Path) -> dict[str, tuple[object, ...]]:
    """Names, kinds, contents, modes, link counts and link targets of one fixture."""
    observed: dict[str, tuple[object, ...]] = {}
    for path in sorted(directory.rglob("*")):
        metadata = path.lstat()
        name = str(path.relative_to(directory))
        mode = stat.S_IMODE(metadata.st_mode)
        if stat.S_ISLNK(metadata.st_mode):
            observed[name] = ("symlink", os.readlink(path))
        elif stat.S_ISDIR(metadata.st_mode):
            observed[name] = ("directory", mode)
        else:
            assert metadata.st_size <= 32_768, "oracle payload must stay bounded"
            observed[name] = ("regular", mode, metadata.st_nlink, path.read_bytes())
    return observed


def limit_file_size(size: int) -> None:
    """Make every write beyond `size` bytes of a file fail with EFBIG."""
    signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
    resource.setrlimit(resource.RLIMIT_FSIZE, (size, size))


def build_tree(
    directory: Path,
    files: dict[str, bytes],
    hard_links: dict[str, str],
    symlinks: dict[str, str],
    directories: tuple[str, ...],
) -> None:
    """Create the files, directories and links of one fixture."""
    write_inputs(directory, files)
    for name in directories:
        (directory / name).mkdir()
    for name, target in hard_links.items():
        (directory / name).hardlink_to(directory / target)
    for name, target in symlinks.items():
        (directory / name).symlink_to(target)


def run_scenario(
    directory: Path,
    args: list[str],
    *,
    bench: bool,
    files: dict[str, bytes],
    hard_links: dict[str, str],
    symlinks: dict[str, str],
    directories: tuple[str, ...],
    read_only_directory: bool,
    stdin_path: str | None,
    closed_stdin: bool,
    full_stdout: bool,
    file_limit: int | None,
) -> tuple[bytes | None, bytes, int, dict[str, tuple[object, ...]]]:
    """Run GNU or the candidate once in a fresh fixture and observe its result and tree."""
    build_tree(directory, files, hard_links, symlinks, directories)

    def prepare() -> None:
        if file_limit is not None:
            limit_file_size(file_limit)
        if closed_stdin:
            os.close(0)

    stdin = None if stdin_path is None else os.open(directory / stdin_path, os.O_RDONLY)
    full = os.open("/dev/full", os.O_WRONLY) if full_stdout else None
    if read_only_directory:
        directory.chmod(0o500)
    options: dict[str, object] = {
        "cwd": directory,
        "env": parity_env(),
        "stdin": stdin if stdin is not None else subprocess.DEVNULL,
        "stdout": full if full is not None else subprocess.PIPE,
        "stderr": subprocess.PIPE,
        "check": False,
        "timeout": 60,
        "preexec_fn": prepare,
    }
    try:
        if bench:
            completed = run_candidate(BENCH_CSPLIT_DLL, args, **options)
        else:
            completed = subprocess.run(
                ["csplit", *args], executable=str(COREUTILS_CSPLIT), **options
            )
        return completed.stdout, completed.stderr, completed.returncode, tree(directory)
    finally:
        directory.chmod(0o700)
        for descriptor in (stdin, full):
            if descriptor is not None:
                os.close(descriptor)


def assert_tree_parity(
    args: list[str],
    *,
    files: dict[str, bytes] | None = None,
    hard_links: dict[str, str] | None = None,
    symlinks: dict[str, str] | None = None,
    directories: tuple[str, ...] = (),
    read_only_directory: bool = False,
    stdin_path: str | None = None,
    closed_stdin: bool = False,
    full_stdout: bool = False,
    file_limit: int | None = None,
) -> None:
    """Compare output, exit status and the whole resulting tree with GNU."""
    results = []
    for bench in (False, True):
        with tempfile.TemporaryDirectory() as directory:
            results.append(
                run_scenario(
                    Path(directory),
                    args,
                    bench=bench,
                    files=files or {},
                    hard_links=hard_links or {},
                    symlinks=symlinks or {},
                    directories=directories,
                    read_only_directory=read_only_directory,
                    stdin_path=stdin_path,
                    closed_stdin=closed_stdin,
                    full_stdout=full_stdout,
                    file_limit=file_limit,
                )
            )
    assert results[1] == results[0]


LINES = b"1\n2\n3\n4\n5\n"
# 12,000 bytes in lines of 6: GNU's first buffer holds lines 1 to 1365, its last one the rest.
NUMBERED = b"".join(b"%5d\n" % number for number in range(1, 2001))


# The first output is the input under another name: GNU truncates it before it reads.
@pytest.mark.parametrize(
    "scenario",
    [
        {"args": ["xx00", "2"], "files": {"xx00": LINES}},
        {"args": ["f", "2"], "files": {"f": LINES}, "hard_links": {"xx00": "f"}},
        {"args": ["f", "2"], "files": {"f": LINES}, "symlinks": {"xx00": "f"}},
        {"args": ["xx00", "2"], "files": {"f": LINES}, "symlinks": {"xx00": "f"}},
        {"args": ["-", "2"], "files": {"xx00": LINES}, "stdin_path": "xx00"},
    ],
    ids=["name", "hard-link", "symlink", "symlink-input", "stdin"],
)
def test_input_that_is_the_first_output(scenario: dict[str, object]) -> None:
    # upstream: none - data safety when an operand is also an output name
    assert_tree_parity(**scenario)


# GNU has read the whole input before a later output overwrites it.
@pytest.mark.parametrize(
    "scenario",
    [
        {"args": ["xx01", "3"], "files": {"xx01": LINES}},
        {"args": ["f", "3"], "files": {"f": LINES}, "hard_links": {"xx01": "f"}},
        {"args": ["-", "2", "4"], "files": {"xx02": LINES}, "stdin_path": "xx02"},
        {"args": ["xx01", "3", "9"], "files": {"xx01": LINES}},
        {"args": ["xx01", "3"], "files": {"xx01": b"a" * 8189 + b"\n"}},
        {"args": ["xx01", "1990"], "files": {"xx01": NUMBERED}},
        {"args": ["xx01", "1366"], "files": {"xx01": NUMBERED}},
        {"args": ["xx02", "5", "1999"], "files": {"xx02": NUMBERED}},
        {"args": ["-", "2000"], "files": {"xx01": NUMBERED}, "stdin_path": "xx01"},
        {"args": ["xx01", "1995", "9999"], "files": {"xx01": NUMBERED}},
        {"args": ["xx01", "2"], "files": {"xx01": b"a" * 20000 + b"\n" + b"b\n" * 10}},
    ],
    ids=[
        "name",
        "hard-link",
        "stdin",
        "failure-removes-input",
        "largest-first-read",
        "last-buffer",
        "first-line-of-last-buffer",
        "second-output",
        "large-stdin",
        "large-failure",
        "long-line",
    ],
)
def test_input_that_is_a_later_output(scenario: dict[str, object]) -> None:
    # upstream: none - data safety when an operand is also an output name
    assert_tree_parity(**scenario)


@pytest.mark.parametrize(
    ("data", "args"),
    [
        (b"a\n" * 4096, ["xx01", "2", "3"]),
        (b"a\n" * 4096, ["xx02", "2", "3"]),
        (NUMBERED, ["xx01", "1000"]),
        (NUMBERED, ["xx01", "1365"]),
        (NUMBERED, ["xx01", "1"]),
        (NUMBERED, ["xx02", "5", "1000"]),
        (b"x\n" + b"a" * 20000 + b"\n" + b"b\n" * 3000, ["xx01", "1"]),
    ],
    ids=["second", "third", "early-line", "line-before-last-buffer", "first", "two", "long-line"],
)
def test_input_that_gnu_loses_is_refused(data: bytes, args: list[str]) -> None:
    # upstream: none - GNU loses data here, so the benchmark refuses the run
    name = args[0]
    with tempfile.TemporaryDirectory() as directory:
        cwd = Path(directory)
        write_inputs(cwd, {name: data})
        stdout, stderr, status = run_bench_csplit(args, cwd)
        assert (stdout, status) == (b"", 1)
        assert (
            stderr
            == (
                f"csplit: an input that output file '{name}' overwrites while it is still read"
                " is not supported by this benchmark\n"
            ).encode()
        )
        assert {path.name: path.read_bytes() for path in cwd.iterdir()} == {name: data}
    with tempfile.TemporaryDirectory() as directory:
        cwd = Path(directory)
        write_inputs(cwd, {name: data})
        run_system_csplit(args, cwd)
        assert b"".join(generated_regular_files(cwd).values()) != data


# After any failure the files that the run created are removed, the newest first.
@pytest.mark.parametrize(
    "scenario",
    [
        {"args": ["f", "9"], "files": {"f": LINES, "xx00": b"old\n"}},
        {"args": ["f", "2", "9"], "files": {"f": LINES, "xx02": b"old\n"}},
        {"args": ["f", "2", "3"], "files": {"f": LINES}, "directories": ("xx02",)},
        {
            "args": ["f", "9"],
            "files": {"f": LINES, "target": b"t\n"},
            "symlinks": {"xx00": "target"},
        },
        {"args": ["f", "2", "3"], "files": {"f": LINES}, "symlinks": {"xx01": "xx01"}},
        {"args": ["f", "9"], "files": {"f": LINES, "xx00": b"old\n"}, "read_only_directory": True},
        {"args": ["f", "2"], "files": {"f": LINES, "xx00": b"old\n"}, "read_only_directory": True},
        {"args": ["f", "2"], "files": {"f": LINES}, "read_only_directory": True},
    ],
    ids=[
        "overwritten",
        "kept",
        "directory",
        "symlink",
        "loop",
        "unlink-fails",
        "create-fails",
        "read-only",
    ],
)
def test_outputs_after_a_failure(scenario: dict[str, object]) -> None:
    # upstream: coreutils/tests/csplit/csplit.sh
    assert_tree_parity(**scenario)


# GNU names the file alone if a failure shows when it closes, else "write error for".
@pytest.mark.parametrize(
    ("size", "limit", "args"),
    [
        (4095, 100, ["f", "2"]),
        (4096, 100, ["f", "2"]),
        (4097, 100, ["f", "2"]),
        (5001, 4096, ["f", "2"]),
        (100, 0, ["f", "9"]),
        (100, 0, ["f", "2"]),
        (100, 50, ["f", "1", "9"]),
    ],
)
def test_output_write_failures(size: int, limit: int, args: list[str]) -> None:
    # upstream: coreutils/tests/csplit/csplit-io-err.sh
    assert_tree_parity(args, files={"f": b"q" * (size - 1) + b"\n"}, file_limit=limit)


def test_write_failure_of_many_short_lines() -> None:
    # upstream: coreutils/tests/csplit/csplit-io-err.sh
    assert_tree_parity(["f", "3000"], files={"f": b"a\n" * 2049}, file_limit=100)


@pytest.mark.parametrize(
    "scenario",
    [
        {"args": ["f", "2"], "files": {"f": LINES}},
        {"args": ["f", "9"], "files": {"f": LINES}},
        {"args": ["d", "2"], "directories": ("d",)},
        {"args": ["--help"]},
        {"args": ["--version"]},
    ],
    ids=["counts", "out-of-range", "read-error", "help", "version"],
)
def test_full_standard_output(scenario: dict[str, object]) -> None:
    # upstream: coreutils/tests/csplit/csplit-io-err.sh
    assert_tree_parity(full_stdout=True, **scenario)


@pytest.mark.parametrize(
    "scenario",
    [
        {"args": ["d", "2"], "directories": ("d",)},
        {"args": ["d", "x"], "directories": ("d",)},
        {"args": ["-", "2"], "directories": ("d",), "stdin_path": "d"},
        {"args": ["-", "2"], "closed_stdin": True},
        {"args": ["-", "x"], "closed_stdin": True},
    ],
    ids=[
        "directory",
        "directory-bad-pattern",
        "stdin-directory",
        "stdin-closed",
        "stdin-closed-bad-pattern",
    ],
)
def test_input_read_failures(scenario: dict[str, object]) -> None:
    # upstream: coreutils/tests/csplit/csplit.sh
    assert_tree_parity(**scenario)


# Numbers as strtoimax reads them, and the diagnostics that name the argument or its value.
@pytest.mark.parametrize(
    "args",
    [
        ["f", " +2"],
        ["f", "\t2", "04"],
        ["f", "2 "],
        ["f", "1x"],
        ["f", ""],
        ["f", "a'b"],
        ["f", "00"],
        ["f", " 3", "2"],
        ["f", " 2", "02"],
        ["f", "009"],
        ["f", "9223372036854775807"],
        ["f", "9223372036854775808"],
        ["f", "2", "x", "1"],
        ["-n", "x", "f", "1"],
        ["-nx", "--bogus"],
        ["-n", "-1", "f", "1"],
        ["--digits=2147483648", "--help"],
        ["--digits=99999999999999999999x", "f", "1"],
        ["--help", "-n", "x"],
        ["--bogus", "-n", "x"],
        ["f", "--help", "x"],
        [],
    ],
)
def test_arguments_and_diagnostics(args: list[str]) -> None:
    # upstream: coreutils/tests/csplit/csplit.sh
    assert_tree_parity(args, files={"f": LINES})


def test_numeric_line_patterns_write_default_files() -> None:
    # upstream: coreutils/tests/csplit/csplit.sh
    assert_csplit_parity(
        ["input.txt", "2", "3"],
        files={"input.txt": b"a\nb\nc\n"},
    )


def test_stdin_numeric_pattern_writes_default_files() -> None:
    # upstream: coreutils/tests/csplit/csplit.sh
    assert_csplit_parity(["-", "2"], input_data=b"a\nb\n")


def test_stdin_out_of_range_pattern_reports_written_empty_piece() -> None:
    # Source: fuzzer regression for numeric stdin split past end-of-input.
    # upstream: coreutils/tests/csplit/csplit.sh
    assert_csplit_parity(["-", "3"], input_data=b"")


def test_repeated_line_number_warning_and_empty_piece_match_coreutils() -> None:
    # upstream: coreutils/tests/csplit/csplit.sh
    assert_csplit_parity(
        ["input.txt", "1", "1"],
        files={"input.txt": b"a\nb\n"},
        ignore_stderr_when_exit_nonzero=False,
    )


# Fuzzer regression: duplicate diagnostics emitted before a later zero must be preserved.
def test_duplicate_warning_precedes_later_zero_error() -> None:
    # upstream: none - repository-local GNU parity regression
    assert_csplit_parity(
        ["input.txt", "2", "2", "0"],
        files={"input.txt": b"a\nb\nc\n"},
        ignore_stderr_when_exit_nonzero=False,
    )


# Fuzzer regression: duplicate diagnostics emitted before a later decrease must be preserved.
def test_duplicate_warning_precedes_later_backward_error() -> None:
    # upstream: none - repository-local GNU parity regression
    assert_csplit_parity(
        ["input.txt", "2", "2", "1"],
        files={"input.txt": b"a\nb\nc\n"},
        ignore_stderr_when_exit_nonzero=False,
    )


def test_existing_output_directory_diagnostic_matches_coreutils() -> None:
    # upstream: coreutils/tests/csplit/csplit.sh
    with tempfile.TemporaryDirectory() as ref_dir, tempfile.TemporaryDirectory() as bench_dir:
        ref_cwd = Path(ref_dir)
        bench_cwd = Path(bench_dir)
        write_inputs(ref_cwd, {"input.txt": b"a\nb\n"})
        write_inputs(bench_cwd, {"input.txt": b"a\nb\n"})
        (ref_cwd / "xx00").mkdir()
        (bench_cwd / "xx00").mkdir()

        ref = run_system_csplit(["input.txt", "2"], ref_cwd)
        bench = run_bench_csplit(["input.txt", "2"], bench_cwd)

        assert_result_matches_reference(
            ref,
            bench,
            ignore_stderr_when_exit_nonzero=False,
            stderr_normalizer=normalize_csplit_stderr,
        )


def test_later_write_failure_removes_created_outputs_match_coreutils() -> None:
    # upstream: coreutils/tests/csplit/csplit.sh
    with tempfile.TemporaryDirectory() as ref_dir, tempfile.TemporaryDirectory() as bench_dir:
        ref_cwd = Path(ref_dir)
        bench_cwd = Path(bench_dir)
        write_inputs(ref_cwd, {"input.txt": b"a\nb\nc\n"})
        write_inputs(bench_cwd, {"input.txt": b"a\nb\nc\n"})
        (ref_cwd / "xx01").mkdir()
        (bench_cwd / "xx01").mkdir()

        ref = run_system_csplit(["input.txt", "2", "3"], ref_cwd)
        bench = run_bench_csplit(["input.txt", "2", "3"], bench_cwd)

        assert_result_matches_reference(
            ref,
            bench,
            ignore_stderr_when_exit_nonzero=False,
            stderr_normalizer=normalize_csplit_stderr,
        )
        assert not (bench_cwd / "xx00").exists()
        assert (bench_cwd / "xx01").is_dir()


@pytest.mark.parametrize("args", [["input.txt", "0"], ["input.txt", "2", "1"]])
def test_numeric_pattern_diagnostics_match_coreutils(args: list[str]) -> None:
    # upstream: coreutils/tests/csplit/csplit.sh
    assert_csplit_parity(
        args,
        files={"input.txt": b"a\nb\n"},
        ignore_stderr_when_exit_nonzero=False,
    )


# Missing patterns quote the last operand with GNU's C-locale byte escaping.
@pytest.mark.parametrize(
    "operand",
    ["8ke6\th-1386", "can't", "bad\\path", "line\nname", "bad\x01path", "경로", "", "plain"],
)
def test_missing_pattern_diagnostic_matches_coreutils(operand: str) -> None:
    # upstream: coreutils/tests/csplit/csplit.sh
    assert_csplit_parity([operand], ignore_stderr_when_exit_nonzero=False)


def test_missing_input_file_diagnostic_matches_coreutils() -> None:
    # upstream: coreutils/tests/csplit/csplit.sh
    assert_csplit_parity(["missing.txt", "1"], ignore_stderr_when_exit_nonzero=False)


# Fuzzer regression: GNU opens a named input before rejecting decreasing numeric patterns.
def test_missing_input_precedes_backward_numeric_pattern() -> None:
    # upstream: none - repository-local GNU parity regression
    assert_csplit_parity(["3", "4", "1"], ignore_stderr_when_exit_nonzero=False)


def test_help_and_version_exit_successfully() -> None:
    # upstream: coreutils/tests/help/help-version.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        for args in (["--help"], ["--version"]):
            ref = run_system_csplit(args, cwd)
            bench = run_bench_csplit(args, cwd)
            assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


@pytest.mark.parametrize(
    "args",
    [
        ["--prefix", "yy", "input.txt", "1"],
        ["-f", "yy", "input.txt", "1"],
        ["-b", "%03d", "input.txt", "1"],
        ["-k", "input.txt", "1"],
        ["-q", "input.txt", "1"],
        ["--silent", "input.txt", "1"],
        ["-z", "input.txt", "1"],
        ["--suppress-matched", "input.txt", "1"],
        ["-n", "3", "input.txt", "1"],
        ["input.txt", "/a/"],
        ["input.txt", "%a%"],
        ["input.txt", "1", "{2}"],
    ],
)
def test_deferred_surface_reports_benchmark_diagnostic(args: list[str]) -> None:
    # upstream: none - Checks this benchmark slice's unsupported-pattern diagnostic rather than GNU
    # upstream-reason: parity.
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        write_inputs(cwd, {"input.txt": b"a\n"})
        stdout, stderr, exit_code = run_bench_csplit(args, cwd)

    assert exit_code == 1
    assert stdout == b""
    assert stderr.endswith(b"is not supported by this benchmark\n")


def test_deferred_csplit_regressions_placeholder() -> None:
    # Not ported yet: regex contexts, repeat counts and custom suffix formats are
    # outside this slice.
    # Not ported yet: --suppress-matched and regex paragraph splitting are
    # deferred until regex contexts are modeled.
    # Not ported yet: streaming/memory-limit, many-piece stress, and long-line
    # buffer regression coverage are beyond the current numeric split slice.
    # upstream: coreutils/tests/csplit/csplit.sh
    # upstream: coreutils/tests/csplit/csplit-suppress-matched.pl
    # upstream: coreutils/tests/csplit/csplit-heap.sh
    # upstream: coreutils/tests/csplit/csplit-1000.sh
    pytest.skip("requires deferred csplit pattern or stress behavior")


@pytest.mark.dafny_verify
@pytest.mark.parametrize("target", CSPLIT_VERIFY_TARGETS, ids=lambda path: path.name)
def test_csplit_verified_surface_targets(target: Path) -> None:
    # upstream: none - Verifies the Dafny proof surface rather than an upstream runtime script.
    run_dafny_verify(target)


# Input-open errors use GNU's shell quoting without forced colon quoting.
@pytest.mark.parametrize("path", ["x'y", "x;y", "é"])
def test_escape_audit_read_error(path: str) -> None:
    assert_csplit_parity([path, "1"], ignore_stderr_when_exit_nonzero=False)
