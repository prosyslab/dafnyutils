"""Check cat parity against GNU coreutils and verify its Dafny proof surface."""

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
    run_dafny_verify,
)

ROOT = evaluation_target_root(Path(__file__).resolve().parents[3])

BENCH_CAT_DLL = bench_dll_path(ROOT, ROOT / "_build" / "bench" / "cat_bench.dll")
COREUTILS_CAT = coreutils_binary_path(ROOT, ROOT / "_build" / "coreutils" / "src" / "cat")
CAT_VERIFY_TARGETS = [
    ROOT / "bench" / "utils" / "cat" / "Impl/CatCore.dfy",
    ROOT / "bench" / "utils" / "cat" / "Proof/CatProof.dfy",
    ROOT / "bench" / "utils" / "cat" / "Impl/Cat.dfy",
]


def build_bench_cat() -> None:
    build_bench_utility(ROOT, "cat")


def build_coreutils_cat() -> None:
    build_coreutils_utility(ROOT, "cat")


def latest_bench_cat_source_mtime() -> float:
    sources = [
        ROOT / "bench" / "core" / "IO.dfy",
        ROOT / "bench" / "core" / "IOExtern.cs",
    ]
    sources.extend((ROOT / "bench" / "core").glob("*.dfy"))
    sources.extend((ROOT / "bench" / "utils" / "cat").rglob("*.dfy"))
    newest = 0.0
    for source in sources:
        try:
            newest = max(newest, source.stat().st_mtime)
        except FileNotFoundError:
            continue
    return newest


@pytest.fixture(scope="session", autouse=True)
def build_cat_once(request: pytest.FixtureRequest) -> None:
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
            not BENCH_CAT_DLL.exists()
            or latest_bench_cat_source_mtime() > BENCH_CAT_DLL.stat().st_mtime
        ):
            build_bench_cat()
        if not COREUTILS_CAT.exists():
            build_coreutils_cat()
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


def run_bench_cat(
    args: list[str], cwd: Path, *, input_data: bytes = b""
) -> tuple[bytes, bytes, int]:
    completed = run_candidate(
        BENCH_CAT_DLL,
        args,
        cwd=cwd,
        check=False,
        input=input_data,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=False,
        env=parity_env(),
        timeout=BENCH_COMMAND_TIMEOUT_SEC,
    )
    return completed.stdout, completed.stderr, completed.returncode


def run_system_cat(
    args: list[str], cwd: Path, *, input_data: bytes = b""
) -> tuple[bytes, bytes, int]:
    completed = subprocess.run(
        ["cat", *args],
        executable=str(COREUTILS_CAT),
        cwd=cwd,
        check=False,
        input=input_data,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=False,
        env=parity_env(),
        timeout=BENCH_COMMAND_TIMEOUT_SEC,
    )
    return completed.stdout, completed.stderr, completed.returncode


def verify_cat_module(target: Path) -> None:
    run_dafny_verify(target)


def assert_same_result(
    ref_result: tuple[bytes, bytes, int],
    bench_result: tuple[bytes, bytes, int],
) -> None:
    def normalize_stdout(stdout: bytes) -> bytes:
        text = stdout.decode("latin1")
        text = text.replace("TorbjÃ¶rn", "Torbjörn")
        return text.encode("latin1")

    assert_result_matches_reference(
        ref_result,
        bench_result,
        stdout_normalizer=normalize_stdout,
    )


def test_file_passthrough_matches_coreutils() -> None:
    # upstream: coreutils/tests/cat/cat-self.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        input_file = cwd / "input.txt"
        _ = input_file.write_bytes(b"alpha\nbeta\n")

        args = ["input.txt"]
        ref = run_system_cat(args, cwd)
        bench = run_bench_cat(args, cwd)
        assert_same_result(ref, bench)


def test_multiple_files_match_coreutils() -> None:
    # upstream: coreutils/tests/cat/cat-self.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        first = cwd / "first.txt"
        second = cwd / "second.txt"
        _ = first.write_bytes(b"A\n")
        _ = second.write_bytes(b"B\n")

        args = ["first.txt", "second.txt"]
        ref = run_system_cat(args, cwd)
        bench = run_bench_cat(args, cwd)
        assert_same_result(ref, bench)


def test_repeated_large_file_matches_coreutils_without_stack_overflow() -> None:
    # upstream: coreutils/tests/cat/cat-self.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        payload = bytes(range(256)) * 16
        input_file = cwd / "input.bin"
        _ = input_file.write_bytes(payload)

        args = ["input.bin", "input.bin"]
        ref = run_system_cat(args, cwd)
        bench = run_bench_cat(args, cwd)
        assert_same_result(ref, bench)


def test_stdin_only_matches_coreutils() -> None:
    # upstream: coreutils/tests/cat/cat-self.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        stdin_payload = b"stdin-line-1\nstdin-line-2\n"

        ref = run_system_cat([], cwd, input_data=stdin_payload)
        bench = run_bench_cat([], cwd, input_data=stdin_payload)
        assert_same_result(ref, bench)


def test_dash_operand_matches_coreutils() -> None:
    # upstream: coreutils/tests/cat/cat-self.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        file_path = cwd / "tail.txt"
        _ = file_path.write_bytes(b"tail\n")
        stdin_payload = b"head\n"

        args = ["-", "tail.txt"]
        ref = run_system_cat(args, cwd, input_data=stdin_payload)
        bench = run_bench_cat(args, cwd, input_data=stdin_payload)
        assert_same_result(ref, bench)


def test_repeated_dash_consumes_stdin_once_matches_coreutils() -> None:
    # upstream: coreutils/tests/cat/cat-self.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        stdin_payload = b"only-once\n"

        args = ["-", "-"]
        ref = run_system_cat(args, cwd, input_data=stdin_payload)
        bench = run_bench_cat(args, cwd, input_data=stdin_payload)
        assert_same_result(ref, bench)


def test_relative_symlink_matches_coreutils() -> None:
    # upstream: coreutils/tests/cat/cat-self.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        link_dir = cwd / "dir"
        link_dir.mkdir()
        target = link_dir / "target.txt"
        link = link_dir / "link.txt"
        _ = target.write_bytes(b"via-link\n")
        link.symlink_to("target.txt")

        args = ["dir/link.txt"]
        ref = run_system_cat(args, cwd)
        bench = run_bench_cat(args, cwd)
        assert_same_result(ref, bench)


def test_number_all_lines_matches_coreutils() -> None:
    # upstream: coreutils/tests/cat/cat-self.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        input_file = cwd / "input.txt"
        _ = input_file.write_bytes(b"a\n\nb\n")

        args = ["-n", "input.txt"]
        ref = run_system_cat(args, cwd)
        bench = run_bench_cat(args, cwd)
        assert_same_result(ref, bench)


def test_number_nonblank_lines_matches_coreutils() -> None:
    # upstream: coreutils/tests/cat/cat-self.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        input_file = cwd / "input.txt"
        _ = input_file.write_bytes(b"a\n\nb\n")

        args = ["-b", "input.txt"]
        ref = run_system_cat(args, cwd)
        bench = run_bench_cat(args, cwd)
        assert_same_result(ref, bench)


def test_number_nonblank_overrides_number_matches_coreutils() -> None:
    # upstream: coreutils/tests/cat/cat-self.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        input_file = cwd / "input.txt"
        _ = input_file.write_bytes(b"a\n\nb\n")

        args = ["-n", "-b", "input.txt"]
        ref = run_system_cat(args, cwd)
        bench = run_bench_cat(args, cwd)
        assert_same_result(ref, bench)


def test_squeeze_blank_matches_coreutils() -> None:
    # upstream: coreutils/tests/cat/cat-self.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        input_file = cwd / "input.txt"
        _ = input_file.write_bytes(b"x\n\n\n\ny\n")

        args = ["-s", "input.txt"]
        ref = run_system_cat(args, cwd)
        bench = run_bench_cat(args, cwd)
        assert_same_result(ref, bench)


def test_show_ends_matches_coreutils() -> None:
    # upstream: coreutils/tests/cat/cat-E.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        input_file = cwd / "input.txt"
        _ = input_file.write_bytes(b"a\rb\r\nc\n")

        args = ["-E", "input.txt"]
        ref = run_system_cat(args, cwd)
        bench = run_bench_cat(args, cwd)
        assert_same_result(ref, bench)


def test_show_ends_crosses_file_boundary_matches_coreutils() -> None:
    # upstream: coreutils/tests/cat/cat-E.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        first = cwd / "first.txt"
        second = cwd / "second.txt"
        _ = first.write_bytes(b"\r")
        _ = second.write_bytes(b"\n")

        args = ["-E", "first.txt", "second.txt"]
        ref = run_system_cat(args, cwd)
        bench = run_bench_cat(args, cwd)
        assert_same_result(ref, bench)


@pytest.mark.parametrize(
    ("payloads", "file_names"),
    [
        ([b"a\rb\r\nc\n\r\nd\r"], ["input.txt"]),
        ([b"1\r", b"\n2\r\n"], ["first.txt", "second.txt"]),
        ([b"1\r", b"2\r\n"], ["first.txt", "second.txt"]),
    ],
    ids=["mixed-crlf", "crlf-spans-files", "lone-cr-before-next-file"],
)
def test_show_ends_regression_matrix_matches_coreutils(
    payloads: list[bytes],
    file_names: list[str],
) -> None:
    # upstream: coreutils/tests/cat/cat-E.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        for payload, file_name in zip(payloads, file_names, strict=True):
            _ = (cwd / file_name).write_bytes(payload)

        args = ["-E", *file_names]
        ref = run_system_cat(args, cwd)
        bench = run_bench_cat(args, cwd)
        assert_same_result(ref, bench)


def test_show_tabs_matches_coreutils() -> None:
    # upstream: coreutils/tests/cat/cat-E.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        input_file = cwd / "input.txt"
        _ = input_file.write_bytes(b"\tX\n")

        args = ["-T", "input.txt"]
        ref = run_system_cat(args, cwd)
        bench = run_bench_cat(args, cwd)
        assert_same_result(ref, bench)


def test_show_nonprinting_matches_coreutils() -> None:
    # upstream: coreutils/tests/cat/cat-E.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        input_file = cwd / "input.bin"
        _ = input_file.write_bytes(b"\x01\n")

        args = ["-v", "input.bin"]
        ref = run_system_cat(args, cwd)
        bench = run_bench_cat(args, cwd)
        assert_same_result(ref, bench)


def test_show_nonprinting_flush_timing_placeholder() -> None:
    # Not ported yet: this needs FIFO/pipe timing and observation before process
    # completion, while the current bench runner only returns completed output.
    # upstream: coreutils/tests/cat/cat-buf.sh
    pytest.skip("requires a timing-aware pipe/FIFO runner")


def test_show_all_matches_coreutils() -> None:
    # upstream: coreutils/tests/cat/cat-E.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        input_file = cwd / "input.bin"
        _ = input_file.write_bytes(b"\t\x01\n")

        args = ["-A", "input.bin"]
        ref = run_system_cat(args, cwd)
        bench = run_bench_cat(args, cwd)
        assert_same_result(ref, bench)


def test_short_equivalent_e_matches_coreutils() -> None:
    # upstream: coreutils/tests/cat/cat-E.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        input_file = cwd / "input.bin"
        _ = input_file.write_bytes(b"\x01\n")

        args = ["-e", "input.bin"]
        ref = run_system_cat(args, cwd)
        bench = run_bench_cat(args, cwd)
        assert_same_result(ref, bench)


def test_short_equivalent_t_matches_coreutils() -> None:
    # upstream: coreutils/tests/cat/cat-E.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        input_file = cwd / "input.bin"
        _ = input_file.write_bytes(b"\t\x01\n")

        args = ["-t", "input.bin"]
        ref = run_system_cat(args, cwd)
        bench = run_bench_cat(args, cwd)
        assert_same_result(ref, bench)


def test_long_options_match_coreutils() -> None:
    # upstream: coreutils/tests/cat/cat-E.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        input_file = cwd / "input.txt"
        _ = input_file.write_bytes(b"a\n\nb\n")

        args = ["--number", "--squeeze-blank", "input.txt"]
        ref = run_system_cat(args, cwd)
        bench = run_bench_cat(args, cwd)
        assert_same_result(ref, bench)


def test_missing_file_matches_coreutils() -> None:
    # upstream: coreutils/tests/cat/cat-self.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        args = ["missing.txt"]
        ref = run_system_cat(args, cwd)
        bench = run_bench_cat(args, cwd)
        assert_same_result(ref, bench)


def test_missing_file_with_space_operand_quotes_diagnostic_matches_coreutils() -> None:
    # upstream: coreutils/tests/cat/cat-self.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        # Fuzzing found this as a missing-file stderr mismatch; one spaced
        # operand is minimal.
        args = ["a b"]
        ref = run_system_cat(args, cwd)
        bench = run_bench_cat(args, cwd)
        assert_result_matches_reference(
            ref,
            bench,
            ignore_stderr_when_exit_nonzero=False,
        )


# A missing chmod-style path preserves GNU's shell-special quoting.
def test_missing_file_with_chmod_style_operand_quotes_diagnostic_matches_coreutils() -> None:
    # upstream: none - Covers a fuzzer-found byte-exact diagnostic for a missing
    # chmod-like shell-special operand.
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        args = ["go=Xs,o=o,-g"]
        ref = run_system_cat(args, cwd)
        bench = run_bench_cat(args, cwd)
        assert_result_matches_reference(
            ref,
            bench,
            ignore_stderr_when_exit_nonzero=False,
        )


def test_directory_operand_matches_coreutils() -> None:
    # upstream: coreutils/tests/cat/cat-self.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        directory = cwd / "dir"
        directory.mkdir()

        args = ["dir"]
        ref = run_system_cat(args, cwd)
        bench = run_bench_cat(args, cwd)
        assert_same_result(ref, bench)


def test_proc_cpuinfo_show_ends_placeholder() -> None:
    # Not ported yet: /proc/cpuinfo is dynamic procfs state rather than stable
    # tempdir fixture data, so it needs a dedicated dynamic-output normalizer.
    # upstream: coreutils/tests/cat/cat-proc.sh
    pytest.skip("requires procfs-specific dynamic output normalization")


# GNU refuses an input that is the file of its standard output while it has bytes before the end
# of the output.
@pytest.mark.parametrize(
    ("args", "stdin_name", "stdout_name", "stdout_mode"),
    [
        (["a", "b"], "/dev/null", "a", "ab"),
        (["b", "a"], "/dev/null", "a", "wb"),
        (["b", "a"], "/dev/null", "a", "r+b"),
        (["a", "a"], "/dev/null", "a", "r+b"),
        (["link", "b"], "/dev/null", "a", "ab"),
        (["-"], "a", "a", "ab"),
        (["b", "-", "b"], "a", "a", "ab"),
        (["empty", "b"], "/dev/null", "empty", "ab"),
        (["-E", "cr", "a"], "/dev/null", "a", "wb"),
        (["-n", "b", "a"], "/dev/null", "a", "wb"),
        (["/dev/null", "a"], "/dev/null", "/dev/null", "wb"),
    ],
)
def test_input_that_is_the_output_matches_coreutils(
    tmp_path: Path, args: list[str], stdin_name: str, stdout_name: str, stdout_mode: str
) -> None:
    # upstream: coreutils/tests/cat/cat-self.sh
    def run(candidate: bool) -> tuple[bytes, int, dict[str, bytes]]:
        contents = {"a": b"one\n", "b": b"two\n", "cr": b"\r", "empty": b""}
        for name, data in contents.items():
            (tmp_path / name).write_bytes(data)
        if not (tmp_path / "link").is_symlink():
            (tmp_path / "link").symlink_to("a")
        with (
            (tmp_path / stdin_name).open("rb") as stdin,
            (tmp_path / stdout_name).open(stdout_mode) as stdout,
        ):
            options: dict = {
                "cwd": tmp_path,
                "env": parity_env(),
                "stdin": stdin,
                "stdout": stdout,
                "stderr": subprocess.PIPE,
                "check": False,
                "timeout": BENCH_COMMAND_TIMEOUT_SEC,
            }
            if candidate:
                completed = run_candidate(BENCH_CAT_DLL, args, **options)
            else:
                completed = subprocess.run(["cat", *args], executable=str(COREUTILS_CAT), **options)
        return (
            completed.stderr,
            completed.returncode,
            {name: (tmp_path / name).read_bytes() for name in contents},
        )

    assert run(candidate=True) == run(candidate=False)


# A standard stream that is closed at start gives GNU's diagnostics.
@pytest.mark.parametrize(
    ("args", "closed"),
    [
        ([], 0),
        (["a"], 0),
        (["a", "-", "a"], 0),
        (["-E", "cr", "-"], 0),
        (["a"], 1),
        (["missing"], 1),
        (["--help"], 1),
        (["a", "missing"], 2),
    ],
)
def test_closed_standard_stream_matches_coreutils(
    tmp_path: Path, args: list[str], closed: int
) -> None:
    # upstream: coreutils/tests/misc/write-errors.sh
    (tmp_path / "a").write_bytes(b"one\n")
    (tmp_path / "cr").write_bytes(b"\r")
    options: dict = {
        "cwd": tmp_path,
        "env": parity_env(),
        "stdin": subprocess.DEVNULL,
        "stdout": subprocess.PIPE,
        "stderr": subprocess.PIPE,
        "check": False,
        "timeout": BENCH_COMMAND_TIMEOUT_SEC,
        "preexec_fn": partial(os.close, closed),
    }
    ref = subprocess.run(["cat", *args], executable=str(COREUTILS_CAT), **options)
    bench = run_candidate(BENCH_CAT_DLL, args, **options)
    assert (bench.stdout, bench.stderr, bench.returncode) == (
        ref.stdout,
        ref.stderr,
        ref.returncode,
    )


# --help and --version print the exact GNU text.
@pytest.mark.parametrize("option", ["--help", "--version"])
def test_information_matches_coreutils(tmp_path: Path, option: str) -> None:
    # upstream: coreutils/tests/help/help-version.sh
    assert run_bench_cat([option], tmp_path) == run_system_cat([option], tmp_path)


# The run ends at the first output that a full device rejects, so later errors are not reported.
@pytest.mark.parametrize(
    "args",
    [
        ["--help"],
        ["--version"],
        ["file"],
        ["-n", "file"],
        ["missing"],
        ["missing", "file", "missing2"],
        ["empty", "missing", "file"],
        ["file", "missing"],
    ],
)
def test_full_stdout_matches_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: coreutils/tests/help/help-version.sh
    # upstream: coreutils/tests/misc/write-errors.sh
    (tmp_path / "file").write_bytes(b"one\ntwo\n")
    (tmp_path / "empty").write_bytes(b"")
    assert_failing_stdout_matches_reference(
        COREUTILS_CAT, BENCH_CAT_DLL, "cat", args, tmp_path, StdoutFailure.FULL
    )


# Usage errors match GNU. An ambiguous name lists the long options in the order of GNU's table.
@pytest.mark.parametrize(
    "args",
    [["--show"], ["--number-"], ["--n"], ["--show-ends=1"], ["-x"], ["-n", "--bogus", "--help"]],
)
def test_option_errors_match_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: coreutils/tests/misc/usage_vs_getopt.sh
    assert_result_matches_reference(
        run_system_cat(args, tmp_path),
        run_bench_cat(args, tmp_path),
        ignore_stderr_when_exit_nonzero=False,
    )


@pytest.mark.dafny_verify
@pytest.mark.parametrize("target", CAT_VERIFY_TARGETS, ids=lambda path: path.name)
def test_cat_modules_verify(target: Path) -> None:
    # upstream: none - Verifies the Dafny proof surface rather than an upstream runtime script.
    verify_cat_module(target)
