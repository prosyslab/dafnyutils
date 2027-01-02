"""Check du apparent-byte parity against GNU coreutils and verify proof surface."""

import fcntl
import os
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

BENCH_DU_DLL = bench_dll_path(ROOT, ROOT / "_build" / "bench" / "du_bench.dll")
COREUTILS_DU = coreutils_binary_path(ROOT, ROOT / "_build" / "coreutils" / "src" / "du")
DU_VERIFY_TARGETS = [
    ROOT / "bench" / "utils" / "du" / "Spec/DuSchema.dfy",
    ROOT / "bench" / "utils" / "du" / "Impl/DuCore.dfy",
    ROOT / "bench" / "utils" / "du" / "Spec/DuSpec.dfy",
    ROOT / "bench" / "utils" / "du" / "Proof/DuProof.dfy",
    ROOT / "bench" / "utils" / "du" / "Impl/Du.dfy",
]


@pytest.fixture(scope="session", autouse=True)
def build_du_once(request: pytest.FixtureRequest) -> None:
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
            not BENCH_DU_DLL.exists()
            or latest_bench_utility_source_mtime(ROOT, "du") > BENCH_DU_DLL.stat().st_mtime
        ):
            build_bench_utility(ROOT, "du")
        if not COREUTILS_DU.exists():
            build_coreutils_utility(ROOT, "du")
        fcntl.flock(lock_file, fcntl.LOCK_UN)


def run_bench_du(
    args: list[str], cwd: Path, env: dict[str, str] | None = None
) -> tuple[bytes, bytes, int]:
    return run_bench_utility(BENCH_DU_DLL, args, cwd, env=env)


def run_system_du(
    args: list[str], cwd: Path, env: dict[str, str] | None = None
) -> tuple[bytes, bytes, int]:
    return run_coreutils_utility(COREUTILS_DU, "du", args, cwd, env=env)


def assert_du_parity(args: list[str], cwd: Path, env: dict[str, str] | None = None) -> None:
    assert_result_matches_reference(
        run_system_du(args, cwd, env),
        run_bench_du(args, cwd, env),
        ignore_stderr_when_exit_nonzero=False,
    )


def make_files(cwd: Path) -> None:
    """Files of every kind that du counts without descending into a directory."""
    (cwd / "file").write_bytes(b"abc")
    (cwd / "other").write_bytes(b"payload")
    (cwd / "link").symlink_to("file")
    (cwd / "dangling").symlink_to("nowhere")
    os.link(cwd / "file", cwd / "hard")
    os.mkfifo(cwd / "fifo")


def test_regular_file_bytes_match_coreutils() -> None:
    # upstream: coreutils/tests/du/basic.sh
    # upstream: coreutils/tests/du/apparent.sh
    # upstream: coreutils/tests/du/two-args.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        _ = (cwd / "alpha.txt").write_bytes(b"abcdef\n")

        assert_du_parity(["-b", "alpha.txt"], cwd)


def test_multiple_file_operands_match_coreutils() -> None:
    # upstream: coreutils/tests/du/basic.sh
    # upstream: coreutils/tests/du/apparent.sh
    # upstream: coreutils/tests/du/two-args.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        _ = (cwd / "empty").write_bytes(b"")
        _ = (cwd / "payload").write_bytes(b"payload")

        assert_du_parity(["--bytes", "empty", "payload"], cwd)


def test_apparent_size_block_size_one_matches_coreutils() -> None:
    # upstream: coreutils/tests/du/basic.sh
    # upstream: coreutils/tests/du/apparent.sh
    # upstream: coreutils/tests/du/two-args.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        _ = (cwd / "data.bin").write_bytes(b"\x00\x01\x02\x03")

        assert_du_parity(["--apparent-size", "--block-size=1", "data.bin"], cwd)


def test_summarize_regular_file_matches_coreutils() -> None:
    # upstream: coreutils/tests/du/basic.sh
    # upstream: coreutils/tests/du/apparent.sh
    # upstream: coreutils/tests/du/two-args.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        _ = (cwd / "one").write_bytes(b"12345")

        assert_du_parity(["-b", "-s", "one"], cwd)


def test_missing_file_diagnostic_matches_coreutils() -> None:
    # upstream: coreutils/tests/du/basic.sh
    # upstream: coreutils/tests/du/apparent.sh
    # upstream: coreutils/tests/du/two-args.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)

        assert_du_parity(["-b", "missing"], cwd)


# The size comes from the status: an unreadable file, a /proc file and a link are not read.
@pytest.mark.parametrize(
    "args",
    [
        ["-b", "unread"],
        ["-b", "/proc/self/status"],
        ["-b", "dangling", "link"],
        ["-b", "fifo", "/dev/null"],
    ],
)
def test_size_is_taken_from_the_status(args: list[str]) -> None:
    # upstream: coreutils/tests/du/no-x.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        make_files(cwd)
        (cwd / "unread").write_bytes(b"1234567")
        (cwd / "unread").chmod(0)

        assert_du_parity(args, cwd)


# A file is counted once, also through a hard link, another spelling or a link given twice.
@pytest.mark.parametrize(
    "args",
    [
        ["-b", "file", "file", "other"],
        ["-b", "hard", "file"],
        ["-b", "file", "./file"],
        ["-b", "link", "link", "file"],
    ],
)
def test_repeated_files_are_counted_once(args: list[str]) -> None:
    # upstream: coreutils/tests/du/hard-link.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        make_files(cwd)

        assert_du_parity(args, cwd)


# Names: empty operands, trailing slashes and names that need quoting.
@pytest.mark.parametrize(
    "args",
    [
        ["-b", "file", "", "other"],
        ["-b", "file//", "file/"],
        ["-b", "link/"],
        ["-b", "no'file", "no file", "noé", "a" * 300],
        ["-b", "--", "-b"],
        ["-b", "-"],
    ],
)
def test_operand_names_match_coreutils(args: list[str]) -> None:
    # upstream: coreutils/tests/du/trailing-slash.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        make_files(cwd)

        assert_du_parity(args, cwd)


# The last of -b and -B decides the unit, and GNU refuses a bad SIZE where it stands.
@pytest.mark.parametrize(
    "args",
    [
        ["-B", "1024", "-b", "other"],
        ["-b", "--block-size=+01", "other"],
        ["-b", "-B0b1", "other"],
        ["-b", "--block-size=bogus", "other"],
        ["-b", "-B1x", "other"],
        ["-b", "-B", "08", "other"],
        ["-b", "-B", "0K", "other"],
        ["-b", "--block=1e", "other"],
        ["-b", "-B", "18446744073709551616", "other"],
        ["-b", "-B", "1Y", "other"],
        ["-b", "-B", "", "other"],
        ["-B", "x" * 100000, "-b", "other"],
        ["-Z", "-Bx", "--help"],
    ],
)
def test_block_size_matches_coreutils(args: list[str]) -> None:
    # upstream: coreutils/tests/du/apparent.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        make_files(cwd)

        assert_du_parity(args, cwd)


# GNU reports each command-line error and reads on; --help and --version still end the run.
@pytest.mark.parametrize(
    "args",
    [
        ["--bogus"],
        ["-b", "-Z", "-Y", "file"],
        ["-bZ", "file"],
        ["--s", "file"],
        ["--bytes=1", "file"],
        ["-b", "file", "-B"],
        ["-Z", "--help"],
        ["-Z", "--version"],
        ["--hel", "--bogus"],
        ["-b", "-B", "x", "--bogus", "file"],
        ["-b", "--block-size=1x", "-Z", "file"],
        ["-b", "--block-size=0", "--bogus", "file"],
        ["-b", "-Z", "-B", "x", "file"],
        ["-b", "-B", "x", "--help"],
        ["-b", "-B", "1", "-B", "x", "-B"],
        ["-b", "-B", "99999999999999999999999", "-Z", "file"],
    ],
)
def test_command_line_errors_match_coreutils(args: list[str]) -> None:
    # upstream: coreutils/tests/misc/invalid-opt.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        make_files(cwd)

        assert_du_parity(args, cwd)


# POSIXLY_CORRECT ends the options at the first operand.
def test_posixly_correct_stops_at_the_first_operand() -> None:
    # upstream: none - getopt_long behavior that the shared reader follows.
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        make_files(cwd)

        assert_du_parity(["-b", "file", "-s"], cwd, env={**parity_env(), "POSIXLY_CORRECT": "1"})


def test_help_and_version_match_coreutils() -> None:
    # upstream: coreutils/tests/help/help-version.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        for args in (["--help"], ["--version"]):
            assert_du_parity(args, cwd)


# A failed write ends the run at the first line that cannot be written.
@pytest.mark.parametrize("failure", list(StdoutFailure))
@pytest.mark.parametrize(
    "args",
    [["-b", "file"], ["-b", "missing", "file", "gone"], ["-b", "file", "file"], ["--version"]],
)
def test_failed_output_matches_coreutils(args: list[str], failure: StdoutFailure) -> None:
    # upstream: coreutils/tests/misc/write-errors.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        make_files(cwd)

        assert_failing_stdout_matches_reference(
            COREUTILS_DU, BENCH_DU_DLL, "du", args, cwd, failure
        )


# Left-out features are reported as unsupported, never as invalid input.
@pytest.mark.parametrize(
    ("args", "feature"),
    [
        (["alpha.txt"], b"disk usage without '--bytes'"),
        (["-b", "-B1024", "alpha.txt"], b"a unit other than one byte"),
        (["--apparent-size", "alpha.txt"], b"a unit other than one byte"),
        (["-b", "."], b"directory '.'"),
        (["-b"], b"directory '.'"),
        (["-bh", "alpha.txt"], b"option '-h'"),
        (["-b", "--max-depth=1", "alpha.txt"], b"option '--max-depth'"),
    ],
)
def test_left_out_features_report_benchmark_diagnostic(args: list[str], feature: bytes) -> None:
    # upstream: none - Documents this benchmark slice's explicit rejection of left-out features.
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        _ = (cwd / "alpha.txt").write_bytes(b"abcdef\n")
        stdout, stderr, exit_code = run_bench_du(args, cwd)

    assert stdout == b""
    assert stderr == b"du: " + feature + b" is not supported by this benchmark\n"
    assert exit_code == 1


def test_deferred_du_regressions_inventory() -> None:
    # du/8gb.sh, du/long-from-unreadable.sh, du/no-deref.sh, and du/threshold.sh.
    # Not ported yet: default block accounting, recursive directory traversal,
    # inode mode, symlink dereference policy, mount/device boundaries, huge sparse
    # files, unreadable directories, thresholds, totals, and max-depth.
    # Not ported yet: --files0-from requires NUL-delimited operand streams and
    # directory-stdin exclusion checks outside this slice.
    # upstream: coreutils/tests/du/basic.sh
    # upstream: coreutils/tests/du/2g.sh
    # upstream: coreutils/tests/du/8gb.sh
    # upstream: coreutils/tests/du/bind-mount-dir-cycle.sh
    # upstream: coreutils/tests/du/files0-from.pl
    # upstream: coreutils/tests/du/files0-from-dir.sh
    # upstream: coreutils/tests/du/inodes.sh
    # upstream: coreutils/tests/du/long-from-unreadable.sh
    # upstream: coreutils/tests/du/max-depth.sh
    # upstream: coreutils/tests/du/no-deref.sh
    # upstream: coreutils/tests/du/one-file-system.sh
    # upstream: coreutils/tests/du/threshold.sh
    pytest.skip("requires deferred du filesystem metadata or operand-source behavior")


@pytest.mark.dafny_verify
@pytest.mark.parametrize("target", DU_VERIFY_TARGETS, ids=lambda path: path.name)
def test_du_verified_surface_targets(target: Path) -> None:
    # upstream: none - Verifies the Dafny proof surface rather than an upstream runtime script.
    run_dafny_verify(target)


# A file name is printed as UTF-8 bytes.
def test_escape_audit_success_unicode() -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        name = "p2rhé3s1o5k-535"
        (cwd / name).write_bytes(b"content\n")
        assert_du_parity(["-b", name], cwd)


# Access errors use GNU's always-quoted shell rendering.
@pytest.mark.parametrize("path", ["x'y", "x;y", "é", "nl\nx"])
def test_escape_audit_missing_file(path: str) -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        assert_du_parity(["-b", path], Path(tmp_dir))
