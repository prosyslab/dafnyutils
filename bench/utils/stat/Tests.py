"""Check numeric stat parity against GNU coreutils and verify its Dafny proof surface."""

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
    run_bench_utility,
    run_coreutils_utility,
    run_dafny_verify,
)

ROOT = evaluation_target_root(Path(__file__).resolve().parents[3])
BENCH_STAT_DLL = bench_dll_path(ROOT, ROOT / "_build" / "bench" / "stat_bench.dll")
COREUTILS_STAT = coreutils_binary_path(ROOT, ROOT / "_build" / "coreutils" / "src" / "stat")
COREUTILS_CP = COREUTILS_STAT.with_name("cp")
STAT_VERIFY_TARGETS = [
    ROOT / "bench" / "utils" / "stat" / "Spec/StatSchema.dfy",
    ROOT / "bench" / "utils" / "stat" / "Impl/StatCore.dfy",
    ROOT / "bench" / "utils" / "stat" / "Spec/StatSpec.dfy",
    ROOT / "bench" / "utils" / "stat" / "Proof/StatProof.dfy",
    ROOT / "bench" / "utils" / "stat" / "Impl/Stat.dfy",
]


@pytest.fixture(scope="session", autouse=True)
def build_stat_once(request: pytest.FixtureRequest) -> None:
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
            not BENCH_STAT_DLL.exists()
            or latest_bench_utility_source_mtime(ROOT, "stat") > BENCH_STAT_DLL.stat().st_mtime
        ):
            build_bench_utility(ROOT, "stat")
        if not COREUTILS_STAT.exists():
            build_coreutils_utility(ROOT, "stat")
        fcntl.flock(lock_file, fcntl.LOCK_UN)


def parity_env() -> dict[str, str]:
    env = os.environ.copy()
    env["LC_ALL"] = "C"
    env["LANG"] = "C"
    env["TZ"] = "UTC0"
    return env


def assert_stat_parity(args: list[str], cwd: Path) -> None:
    env = parity_env()
    reference = run_coreutils_utility(COREUTILS_STAT, "stat", args, cwd, env=env)
    bench = run_bench_utility(BENCH_STAT_DLL, args, cwd, env=env)
    assert_result_matches_reference(reference, bench)


# Timestamp regression: the whole-second %Y case preserves GNU's epoch-relative result.
def test_mtime_seconds_match_coreutils_nanoseconds_case() -> None:
    # upstream: coreutils/tests/stat/stat-nanoseconds.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        path = cwd / "k"
        path.write_bytes(b"")
        os.utime(path, ns=(67_413_023_456_789, 67_413_023_456_789))

        reference = run_coreutils_utility(
            COREUTILS_STAT,
            "stat",
            ["--format", "%Y", path.name],
            cwd,
            env=parity_env(),
        )
        assert reference == (b"67413\n", b"", 0)
        bench = run_bench_utility(
            BENCH_STAT_DLL,
            ["--format", "%Y", path.name],
            cwd,
            env=parity_env(),
        )
        assert_result_matches_reference(reference, bench)


@pytest.mark.parametrize(
    "args",
    [
        ["--format", "%f", "link1"],
        ["--format", "%f", "link1/"],
        ["--format", "%f", "link2"],
        ["-L", "--format", "%f", "link2"],
        ["--format", "%f", "link2/"],
    ],
)
# Trailing-slash regression: one symlink lookup rule matches GNU for the selected argument form.
def test_symlink_trailing_slash_policy_matches_coreutils(args: list[str]) -> None:
    # upstream: coreutils/tests/stat/stat-slash.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        (cwd / "file").write_bytes(b"")
        (cwd / "dir").mkdir()
        (cwd / "link1").symlink_to("file")
        (cwd / "link2").symlink_to("dir")

        assert_stat_parity(args, cwd)


# Upstream formatting regression: --format emits one newline for each operand.
def test_format_adds_newline_for_each_operand() -> None:
    # upstream: coreutils/tests/stat/stat-printf.pl
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        (cwd / "first").write_bytes(b"x")
        (cwd / "second").write_bytes(b"y")

        assert_stat_parity(["--format", "%s", "first", "second"], cwd)


# Special-file regression: copied FIFOs retain the same raw kind and permission bits.
def test_copied_fifo_raw_modes_match_coreutils() -> None:
    # upstream: coreutils/tests/cp/preserve-mode.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        os.mkfifo(cwd / "fifo")
        copied = run_coreutils_utility(
            COREUTILS_CP,
            "cp",
            ["-a", "--no-preserve=mode", "fifo", "fifo_copy"],
            cwd,
            env=parity_env(),
        )
        assert copied == (b"", b"", 0)

        args = ["--format", "%f", "fifo", "fifo_copy"]
        reference = run_coreutils_utility(COREUTILS_STAT, "stat", args, cwd, env=parity_env())
        assert reference[0].splitlines()[0] == reference[0].splitlines()[1]
        bench = run_bench_utility(BENCH_STAT_DLL, args, cwd, env=parity_env())
        assert_result_matches_reference(reference, bench)


@pytest.mark.parametrize("args", [["--help"], ["--version"]])
# User-interface regression: one standard informational mode terminates successfully.
def test_help_and_version_exit_successfully(args: list[str]) -> None:
    # upstream: coreutils/tests/help/help-version.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        reference = run_coreutils_utility(COREUTILS_STAT, "stat", args, cwd)
        bench = run_bench_utility(BENCH_STAT_DLL, args, cwd)
        assert_result_matches_reference(reference, bench)


# Proof regression: schema, implementation, specification, proof, and entry point must all verify.
@pytest.mark.dafny_verify
@pytest.mark.parametrize("target", STAT_VERIFY_TARGETS)
def test_stat_dafny_verifies(target: Path) -> None:
    # upstream: none - verifies the repository's Dafny proof surface
    run_dafny_verify(target)


# Missing names use GNU's always-quoted shell path rendering.
@pytest.mark.parametrize("path", ["a'b", "a\tb", "é", "a\\b"])
def test_missing_path_diagnostic_escaping_matches_coreutils(path: str) -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        env = parity_env()
        args = ["-c", "%s", path]
        ref = run_coreutils_utility(COREUTILS_STAT, "stat", args, cwd, env=env)
        bench = run_bench_utility(BENCH_STAT_DLL, args, cwd, env=env)
        assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


def assert_exact_parity(args: list[str], cwd: Path, extra: dict[str, str] | None = None) -> None:
    env = parity_env() | (extra or {})
    reference = run_coreutils_utility(COREUTILS_STAT, "stat", args, cwd, env=env)
    bench = run_bench_utility(BENCH_STAT_DLL, args, cwd, env=env)
    assert_result_matches_reference(reference, bench, ignore_stderr_when_exit_nonzero=False)


# A missing operand is reported before the missing format matters.
@pytest.mark.parametrize("args", [[], ["-L"], ["--"], ["-c", "%s"]])
def test_missing_operand_matches_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: coreutils/tests/stat/stat-printf.pl
    assert_exact_parity(args, tmp_path)


# GNU refuses anything between the two '%' and a format that ends in a directive, at the first FILE
# that it can stat.
@pytest.mark.parametrize(
    "args",
    [
        ["-c", "[%5%]", "a"],
        ["-c", "%5", "a", "a"],
        ["-c", "%s %'%", "missing", "a", "other"],
        ["-c", "x%.3%", "missing"],
        ["-c", "%-5%%n", "a"],
    ],
)
def test_invalid_directive_matches_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: coreutils/tests/stat/stat-printf.pl
    (tmp_path / "a").write_bytes(b"ab")
    assert_exact_parity(args, tmp_path)


# GNU reads the format as bytes: a conversion that it does not know prints '?' and takes one byte.
@pytest.mark.parametrize("fmt", ["%é|%k|%5q|%-#0 .3k", "%H|%Hq|%L%Lq|%LH", "%", "%%%", "a\\n%s\n"])
def test_unknown_conversions_match_coreutils(tmp_path: Path, fmt: str) -> None:
    # upstream: coreutils/tests/stat/stat-printf.pl
    (tmp_path / "a").write_bytes(b"ab")
    assert_exact_parity(["-c", fmt, "a", "a"], tmp_path)


@pytest.mark.parametrize("style", ["bogus", "", "sh", "shell-esc", "a'b", "c", "shell", "lit"])
def test_quoting_style_warning_matches_coreutils(tmp_path: Path, style: str) -> None:
    # upstream: coreutils/tests/stat/stat-printf.pl
    (tmp_path / "a").write_bytes(b"ab")
    for args in (["-c", "%%N", "missing", "a"], ["-c", "%s", "a"]):
        assert_exact_parity(args, tmp_path, {"QUOTING_STYLE": style})


@pytest.mark.parametrize(
    "args",
    [
        ["-c", "%s", "a"],
        ["-c", "%s", "a", "missing"],
        ["-c", "%s", "missing"],
        ["-c", "ab%5%", "a"],
        ["--help"],
    ],
)
@pytest.mark.parametrize("failure", [StdoutFailure.FULL, StdoutFailure.CLOSED])
def test_failed_stdout_matches_coreutils(
    tmp_path: Path, args: list[str], failure: StdoutFailure
) -> None:
    # upstream: coreutils/tests/misc/write-errors.sh
    (tmp_path / "a").write_bytes(b"ab")
    assert_failing_stdout_matches_reference(
        COREUTILS_STAT, BENCH_STAT_DLL, "stat", args, tmp_path, failure
    )


# What the benchmark leaves out is named as not supported, never as invalid.
@pytest.mark.parametrize(
    ("args", "feature"),
    [
        (["a"], "output without '--format'"),
        (["-t", "a"], "option '-t'"),
        (["-t"], "option '-t'"),
        (["--file-system", "a"], "option '--file-system'"),
        (["--printf=%s", "a"], "option '--printf'"),
        (["--cached", "never", "-c", "%s", "a"], "option '--cached'"),
        (["-c", "%s %n", "a"], "directive '%n'"),
        (["-c", "%Hd,%Ld", "a"], "directive '%Hd'"),
        (["-c", "%-5s%5%", "missing"], "directive '%-5s'"),
        (["-c", "%.3Y", "a"], "directive '%.3Y'"),
        (["-c", "%s", "a", "-"], "operand '-'"),
    ],
)
def test_left_out_input_is_not_supported(tmp_path: Path, args: list[str], feature: str) -> None:
    # upstream: none - the diagnostic of this benchmark
    (tmp_path / "a").write_bytes(b"ab")
    bench = run_bench_utility(BENCH_STAT_DLL, args, tmp_path, env=parity_env())
    assert bench == (b"", f"stat: {feature} is not supported by this benchmark\n".encode(), 1)
