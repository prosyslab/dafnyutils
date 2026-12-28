"""Check tee stdin fan-out parity against GNU coreutils and verify proof surface."""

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

BENCH_TEE_DLL = bench_dll_path(ROOT, ROOT / "_build" / "bench" / "tee_bench.dll")
COREUTILS_TEE = coreutils_binary_path(ROOT, ROOT / "_build" / "coreutils" / "src" / "tee")
TEE_VERIFY_TARGETS = [
    ROOT / "bench" / "utils" / "tee" / "Spec/TeeSchema.dfy",
    ROOT / "bench" / "utils" / "tee" / "Impl/TeeCore.dfy",
    ROOT / "bench" / "utils" / "tee" / "Spec/TeeSpec.dfy",
    ROOT / "bench" / "utils" / "tee" / "Proof/TeeProof.dfy",
    ROOT / "bench" / "utils" / "tee" / "Impl/Tee.dfy",
]


@pytest.fixture(scope="session", autouse=True)
def build_tee_once(request: pytest.FixtureRequest) -> None:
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
            not BENCH_TEE_DLL.exists()
            or latest_bench_utility_source_mtime(ROOT, "tee") > BENCH_TEE_DLL.stat().st_mtime
        ):
            build_bench_utility(ROOT, "tee")
        if not COREUTILS_TEE.exists():
            build_coreutils_utility(ROOT, "tee")
        fcntl.flock(lock_file, fcntl.LOCK_UN)


def run_bench_tee(
    args: list[str],
    cwd: Path,
    *,
    input_data: bytes,
) -> tuple[bytes, bytes, int]:
    return run_bench_utility(BENCH_TEE_DLL, args, cwd, input_data=input_data)


def run_system_tee(
    args: list[str],
    cwd: Path,
    *,
    input_data: bytes,
) -> tuple[bytes, bytes, int]:
    return run_coreutils_utility(COREUTILS_TEE, "tee", args, cwd, input_data=input_data)


def assert_tee_parity(
    args: list[str],
    ref_cwd: Path,
    bench_cwd: Path,
    *,
    input_data: bytes,
) -> None:
    ref = run_system_tee(args, ref_cwd, input_data=input_data)
    bench = run_bench_tee(args, bench_cwd, input_data=input_data)
    assert_result_matches_reference(ref, bench)


# Stdin is copied to stdout and the named output file.
def test_writes_stdin_to_stdout_and_file_matches_coreutils() -> None:
    # upstream: coreutils/tests/tee/tee.sh
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd = Path(ref_tmp)
        bench_cwd = Path(bench_tmp)

        input_data = b"line\n"
        assert_tee_parity(["out"], ref_cwd, bench_cwd, input_data=input_data)

        assert (ref_cwd / "out").read_bytes() == input_data
        assert (bench_cwd / "out").read_bytes() == input_data


# Append mode keeps the existing file prefix and writes only new input to stdout.
def test_append_option_preserves_existing_prefix_matches_coreutils() -> None:
    # upstream: coreutils/tests/tee/append.sh
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd = Path(ref_tmp)
        bench_cwd = Path(bench_tmp)
        for cwd in [ref_cwd, bench_cwd]:
            (cwd / "out").write_bytes(b"line 1\n")

        input_data = b"line 2\n"
        assert_tee_parity(["-a", "out"], ref_cwd, bench_cwd, input_data=input_data)

        assert (ref_cwd / "out").read_bytes() == b"line 1\nline 2\n"
        assert (bench_cwd / "out").read_bytes() == b"line 1\nline 2\n"


# Empty append must leave a setuid file untouched, including its mode.
def test_empty_append_preserves_setuid_mode_matches_coreutils() -> None:
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd, bench_cwd = Path(ref_tmp), Path(bench_tmp)
        for cwd in (ref_cwd, bench_cwd):
            (cwd / "out").write_bytes(b"original")
            os.chmod(cwd / "out", 0o4755)

        assert_tee_parity(["-a", "out"], ref_cwd, bench_cwd, input_data=b"")
        for cwd in (ref_cwd, bench_cwd):
            assert (cwd / "out").read_bytes() == b"original"
            assert (cwd / "out").stat().st_mode & 0o7777 == 0o4755


# Appending through a symbolic link changes its referent and keeps the link.
def test_append_through_symlink_matches_coreutils() -> None:
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd, bench_cwd = Path(ref_tmp), Path(bench_tmp)
        for cwd in (ref_cwd, bench_cwd):
            (cwd / "target").write_bytes(b"prefix")
            (cwd / "alias").symlink_to("target")

        assert_tee_parity(["alias", "--append"], ref_cwd, bench_cwd, input_data=b"-tail")
        for cwd in (ref_cwd, bench_cwd):
            assert (cwd / "alias").is_symlink()
            assert (cwd / "target").read_bytes() == b"prefix-tail"


# Append opens a write-only file without requiring read permission.
def test_append_write_only_file_matches_coreutils() -> None:
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd, bench_cwd = Path(ref_tmp), Path(bench_tmp)
        for cwd in (ref_cwd, bench_cwd):
            (cwd / "out").write_bytes(b"prefix")
            os.chmod(cwd / "out", 0o200)

        try:
            assert_tee_parity(["-a", "out"], ref_cwd, bench_cwd, input_data=b"-tail")
        finally:
            for cwd in (ref_cwd, bench_cwd):
                os.chmod(cwd / "out", 0o600)
        for cwd in (ref_cwd, bench_cwd):
            assert (cwd / "out").read_bytes() == b"prefix-tail"


# Multiple output operands each receive the same stdin bytes.
def test_multiple_outputs_receive_same_data_matches_coreutils() -> None:
    # upstream: coreutils/tests/tee/tee.sh
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd = Path(ref_tmp)
        bench_cwd = Path(bench_tmp)

        input_data = b"payload\n"
        args = ["one", "two", "three"]
        assert_tee_parity(args, ref_cwd, bench_cwd, input_data=input_data)

        for name in args:
            assert (ref_cwd / name).read_bytes() == input_data
            assert (bench_cwd / name).read_bytes() == input_data


# Help output matches GNU byte for byte.
def test_help_exit_successfully_matches_coreutils() -> None:
    # upstream: coreutils/tests/help/help-version.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_result_matches_reference(
            run_system_tee(["--help"], cwd, input_data=b"ignored"),
            run_bench_tee(["--help"], cwd, input_data=b"ignored"),
        )


# Version output matches GNU byte for byte.
def test_version_exit_successfully_matches_coreutils() -> None:
    # upstream: coreutils/tests/help/help-version.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_result_matches_reference(
            run_system_tee(["--version"], cwd, input_data=b"ignored"),
            run_bench_tee(["--version"], cwd, input_data=b"ignored"),
        )


# A version request exits before a later invalid option is inspected.
def test_version_precedes_later_invalid_option() -> None:
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_result_matches_reference(
            run_system_tee(["--version", "-7022"], cwd, input_data=b"ignored"),
            run_bench_tee(["--version", "-7022"], cwd, input_data=b"ignored"),
        )


# Dafny modules for tee verify independently.
@pytest.mark.dafny_verify
def test_tee_verified_surface_targets() -> None:
    # upstream: none - Verifies the Dafny proof surface rather than an upstream runtime script.
    for target in TEE_VERIFY_TARGETS:
        run_dafny_verify(target)


# Failed output opens quote shell-sensitive names in GNU's conditional style.
@pytest.mark.parametrize("path", ["missing/a'b", "missing/a\tb", "missing/é", "missing/a\\b"])
def test_output_path_diagnostic_escaping_matches_coreutils(path: str) -> None:
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref = run_system_tee([path], Path(ref_tmp), input_data=b"")
        bench = run_bench_tee([path], Path(bench_tmp), input_data=b"")
        assert_result_matches_reference(ref, bench, ignore_stderr_when_exit_nonzero=False)


def run_both_in_copies(args: list[str], tmp_path: Path, **options) -> None:
    results = []
    for side in ("gnu", "candidate"):
        cwd = tmp_path / side
        cwd.mkdir(exist_ok=True)
        run_options = {
            "cwd": cwd,
            "env": parity_env(),
            "stdout": subprocess.PIPE,
            "stderr": subprocess.PIPE,
            "check": False,
            "timeout": BENCH_COMMAND_TIMEOUT_SEC,
            **options,
        }
        if side == "gnu":
            done = subprocess.run(["tee", *args], executable=str(COREUTILS_TEE), **run_options)
        else:
            done = run_candidate(BENCH_TEE_DLL, args, **run_options)
        files = {path.name: path.read_bytes() for path in cwd.iterdir() if path.is_file()}
        results.append((done.stdout, done.stderr, done.returncode, files))
    assert results[1] == results[0]


# A closed standard input fails the read and then the close; the files are still created.
@pytest.mark.parametrize("args", [[], ["a"], ["missing/x", "a"]])
def test_closed_stdin_matches_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: coreutils/tests/misc/write-errors.sh
    run_both_in_copies(args, tmp_path, stdin=subprocess.DEVNULL, preexec_fn=partial(os.close, 0))


# Errors are reported in the order GNU meets them: opening, standard output, writing, reading.
@pytest.mark.parametrize(
    "args", [["missing/x", "/dev/full", "a", "."], ["/dev/full", "missing/x"], ["a", "/dev/full"]]
)
def test_failed_outputs_match_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: coreutils/tests/tee/tee.sh
    with open("/dev/full", "wb") as full:
        run_both_in_copies(args, tmp_path, input=b"data\n", stdout=full)


# A failed write of the help or version text is reported as usual.
@pytest.mark.parametrize("args", [["--help"], ["--version"]])
def test_full_stdout_of_texts_matches_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: coreutils/tests/misc/write-errors.sh
    assert_failing_stdout_matches_reference(
        COREUTILS_TEE, BENCH_TEE_DLL, "tee", args, tmp_path, StdoutFailure.FULL
    )


# Nothing is written to standard output for empty input, so a full device does not matter.
def test_empty_input_with_full_stdout_matches_coreutils(tmp_path: Path) -> None:
    with open("/dev/full", "wb") as full:
        run_both_in_copies(["a"], tmp_path, input=b"", stdout=full)


# Option errors name the option as GNU does.
@pytest.mark.parametrize(
    "args", [["--append=1"], ["--help=1"], ["-x"], ["--x"], ["-p=1"], ["--help", "--bogus"]]
)
def test_option_errors_match_coreutils(tmp_path: Path, args: list[str]) -> None:
    # upstream: coreutils/tests/misc/usage_vs_getopt.sh
    run_both_in_copies(args, tmp_path, input=b"ignored")
