"""Check mv rename parity against GNU coreutils and verify its Dafny proof surface."""

import fcntl
import os
import re
import shutil
import stat
import subprocess
import tempfile
from pathlib import Path

import pytest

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

DEFAULT_COREUTILS_MV = ROOT / "_build" / "coreutils" / "src" / "mv"
BENCH_MV_DLL = bench_dll_path(ROOT, ROOT / "_build" / "bench" / "mv_bench.dll")
COREUTILS_MV = coreutils_binary_path(ROOT, DEFAULT_COREUTILS_MV)
MV_VERIFY_TARGETS = [
    ROOT / "bench" / "utils" / "mv" / "Spec/MvSchema.dfy",
    ROOT / "bench" / "utils" / "mv" / "Impl/MvCore.dfy",
    ROOT / "bench" / "utils" / "mv" / "Spec/MvSpec.dfy",
    ROOT / "bench" / "utils" / "mv" / "Proof/MvProof.dfy",
    ROOT / "bench" / "utils" / "mv" / "Impl/Mv.dfy",
]


@pytest.fixture(scope="session", autouse=True)
def build_mv_once(request: pytest.FixtureRequest) -> None:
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
            not BENCH_MV_DLL.exists()
            or latest_bench_utility_source_mtime(ROOT, "mv") > BENCH_MV_DLL.stat().st_mtime
        ):
            build_bench_utility(ROOT, "mv")
        if not COREUTILS_MV.exists():
            build_coreutils_utility(ROOT, "mv")
        fcntl.flock(lock_file, fcntl.LOCK_UN)


def run_bench_mv(args: list[str], cwd: Path) -> tuple[bytes, bytes, int]:
    return run_bench_utility(BENCH_MV_DLL, args, cwd)


def run_system_mv(args: list[str], cwd: Path) -> tuple[bytes, bytes, int]:
    return run_coreutils_utility(COREUTILS_MV, "mv", args, cwd)


def assert_same_result(
    ref_result: tuple[bytes, bytes, int],
    bench_result: tuple[bytes, bytes, int],
    *,
    ignore_stderr_when_exit_nonzero: bool = True,
) -> None:
    def normalize_help_hint(stderr: bytes) -> bytes:
        text = stderr.decode("latin1")
        text = re.sub(
            r"Try '.*mv --help' for more information\.\n",
            "Try 'mv --help' for more information.\n",
            text,
        )
        return text.encode("latin1")

    assert_result_matches_reference(
        ref_result,
        bench_result,
        ignore_stderr_when_exit_nonzero=ignore_stderr_when_exit_nonzero,
        stderr_normalizer=normalize_help_hint,
    )


# Operand and file failures quote names using GNU's unconditional shell style.
@pytest.mark.parametrize(
    "args",
    [
        ["apost'rophe"],
        ["missing/tab\tname", "destination"],
        ["missing/é", "destination"],
        ["source", "second", "missing/semicolon;dir"],
    ],
)
def test_operand_failure_shell_quoting_matches_coreutils(args: list[str]) -> None:
    # upstream: coreutils/tests/mv/diag.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_same_result(
            run_system_mv(args, cwd),
            run_bench_mv(args, cwd),
            ignore_stderr_when_exit_nonzero=False,
        )


# Invalid mode values are diagnosed with GNU's locale quote style.
@pytest.mark.parametrize("arg", ["--backup=bad'apostrophe", "--update=bad\tvalue", "--backup=é"])
def test_invalid_mode_locale_quoting_matches_coreutils(arg: str) -> None:
    # upstream: coreutils/tests/mv/diag.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        args = [arg, "source", "destination"]
        assert_same_result(
            run_system_mv(args, cwd),
            run_bench_mv(args, cwd),
            ignore_stderr_when_exit_nonzero=False,
        )


# Usage errors match getopt_long and argmatch; values are checked in the order that GNU uses.
@pytest.mark.parametrize(
    "args",
    [
        ["-vQ", "a", "b"],
        ["-vé", "a", "b"],
        ["--bogus=1", "a", "b"],
        ["--no-c", "a", "b"],
        ["--s", "a", "b"],
        ["--no-cl=1", "a", "b"],
        ["--target-directory"],
        ["-vt"],
        ["--update=bad", "--bogus"],
        ["--bogus", "--update=bad"],
        ["--update=no", "a", "b"],
        ["--backup=bad", "--bogus"],
        ["--backup=bad", "a"],
        ["-t", "d", "-t", "d", "--help"],
        ["--version", "--bogus"],
        ["a", "b", "-Q"],
        ["--exchange", "--bogus", "a", "b"],
        ["-i", "--update=bad", "a", "b"],
        ["--update=bad", "a", "b"],
        ["-t", "d", "-t", "d", "a"],
        ["-Z", "-t"],
    ],
)
def test_option_errors_match_coreutils(args: list[str]) -> None:
    # upstream: coreutils/tests/misc/invalid-opt.pl
    # upstream: coreutils/tests/mv/diag.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_same_result(
            run_system_mv(args, cwd),
            run_bench_mv(args, cwd),
            ignore_stderr_when_exit_nonzero=False,
        )


# Optional values need "=", abbreviated words are accepted, and a suffix alone enables backups.
@pytest.mark.parametrize(
    "options",
    [
        ["--backup"],
        ["--up"],
        ["--backup=nu"],
        ["--update=o"],
        ["-S", ".old"],
        ["--backup=off", "-b"],
    ],
)
def test_option_values_match_coreutils(options: list[str]) -> None:
    # upstream: coreutils/tests/mv/backup-dir.sh
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        for cwd in (Path(ref_tmp), Path(bench_tmp)):
            _ = (cwd / "a").write_bytes(b"new\n")
            _ = (cwd / "b").write_bytes(b"old\n")
            os.utime(cwd / "b", (0, 0))
        args = [*options, "-v", "a", "b"]
        assert_same_result(run_system_mv(args, Path(ref_tmp)), run_bench_mv(args, Path(bench_tmp)))
        names = sorted(path.name for path in Path(ref_tmp).iterdir())
        assert names == sorted(path.name for path in Path(bench_tmp).iterdir())


# Verbose rename output shell quotes both source and destination names.
def test_verbose_rename_shell_quoting_matches_coreutils() -> None:
    # upstream: coreutils/tests/mv/diag.sh
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd = Path(ref_tmp)
        bench_cwd = Path(bench_tmp)
        for cwd in (ref_cwd, bench_cwd):
            (cwd / "source'name").write_bytes(b"data")
        args = ["-v", "source'name", "target\tname"]
        assert_same_result(run_system_mv(args, ref_cwd), run_bench_mv(args, bench_cwd))


# Rename failures quote both path arguments under GNU's shell style.
def test_rename_failure_shell_quoting_matches_coreutils() -> None:
    # upstream: coreutils/tests/mv/diag.sh
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd = Path(ref_tmp)
        bench_cwd = Path(bench_tmp)
        for cwd in (ref_cwd, bench_cwd):
            (cwd / "source'name").write_bytes(b"data")
            (cwd / "target;dir").mkdir()
        args = ["-T", "source'name", "target;dir"]
        assert_same_result(
            run_system_mv(args, ref_cwd),
            run_bench_mv(args, bench_cwd),
            ignore_stderr_when_exit_nonzero=False,
        )


# Debug skips render the destination with GNU's shell quote style.
@pytest.mark.parametrize("options", [["--debug", "-n"], ["--update=none-fail"]])
def test_skipped_target_shell_quoting_matches_coreutils(options: list[str]) -> None:
    # upstream: coreutils/tests/mv/diag.sh
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd = Path(ref_tmp)
        bench_cwd = Path(bench_tmp)
        for cwd in (ref_cwd, bench_cwd):
            (cwd / "source").write_bytes(b"new")
            (cwd / "target'apostrophe").write_bytes(b"old")
        args = [*options, "source", "target'apostrophe"]
        assert_same_result(
            run_system_mv(args, ref_cwd),
            run_bench_mv(args, bench_cwd),
            ignore_stderr_when_exit_nonzero=False,
        )


# Backup verbose output applies shell quoting to the generated backup name.
def test_backup_verbose_shell_quoting_matches_coreutils() -> None:
    # upstream: coreutils/tests/mv/diag.sh
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd = Path(ref_tmp)
        bench_cwd = Path(bench_tmp)
        for cwd in (ref_cwd, bench_cwd):
            (cwd / "source'name").write_bytes(b"new")
            (cwd / "target;name").write_bytes(b"old")
        args = ["-v", "--backup=simple", "source'name", "target;name"]
        assert_same_result(run_system_mv(args, ref_cwd), run_bench_mv(args, bench_cwd))


def test_missing_operand_and_destination_match_coreutils() -> None:
    # upstream: coreutils/tests/mv/diag.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_same_result(run_system_mv([], cwd), run_bench_mv([], cwd))
        assert_same_result(run_system_mv(["source"], cwd), run_bench_mv(["source"], cwd))


def test_rename_regular_file_preserves_contents() -> None:
    # upstream: coreutils/tests/mv/diag.sh
    # upstream: coreutils/tests/mv/mv-n.sh
    # upstream: coreutils/tests/mv/no-target-dir.sh
    # upstream: coreutils/tests/mv/mv-special-1.sh
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd = Path(ref_tmp)
        bench_cwd = Path(bench_tmp)
        for cwd in [ref_cwd, bench_cwd]:
            (cwd / "source.txt").write_bytes(b"payload\n")

        args = ["source.txt", "renamed.txt"]
        ref = run_system_mv(args, ref_cwd)
        bench = run_bench_mv(args, bench_cwd)
        assert_same_result(ref, bench)

        assert not (ref_cwd / "source.txt").exists()
        assert not (bench_cwd / "source.txt").exists()
        assert (ref_cwd / "renamed.txt").read_bytes() == b"payload\n"
        assert (bench_cwd / "renamed.txt").read_bytes() == b"payload\n"


def test_move_file_into_existing_directory_with_verbose_output() -> None:
    # upstream: coreutils/tests/mv/diag.sh
    # upstream: coreutils/tests/mv/mv-n.sh
    # upstream: coreutils/tests/mv/no-target-dir.sh
    # upstream: coreutils/tests/mv/mv-special-1.sh
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd = Path(ref_tmp)
        bench_cwd = Path(bench_tmp)
        for cwd in [ref_cwd, bench_cwd]:
            (cwd / "dest").mkdir()
            (cwd / "source.txt").write_bytes(b"payload\n")

        args = ["-v", "source.txt", "dest"]
        ref = run_system_mv(args, ref_cwd)
        bench = run_bench_mv(args, bench_cwd)
        assert_same_result(ref, bench)

        assert (ref_cwd / "dest" / "source.txt").read_bytes() == b"payload\n"
        assert (bench_cwd / "dest" / "source.txt").read_bytes() == b"payload\n"


def test_target_directory_option_moves_multiple_sources() -> None:
    # upstream: coreutils/tests/mv/diag.sh
    # upstream: coreutils/tests/mv/mv-n.sh
    # upstream: coreutils/tests/mv/no-target-dir.sh
    # upstream: coreutils/tests/mv/mv-special-1.sh
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd = Path(ref_tmp)
        bench_cwd = Path(bench_tmp)
        for cwd in [ref_cwd, bench_cwd]:
            (cwd / "dest").mkdir()
            (cwd / "a.txt").write_bytes(b"a\n")
            (cwd / "b.txt").write_bytes(b"b\n")

        args = ["-t", "dest", "a.txt", "b.txt"]
        ref = run_system_mv(args, ref_cwd)
        bench = run_bench_mv(args, bench_cwd)
        assert_same_result(ref, bench)

        for name, payload in [("a.txt", b"a\n"), ("b.txt", b"b\n")]:
            assert (ref_cwd / "dest" / name).read_bytes() == payload
            assert (bench_cwd / "dest" / name).read_bytes() == payload


def test_no_target_directory_rejects_directory_destination() -> None:
    # upstream: coreutils/tests/mv/diag.sh
    # upstream: coreutils/tests/mv/mv-n.sh
    # upstream: coreutils/tests/mv/no-target-dir.sh
    # upstream: coreutils/tests/mv/mv-special-1.sh
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd = Path(ref_tmp)
        bench_cwd = Path(bench_tmp)
        for cwd in [ref_cwd, bench_cwd]:
            (cwd / "dest").mkdir()
            (cwd / "source.txt").write_bytes(b"payload\n")

        args = ["-T", "source.txt", "dest"]
        ref = run_system_mv(args, ref_cwd)
        bench = run_bench_mv(args, bench_cwd)
        assert_same_result(ref, bench, ignore_stderr_when_exit_nonzero=False)

        assert (ref_cwd / "source.txt").exists()
        assert (bench_cwd / "source.txt").exists()
        assert not (ref_cwd / "dest" / "source.txt").exists()
        assert not (bench_cwd / "dest" / "source.txt").exists()


# A directory cannot overwrite an existing regular file, and both trees remain intact.
def test_directory_onto_regular_file_reports_type_conflict() -> None:
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd = Path(ref_tmp)
        bench_cwd = Path(bench_tmp)
        for cwd in (ref_cwd, bench_cwd):
            (cwd / "srcdir").mkdir()
            (cwd / "srcdir" / "child").write_bytes(b"source contents\n")
            (cwd / "a.txt").write_bytes(b"destination contents\n")

        args = ["-T", "srcdir", "a.txt"]
        expected = (
            b"",
            b"mv: cannot overwrite non-directory 'a.txt' with directory 'srcdir'\n",
            1,
        )
        assert run_system_mv(args, ref_cwd) == expected
        assert run_bench_mv(args, bench_cwd) == expected
        for cwd in (ref_cwd, bench_cwd):
            assert (cwd / "srcdir" / "child").read_bytes() == b"source contents\n"
            assert (cwd / "a.txt").read_bytes() == b"destination contents\n"


# A destination symlink is a non-directory entry even when its referent is a directory.
def test_directory_onto_symlink_reports_type_conflict() -> None:
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd = Path(ref_tmp)
        bench_cwd = Path(bench_tmp)
        for cwd in (ref_cwd, bench_cwd):
            (cwd / "srcdir").mkdir()
            (cwd / "referent").mkdir()
            (cwd / "dest").symlink_to("referent")

        args = ["-T", "srcdir", "dest"]
        expected = (
            b"",
            b"mv: cannot overwrite non-directory 'dest' with directory 'srcdir'\n",
            1,
        )
        assert run_system_mv(args, ref_cwd) == expected
        assert run_bench_mv(args, bench_cwd) == expected
        for cwd in (ref_cwd, bench_cwd):
            assert (cwd / "srcdir").is_dir()
            assert (cwd / "dest").is_symlink()
            assert (cwd / "dest").readlink() == Path("referent")
            assert (cwd / "referent").is_dir()


# A backup permits replacing a regular destination file with a directory.
def test_directory_onto_regular_file_with_backup_succeeds() -> None:
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd = Path(ref_tmp)
        bench_cwd = Path(bench_tmp)
        for cwd in (ref_cwd, bench_cwd):
            (cwd / "srcdir").mkdir()
            (cwd / "srcdir" / "child").write_bytes(b"source contents\n")
            (cwd / "a.txt").write_bytes(b"destination contents\n")

        args = ["-T", "--backup=numbered", "srcdir", "a.txt"]
        assert run_system_mv(args, ref_cwd) == (b"", b"", 0)
        assert run_bench_mv(args, bench_cwd) == (b"", b"", 0)
        for cwd in (ref_cwd, bench_cwd):
            assert not (cwd / "srcdir").exists()
            assert (cwd / "a.txt" / "child").read_bytes() == b"source contents\n"
            assert (cwd / "a.txt.~1~").read_bytes() == b"destination contents\n"


def test_no_target_directory_rejects_nonempty_directory_destination() -> None:
    # upstream: coreutils/tests/mv/no-target-dir.sh
    # upstream: coreutils/tests/mv/dir2dir.sh
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd = Path(ref_tmp)
        bench_cwd = Path(bench_tmp)
        for cwd in [ref_cwd, bench_cwd]:
            (cwd / "srcdir").mkdir()
            (cwd / "full-dest").mkdir()
            (cwd / "full-dest" / "entry").write_bytes(b"payload\n")

        args = ["-T", "srcdir", "full-dest"]
        ref = run_system_mv(args, ref_cwd)
        bench = run_bench_mv(args, bench_cwd)
        assert_same_result(ref, bench, ignore_stderr_when_exit_nonzero=False)


def test_move_directory_into_its_child_reports_dedicated_diagnostic() -> None:
    # upstream: coreutils/tests/mv/into-self.sh
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd = Path(ref_tmp)
        bench_cwd = Path(bench_tmp)
        for cwd in [ref_cwd, bench_cwd]:
            (cwd / "srcdir").mkdir()

        args = ["srcdir", "srcdir/child"]
        expected = (
            b"",
            b"mv: cannot move 'srcdir' to a subdirectory of itself, 'srcdir/child'\n",
            1,
        )
        assert run_system_mv(args, ref_cwd) == expected
        assert run_bench_mv(args, bench_cwd) == expected


# Preserve the dedicated diagnostic when the descendant target is absolute.
def test_move_relative_directory_to_absolute_child_reports_dedicated_diagnostic() -> None:
    # upstream: none - Extends the self-subdirectory diagnostic to an absolute
    # destination spelling absent from GNU's relative-path test.
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd = Path(ref_tmp)
        bench_cwd = Path(bench_tmp)
        for cwd in [ref_cwd, bench_cwd]:
            (cwd / "srcdir").mkdir()

        ref_target = str(ref_cwd / "srcdir" / "child")
        bench_target = str(bench_cwd / "srcdir" / "child")
        ref_expected = (
            b"",
            f"mv: cannot move 'srcdir' to a subdirectory of itself, '{ref_target}'\n".encode(),
            1,
        )
        bench_expected = (
            b"",
            f"mv: cannot move 'srcdir' to a subdirectory of itself, '{bench_target}'\n".encode(),
            1,
        )
        assert run_system_mv(["srcdir", ref_target], ref_cwd) == ref_expected
        assert run_bench_mv(["srcdir", bench_target], bench_cwd) == bench_expected


# Preserve GNU's cannot-stat diagnostic for an empty source operand.
def test_empty_source_path_reports_cannot_stat() -> None:
    # upstream: none - Covers empty-source cannot-stat diagnostics and error
    # ordering absent from GNU mv tests.
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        expected = (b"", b"mv: cannot stat '': No such file or directory\n", 1)
        assert run_system_mv(["", "child"], cwd) == expected
        assert run_bench_mv(["", "child"], Path(tmp_dir)) == expected


# Preserve GNU's cannot-stat diagnostic for a symlink loop in the source path.
def test_symlink_loop_in_source_path_reports_cannot_stat() -> None:
    # upstream: none - Covers ELOOP propagation through source metadata lookup
    # absent from GNU mv tests.
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd = Path(ref_tmp)
        bench_cwd = Path(bench_tmp)
        for cwd in [ref_cwd, bench_cwd]:
            (cwd / "loop").symlink_to("loop")

        args = ["loop/source", "child"]
        expected = (
            b"",
            b"mv: cannot stat 'loop/source': Too many levels of symbolic links\n",
            1,
        )
        assert run_system_mv(args, ref_cwd) == expected
        assert run_bench_mv(args, bench_cwd) == expected


# Preserve the general rename failure instead of treating an empty target as self-descendant.
def test_empty_target_path_is_not_self_descendant() -> None:
    # upstream: none - Guards against treating an empty rename target as a
    # self-descendant and preserves the source.
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd = Path(ref_tmp)
        bench_cwd = Path(bench_tmp)
        for cwd in [ref_cwd, bench_cwd]:
            (cwd / "f").write_bytes(b"payload\n")

        args = ["f", ""]
        ref = run_system_mv(args, ref_cwd)
        bench = run_bench_mv(args, bench_cwd)

        assert_same_result(ref, bench, ignore_stderr_when_exit_nonzero=False)
        for cwd in [ref_cwd, bench_cwd]:
            assert [path.name for path in cwd.iterdir()] == ["f"]
            assert (cwd / "f").read_bytes() == b"payload\n"


def test_no_clobber_preserves_existing_destination_and_source() -> None:
    # upstream: coreutils/tests/mv/diag.sh
    # upstream: coreutils/tests/mv/mv-n.sh
    # upstream: coreutils/tests/mv/no-target-dir.sh
    # upstream: coreutils/tests/mv/mv-special-1.sh
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd = Path(ref_tmp)
        bench_cwd = Path(bench_tmp)
        for cwd in [ref_cwd, bench_cwd]:
            (cwd / "source.txt").write_bytes(b"new\n")
            (cwd / "dest.txt").write_bytes(b"old\n")

        args = ["-n", "source.txt", "dest.txt"]
        ref = run_system_mv(args, ref_cwd)
        bench = run_bench_mv(args, bench_cwd)
        assert_same_result(ref, bench)

        assert (ref_cwd / "source.txt").read_bytes() == b"new\n"
        assert (bench_cwd / "source.txt").read_bytes() == b"new\n"
        assert (ref_cwd / "dest.txt").read_bytes() == b"old\n"
        assert (bench_cwd / "dest.txt").read_bytes() == b"old\n"


def test_no_copy_same_filesystem_rename_matches_coreutils() -> None:
    # upstream: coreutils/tests/mv/no-copy.sh
    # Upstream no-copy semantics are observable only after cross-device rename failures.
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd = Path(ref_tmp)
        bench_cwd = Path(bench_tmp)
        for cwd in [ref_cwd, bench_cwd]:
            (cwd / "source.txt").write_bytes(b"payload\n")

        args = ["--no-copy", "source.txt", "renamed.txt"]
        ref = run_system_mv(args, ref_cwd)
        bench = run_bench_mv(args, bench_cwd)
        assert_same_result(ref, bench)

        assert not (ref_cwd / "source.txt").exists()
        assert not (bench_cwd / "source.txt").exists()
        assert (ref_cwd / "renamed.txt").read_bytes() == b"payload\n"
        assert (bench_cwd / "renamed.txt").read_bytes() == b"payload\n"


def test_backup_numbered_preserves_old_destination_as_numbered_backup() -> None:
    # upstream: coreutils/tests/mv/diag.sh
    # upstream: coreutils/tests/mv/mv-n.sh
    # upstream: coreutils/tests/mv/no-target-dir.sh
    # upstream: coreutils/tests/mv/mv-special-1.sh
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd = Path(ref_tmp)
        bench_cwd = Path(bench_tmp)
        for cwd in [ref_cwd, bench_cwd]:
            (cwd / "source.txt").write_bytes(b"new\n")
            (cwd / "dest.txt").write_bytes(b"old\n")

        args = ["-v", "--backup=numbered", "source.txt", "dest.txt"]
        ref = run_system_mv(args, ref_cwd)
        bench = run_bench_mv(args, bench_cwd)
        assert_same_result(ref, bench)

        assert not (ref_cwd / "source.txt").exists()
        assert not (bench_cwd / "source.txt").exists()
        assert (ref_cwd / "dest.txt").read_bytes() == b"new\n"
        assert (bench_cwd / "dest.txt").read_bytes() == b"new\n"
        assert (ref_cwd / "dest.txt.~1~").read_bytes() == b"old\n"
        assert (bench_cwd / "dest.txt.~1~").read_bytes() == b"old\n"


def test_backup_suffix_short_option_uses_requested_suffix() -> None:
    # upstream: coreutils/tests/mv/diag.sh
    # upstream: coreutils/tests/mv/mv-n.sh
    # upstream: coreutils/tests/mv/no-target-dir.sh
    # upstream: coreutils/tests/mv/mv-special-1.sh
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd = Path(ref_tmp)
        bench_cwd = Path(bench_tmp)
        for cwd in [ref_cwd, bench_cwd]:
            (cwd / "source.txt").write_bytes(b"new\n")
            (cwd / "dest.txt").write_bytes(b"old\n")

        args = ["-v", "-b", "-S", ".bak", "source.txt", "dest.txt"]
        ref = run_system_mv(args, ref_cwd)
        bench = run_bench_mv(args, bench_cwd)
        assert_same_result(ref, bench)

        assert not (ref_cwd / "source.txt").exists()
        assert not (bench_cwd / "source.txt").exists()
        assert (ref_cwd / "dest.txt").read_bytes() == b"new\n"
        assert (bench_cwd / "dest.txt").read_bytes() == b"new\n"
        assert (ref_cwd / "dest.txt.bak").read_bytes() == b"old\n"
        assert (bench_cwd / "dest.txt.bak").read_bytes() == b"old\n"


def test_debug_reports_skipped_no_clobber_target() -> None:
    # upstream: coreutils/tests/mv/diag.sh
    # upstream: coreutils/tests/mv/mv-n.sh
    # upstream: coreutils/tests/mv/no-target-dir.sh
    # upstream: coreutils/tests/mv/mv-special-1.sh
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd = Path(ref_tmp)
        bench_cwd = Path(bench_tmp)
        for cwd in [ref_cwd, bench_cwd]:
            (cwd / "source.txt").write_bytes(b"new\n")
            (cwd / "dest.txt").write_bytes(b"old\n")

        args = ["--debug", "-n", "source.txt", "dest.txt"]
        ref = run_system_mv(args, ref_cwd)
        bench = run_bench_mv(args, bench_cwd)
        assert_same_result(ref, bench)

        assert (ref_cwd / "source.txt").read_bytes() == b"new\n"
        assert (bench_cwd / "source.txt").read_bytes() == b"new\n"
        assert (ref_cwd / "dest.txt").read_bytes() == b"old\n"
        assert (bench_cwd / "dest.txt").read_bytes() == b"old\n"


def test_strip_trailing_slashes_normalizes_source_operand() -> None:
    # upstream: coreutils/tests/mv/diag.sh
    # upstream: coreutils/tests/mv/mv-n.sh
    # upstream: coreutils/tests/mv/no-target-dir.sh
    # upstream: coreutils/tests/mv/mv-special-1.sh
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd = Path(ref_tmp)
        bench_cwd = Path(bench_tmp)
        for cwd in [ref_cwd, bench_cwd]:
            (cwd / "dir").mkdir()

        args = ["--strip-trailing-slashes", "dir////", "moved"]
        ref = run_system_mv(args, ref_cwd)
        bench = run_bench_mv(args, bench_cwd)
        assert_same_result(ref, bench)

        assert not (ref_cwd / "dir").exists()
        assert not (bench_cwd / "dir").exists()
        assert (ref_cwd / "moved").is_dir()
        assert (bench_cwd / "moved").is_dir()


def test_update_none_skips_existing_destination_without_error() -> None:
    # upstream: coreutils/tests/mv/diag.sh
    # upstream: coreutils/tests/mv/mv-n.sh
    # upstream: coreutils/tests/mv/no-target-dir.sh
    # upstream: coreutils/tests/mv/mv-special-1.sh
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd = Path(ref_tmp)
        bench_cwd = Path(bench_tmp)
        for cwd in [ref_cwd, bench_cwd]:
            (cwd / "source.txt").write_bytes(b"new\n")
            (cwd / "dest.txt").write_bytes(b"old\n")

        args = ["--debug", "--update=none", "source.txt", "dest.txt"]
        ref = run_system_mv(args, ref_cwd)
        bench = run_bench_mv(args, bench_cwd)
        assert_same_result(ref, bench)

        assert (ref_cwd / "source.txt").read_bytes() == b"new\n"
        assert (bench_cwd / "source.txt").read_bytes() == b"new\n"
        assert (ref_cwd / "dest.txt").read_bytes() == b"old\n"
        assert (bench_cwd / "dest.txt").read_bytes() == b"old\n"


def test_update_none_fail_reports_not_replacing_target() -> None:
    # upstream: coreutils/tests/mv/diag.sh
    # upstream: coreutils/tests/mv/mv-n.sh
    # upstream: coreutils/tests/mv/no-target-dir.sh
    # upstream: coreutils/tests/mv/mv-special-1.sh
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd = Path(ref_tmp)
        bench_cwd = Path(bench_tmp)
        for cwd in [ref_cwd, bench_cwd]:
            (cwd / "source.txt").write_bytes(b"new\n")
            (cwd / "dest.txt").write_bytes(b"old\n")

        args = ["--update=none-fail", "source.txt", "dest.txt"]
        ref = run_system_mv(args, ref_cwd)
        bench = run_bench_mv(args, bench_cwd)
        assert_same_result(ref, bench)

        assert (ref_cwd / "source.txt").read_bytes() == b"new\n"
        assert (bench_cwd / "source.txt").read_bytes() == b"new\n"
        assert (ref_cwd / "dest.txt").read_bytes() == b"old\n"
        assert (bench_cwd / "dest.txt").read_bytes() == b"old\n"


def test_update_older_skips_when_destination_is_newer() -> None:
    # upstream: coreutils/tests/mv/diag.sh
    # upstream: coreutils/tests/mv/mv-n.sh
    # upstream: coreutils/tests/mv/no-target-dir.sh
    # upstream: coreutils/tests/mv/mv-special-1.sh
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd = Path(ref_tmp)
        bench_cwd = Path(bench_tmp)
        for cwd in [ref_cwd, bench_cwd]:
            (cwd / "source.txt").write_bytes(b"new\n")
            (cwd / "dest.txt").write_bytes(b"old\n")
            os.utime(cwd / "source.txt", (1_700_000_100, 1_700_000_100))
            os.utime(cwd / "dest.txt", (1_700_000_200, 1_700_000_200))

        args = ["--debug", "--update=older", "source.txt", "dest.txt"]
        ref = run_system_mv(args, ref_cwd)
        bench = run_bench_mv(args, bench_cwd)
        assert_same_result(ref, bench)

        assert (ref_cwd / "source.txt").read_bytes() == b"new\n"
        assert (bench_cwd / "source.txt").read_bytes() == b"new\n"
        assert (ref_cwd / "dest.txt").read_bytes() == b"old\n"
        assert (bench_cwd / "dest.txt").read_bytes() == b"old\n"


def test_update_short_option_moves_when_source_is_newer() -> None:
    # upstream: coreutils/tests/mv/diag.sh
    # upstream: coreutils/tests/mv/mv-n.sh
    # upstream: coreutils/tests/mv/no-target-dir.sh
    # upstream: coreutils/tests/mv/mv-special-1.sh
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd = Path(ref_tmp)
        bench_cwd = Path(bench_tmp)
        for cwd in [ref_cwd, bench_cwd]:
            (cwd / "source.txt").write_bytes(b"new\n")
            (cwd / "dest.txt").write_bytes(b"old\n")
            os.utime(cwd / "source.txt", (1_700_000_300, 1_700_000_300))
            os.utime(cwd / "dest.txt", (1_700_000_200, 1_700_000_200))

        args = ["-u", "source.txt", "dest.txt"]
        ref = run_system_mv(args, ref_cwd)
        bench = run_bench_mv(args, bench_cwd)
        assert_same_result(ref, bench)

        assert not (ref_cwd / "source.txt").exists()
        assert not (bench_cwd / "source.txt").exists()
        assert (ref_cwd / "dest.txt").read_bytes() == b"new\n"
        assert (bench_cwd / "dest.txt").read_bytes() == b"new\n"


def test_invalid_backup_argument_matches_coreutils() -> None:
    # upstream: coreutils/tests/mv/diag.sh
    # upstream: coreutils/tests/mv/mv-n.sh
    # upstream: coreutils/tests/mv/no-target-dir.sh
    # upstream: coreutils/tests/mv/mv-special-1.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        args = ["--backup=bogus", "source.txt", "dest.txt"]
        assert_same_result(run_system_mv(args, cwd), run_bench_mv(args, cwd))


def test_invalid_update_argument_matches_coreutils() -> None:
    # upstream: coreutils/tests/mv/diag.sh
    # upstream: coreutils/tests/mv/mv-n.sh
    # upstream: coreutils/tests/mv/no-target-dir.sh
    # upstream: coreutils/tests/mv/mv-special-1.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        args = ["--update=bogus", "source.txt", "dest.txt"]
        assert_same_result(run_system_mv(args, cwd), run_bench_mv(args, cwd))


def test_symlink_operand_is_renamed_as_link() -> None:
    # upstream: coreutils/tests/mv/diag.sh
    # upstream: coreutils/tests/mv/mv-n.sh
    # upstream: coreutils/tests/mv/no-target-dir.sh
    # upstream: coreutils/tests/mv/mv-special-1.sh
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd = Path(ref_tmp)
        bench_cwd = Path(bench_tmp)
        for cwd in [ref_cwd, bench_cwd]:
            (cwd / "target.txt").write_bytes(b"target\n")
            (cwd / "link").symlink_to("target.txt")

        args = ["link", "renamed-link"]
        ref = run_system_mv(args, ref_cwd)
        bench = run_bench_mv(args, bench_cwd)
        assert_same_result(ref, bench)

        assert os.readlink(ref_cwd / "renamed-link") == "target.txt"
        assert os.readlink(bench_cwd / "renamed-link") == "target.txt"
        assert not (ref_cwd / "link").exists()
        assert not (bench_cwd / "link").exists()


def test_help_and_version_exit_successfully() -> None:
    # upstream: coreutils/tests/help/help-version.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_result_matches_reference(
            run_system_mv(["--help"], cwd),
            run_bench_mv(["--help"], cwd),
            ignore_stderr_when_exit_nonzero=False,
        )
        assert_result_matches_reference(
            run_system_mv(["--version"], cwd),
            run_bench_mv(["--version"], cwd),
            ignore_stderr_when_exit_nonzero=False,
        )


# GNU accepts the options that the benchmark leaves out, so a later --help or --version still wins.
@pytest.mark.parametrize(
    "args", [["-i", "--help"], ["--exchange", "--version"], ["-Z", "a", "b", "--help"]]
)
def test_help_and_version_win_over_left_out_options(args: list[str]) -> None:
    # upstream: coreutils/tests/help/help-version.sh
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        assert_result_matches_reference(
            run_system_mv(args, cwd), run_bench_mv(args, cwd), ignore_stderr_when_exit_nonzero=False
        )


# Preserve GNU's same-entry rejection without changing the sole file.
def test_same_path_reports_same_file() -> None:
    # upstream: coreutils/tests/mv/force.sh
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd = Path(ref_tmp)
        bench_cwd = Path(bench_tmp)
        for cwd in [ref_cwd, bench_cwd]:
            (cwd / "f").write_bytes(b"payload\n")

        ref = run_system_mv(["f", "f"], ref_cwd)
        bench = run_bench_mv(["f", "f"], bench_cwd)

        assert ref == (b"", b"mv: 'f' and 'f' are the same file\n", 1)
        for cwd in [ref_cwd, bench_cwd]:
            assert (cwd / "f").read_bytes() == b"payload\n"
        assert_same_result(ref, bench, ignore_stderr_when_exit_nonzero=False)


# Preserve GNU's byte-exact C-locale quoting of a non-ASCII same path.
def test_non_ascii_same_path_uses_utf8_diagnostic() -> None:
    # upstream: none - Covers byte-exact C-locale UTF-8 quoting for a same-path diagnostic.
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd = Path(ref_tmp)
        bench_cwd = Path(bench_tmp)
        for cwd in [ref_cwd, bench_cwd]:
            (cwd / "파일").write_bytes(b"payload\n")

        args = ["파일", "파일"]
        ref = run_system_mv(args, ref_cwd)
        bench = run_bench_mv(args, bench_cwd)

        assert ref == (
            b"",
            b"mv: ''$'\\355\\214\\214\\354\\235\\274' and "
            b"''$'\\355\\214\\214\\354\\235\\274' are the same file\n",
            1,
        )
        for cwd in [ref_cwd, bench_cwd]:
            assert (cwd / "파일").read_bytes() == b"payload\n"
        assert_same_result(ref, bench, ignore_stderr_when_exit_nonzero=False)


# Preserve GNU's same-inode rejection for distinct hard-link names.
def test_distinct_hardlinks_report_same_file() -> None:
    # upstream: coreutils/tests/mv/force.sh
    # upstream: coreutils/tests/mv/hard-4.sh
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd = Path(ref_tmp)
        bench_cwd = Path(bench_tmp)
        for cwd in [ref_cwd, bench_cwd]:
            (cwd / "f").write_bytes(b"payload\n")
            os.link(cwd / "f", cwd / "h")

        ref = run_system_mv(["f", "h"], ref_cwd)
        bench = run_bench_mv(["f", "h"], bench_cwd)

        assert ref == (b"", b"mv: 'f' and 'h' are the same file\n", 1)
        for cwd in [ref_cwd, bench_cwd]:
            f_stat = (cwd / "f").stat()
            h_stat = (cwd / "h").stat()
            assert (cwd / "f").read_bytes() == b"payload\n"
            assert (cwd / "h").read_bytes() == b"payload\n"
            assert f_stat.st_ino == h_stat.st_ino
            assert f_stat.st_nlink == h_stat.st_nlink == 2
        assert_same_result(ref, bench, ignore_stderr_when_exit_nonzero=False)


# Preserve GNU's backup exception for two hard-link names of one file.
def test_hardlinks_with_simple_backup_move_source() -> None:
    # upstream: coreutils/tests/mv/hard-4.sh
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd = Path(ref_tmp)
        bench_cwd = Path(bench_tmp)
        for cwd in [ref_cwd, bench_cwd]:
            (cwd / "f").write_bytes(b"payload\n")
            os.link(cwd / "f", cwd / "h")

        ref = run_system_mv(["--backup=simple", "f", "h"], ref_cwd)
        bench = run_bench_mv(["--backup=simple", "f", "h"], bench_cwd)

        assert ref == (b"", b"", 0)
        for cwd in [ref_cwd, bench_cwd]:
            h_stat = (cwd / "h").stat()
            backup_stat = (cwd / "h~").stat()
            assert not (cwd / "f").exists()
            assert (cwd / "h").read_bytes() == b"payload\n"
            assert (cwd / "h~").read_bytes() == b"payload\n"
            assert h_stat.st_ino == backup_stat.st_ino
            assert h_stat.st_nlink == backup_stat.st_nlink == 2
        assert_same_result(ref, bench, ignore_stderr_when_exit_nonzero=False)


# Preserve GNU's rejection when a source symlink points at its target operand.
def test_symlink_onto_referent_reports_same_file() -> None:
    # upstream: coreutils/tests/mv/into-self-2.sh
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd = Path(ref_tmp)
        bench_cwd = Path(bench_tmp)
        for cwd in [ref_cwd, bench_cwd]:
            (cwd / "f").write_bytes(b"payload\n")
            (cwd / "s").symlink_to("f")

        ref = run_system_mv(["s", "f"], ref_cwd)
        bench = run_bench_mv(["s", "f"], bench_cwd)

        assert ref == (b"", b"mv: 's' and 'f' are the same file\n", 1)
        for cwd in [ref_cwd, bench_cwd]:
            assert (cwd / "f").read_bytes() == b"payload\n"
            assert os.readlink(cwd / "s") == "f"
        assert_same_result(ref, bench, ignore_stderr_when_exit_nonzero=False)


# Preserve GNU's backup exception when a source symlink points at its target operand.
def test_symlink_onto_referent_with_simple_backup_succeeds() -> None:
    # upstream: coreutils/tests/mv/part-symlink.sh
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd = Path(ref_tmp)
        bench_cwd = Path(bench_tmp)
        for cwd in [ref_cwd, bench_cwd]:
            (cwd / "a").write_bytes(b"payload\n")
            (cwd / "s").symlink_to("a")

        args = ["--backup=simple", "s", "a"]
        ref = run_system_mv(args, ref_cwd)
        bench = run_bench_mv(args, bench_cwd)

        assert ref == (b"", b"", 0)
        assert_same_result(ref, bench, ignore_stderr_when_exit_nonzero=False)
        for cwd in [ref_cwd, bench_cwd]:
            assert sorted(path.name for path in cwd.iterdir()) == ["a", "a~"]
            assert (cwd / "a").is_symlink()
            assert os.readlink(cwd / "a") == "a"
            assert (cwd / "a~").read_bytes() == b"payload\n"


# Preserve GNU's successful replacement of an alternate hard-link with a symlink.
def test_symlink_onto_alternate_hardlink_succeeds() -> None:
    # upstream: none - Covers replacing an alternate hard-link name with a
    # symlink, which the upstream symlink tests do not exercise.
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd = Path(ref_tmp)
        bench_cwd = Path(bench_tmp)
        for cwd in [ref_cwd, bench_cwd]:
            (cwd / "f").write_bytes(b"payload\n")
            os.link(cwd / "f", cwd / "h")
            (cwd / "s").symlink_to("f")

        ref = run_system_mv(["s", "h"], ref_cwd)
        bench = run_bench_mv(["s", "h"], bench_cwd)

        assert ref == (b"", b"", 0)
        for cwd in [ref_cwd, bench_cwd]:
            assert not (cwd / "s").exists()
            assert (cwd / "f").read_bytes() == b"payload\n"
            assert os.readlink(cwd / "h") == "f"
            assert (cwd / "f").stat().st_nlink == 1
        assert_same_result(ref, bench, ignore_stderr_when_exit_nonzero=False)


# Preserve GNU's refusal to overwrite the source while making a simple backup.
def test_backup_name_equal_to_source_is_rejected() -> None:
    # upstream: coreutils/tests/mv/backup-is-src.sh
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd = Path(ref_tmp)
        bench_cwd = Path(bench_tmp)
        for cwd in [ref_cwd, bench_cwd]:
            (cwd / "a~").write_bytes(b"source\n")
            (cwd / "a").write_bytes(b"destination\n")

        ref = run_system_mv(["--backup=simple", "a~", "a"], ref_cwd)
        bench = run_bench_mv(["--backup=simple", "a~", "a"], bench_cwd)

        assert ref == (
            b"",
            b"mv: backing up 'a' might destroy source;  'a~' not moved\n",
            1,
        )
        for cwd in [ref_cwd, bench_cwd]:
            assert (cwd / "a~").read_bytes() == b"source\n"
            assert (cwd / "a").read_bytes() == b"destination\n"
        assert_same_result(ref, bench, ignore_stderr_when_exit_nonzero=False)


# Preserve GNU's backup refusal when the backup name is a source hard link.
def test_simple_backup_hardlink_alias_preserves_source_and_destination() -> None:
    # upstream: none - Extends backup-is-source protection to a differently
    # spelled hard-link alias across directories.
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd = Path(ref_tmp)
        bench_cwd = Path(bench_tmp)
        for cwd in [ref_cwd, bench_cwd]:
            (cwd / "x").mkdir()
            (cwd / "y").mkdir()
            (cwd / "x" / "a~").write_bytes(b"source\n")
            os.link(cwd / "x" / "a~", cwd / "y" / "a~")
            (cwd / "y" / "a").write_bytes(b"destination\n")

        args = ["--backup=simple", "x/a~", "y/a"]
        ref = run_system_mv(args, ref_cwd)
        bench = run_bench_mv(args, bench_cwd)

        assert ref == (
            b"",
            b"mv: backing up 'y/a' might destroy source;  'x/a~' not moved\n",
            1,
        )
        source_stat = (ref_cwd / "x" / "a~").stat()
        backup_stat = (ref_cwd / "y" / "a~").stat()
        assert (ref_cwd / "x" / "a~").read_bytes() == b"source\n"
        assert (ref_cwd / "y" / "a~").read_bytes() == b"source\n"
        assert (ref_cwd / "y" / "a").read_bytes() == b"destination\n"
        assert source_stat.st_ino == backup_stat.st_ino
        assert source_stat.st_nlink == backup_stat.st_nlink == 2
        assert_same_result(ref, bench, ignore_stderr_when_exit_nonzero=False)
        source_stat = (bench_cwd / "x" / "a~").stat()
        backup_stat = (bench_cwd / "y" / "a~").stat()
        assert (bench_cwd / "x" / "a~").read_bytes() == b"source\n"
        assert (bench_cwd / "y" / "a~").read_bytes() == b"source\n"
        assert (bench_cwd / "y" / "a").read_bytes() == b"destination\n"
        assert source_stat.st_ino == backup_stat.st_ino
        assert source_stat.st_nlink == backup_stat.st_nlink == 2


# Preserve GNU's existing-backup refusal when the simple backup would overwrite the source.
def test_existing_backup_simple_collision_preserves_all_entries() -> None:
    # upstream: none - Ensures existing-backup mode still rejects a source-aliased
    # simple candidate when a numbered backup exists.
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd = Path(ref_tmp)
        bench_cwd = Path(bench_tmp)
        for cwd in [ref_cwd, bench_cwd]:
            (cwd / "left").mkdir()
            (cwd / "right").mkdir()
            (cwd / "left" / "a~").write_bytes(b"source\n")
            (cwd / "right" / "a").write_bytes(b"destination\n")
            os.link(cwd / "left" / "a~", cwd / "right" / "a~")
            (cwd / "right" / "a.~1~").write_bytes(b"numbered backup\n")

        args = ["--backup=existing", "left/a~", "right/a"]
        ref = run_system_mv(args, ref_cwd)
        bench = run_bench_mv(args, bench_cwd)

        assert_same_result(ref, bench, ignore_stderr_when_exit_nonzero=False)
        for cwd in [ref_cwd, bench_cwd]:
            source_stat = (cwd / "left" / "a~").stat()
            backup_stat = (cwd / "right" / "a~").stat()
            target_stat = (cwd / "right" / "a").stat()
            numbered_stat = (cwd / "right" / "a.~1~").stat()
            assert (cwd / "left" / "a~").read_bytes() == b"source\n"
            assert (cwd / "right" / "a").read_bytes() == b"destination\n"
            assert (cwd / "right" / "a~").read_bytes() == b"source\n"
            assert (cwd / "right" / "a.~1~").read_bytes() == b"numbered backup\n"
            assert source_stat.st_ino == backup_stat.st_ino
            assert source_stat.st_nlink == backup_stat.st_nlink == 2
            assert target_stat.st_nlink == numbered_stat.st_nlink == 1


# Preserve GNU's existing-backup move when an aliased simple candidate has a different basename.
def test_existing_backup_alias_with_different_basename_moves_source() -> None:
    # upstream: none - Ensures inode aliasing alone does not reject an
    # existing-backup move when raw basenames differ.
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd = Path(ref_tmp)
        bench_cwd = Path(bench_tmp)
        for cwd in [ref_cwd, bench_cwd]:
            (cwd / "a").write_bytes(b"source\n")
            (cwd / "b").write_bytes(b"destination\n")
            os.link(cwd / "a", cwd / "b~")
            (cwd / "b.~1~").write_bytes(b"numbered backup\n")

        args = ["--backup=existing", "a", "b"]
        ref = run_system_mv(args, ref_cwd)
        bench = run_bench_mv(args, bench_cwd)

        assert ref == (b"", b"", 0)
        assert_same_result(ref, bench, ignore_stderr_when_exit_nonzero=False)
        for cwd in [ref_cwd, bench_cwd]:
            assert sorted(path.name for path in cwd.iterdir()) == [
                "b",
                "b.~1~",
                "b.~2~",
                "b~",
            ]
            b_stat = (cwd / "b").stat()
            backup_stat = (cwd / "b~").stat()
            assert b_stat.st_ino == backup_stat.st_ino
            assert b_stat.st_nlink == backup_stat.st_nlink == 2
            assert (cwd / "b").read_bytes() == b"source\n"
            assert (cwd / "b~").read_bytes() == b"source\n"
            assert (cwd / "b.~1~").read_bytes() == b"numbered backup\n"
            assert (cwd / "b.~2~").read_bytes() == b"destination\n"


# Preserve GNU's raw dirname handling through a symlink before a same-file check.
def test_symlink_parent_component_reports_same_file_without_mutation() -> None:
    # upstream: none - Covers raw dirname identity through a symlink and parent
    # component before the same-file decision.
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        ref_cwd = Path(ref_tmp)
        bench_cwd = Path(bench_tmp)
        for cwd in [ref_cwd, bench_cwd]:
            (cwd / "p").mkdir()
            (cwd / "q" / "sub").mkdir(parents=True)
            (cwd / "p" / "link").symlink_to("../q/sub")
            (cwd / "q" / "f").write_bytes(b"payload\n")

        args = ["--backup=simple", "p/link/../f", "q/f"]
        ref = run_system_mv(args, ref_cwd)
        bench = run_bench_mv(args, bench_cwd)

        assert ref == (b"", b"mv: 'p/link/../f' and 'q/f' are the same file\n", 1)
        assert (ref_cwd / "q" / "f").read_bytes() == b"payload\n"
        assert (ref_cwd / "q" / "sub").is_dir()
        assert os.readlink(ref_cwd / "p" / "link") == "../q/sub"
        assert_same_result(ref, bench, ignore_stderr_when_exit_nonzero=False)
        assert (bench_cwd / "q" / "f").read_bytes() == b"payload\n"
        assert (bench_cwd / "q" / "sub").is_dir()
        assert os.readlink(bench_cwd / "p" / "link") == "../q/sub"


def snapshot(root: Path) -> list[tuple[str, int, int, bytes, int]]:
    """Every entry below `root`: name, mode, link count, content or link target, and hard link
    group."""
    groups: dict[int, int] = {}
    entries = []
    for directory, directories, files in os.walk(root):
        for name in sorted(directories) + sorted(files):
            path = Path(directory) / name
            status = os.lstat(path)
            content = b""
            if stat.S_ISLNK(status.st_mode):
                content = os.fsencode(os.readlink(path))
            elif stat.S_ISREG(status.st_mode):
                content = path.read_bytes()
            entries.append((str(path.relative_to(root)), status, content))
    result = []
    for name, status, content in sorted(entries, key=lambda entry: entry[0]):
        group = 0
        if not stat.S_ISDIR(status.st_mode) and status.st_nlink > 1:
            group = groups.setdefault(status.st_ino, len(groups) + 1)
        result.append((name, status.st_mode, status.st_nlink, content, group))
    return result


def make_tree(root: Path, layout: list[str]) -> None:
    """Create entries in order: "d/" a directory, "f" a file holding its name, "f=text" a file with
    that text, "a>b" a hard link b of a, "l->t" a symbolic link, "@2000 f" a modification time."""
    for item in layout:
        if item.startswith("@"):
            seconds, name = item[1:].split(" ", 1)
            os.utime(root / name, (int(seconds), int(seconds)), follow_symlinks=False)
        elif "->" in item:
            name, target = item.split("->", 1)
            os.symlink(target, root / name)
        elif ">" in item:
            source, name = item.split(">", 1)
            os.link(root / source, root / name)
        elif item.endswith("/"):
            (root / item).mkdir()
        else:
            name, _, text = item.partition("=")
            _ = (root / name).write_text(text or name)


def assert_tree_parity(
    layout: list[str], args: list[str], extra_env: dict[str, str] | None = None
) -> None:
    """GNU and the build give the same streams, exit status and resulting tree."""
    env = dict(parity_env(), **(extra_env or {}))
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        for cwd in (Path(ref_tmp), Path(bench_tmp)):
            make_tree(cwd, layout)
        ref = run_coreutils_utility(COREUTILS_MV, "mv", args, Path(ref_tmp), env=env)
        bench = run_bench_utility(BENCH_MV_DLL, args, Path(bench_tmp), env=env)
        assert_same_result(ref, bench, ignore_stderr_when_exit_nonzero=False)
        assert snapshot(Path(ref_tmp)) == snapshot(Path(bench_tmp))


# A second source must not overwrite the file that the first one just became.
@pytest.mark.parametrize(
    "options",
    [[], ["-b"], ["--backup=numbered"], ["-n"], ["-u"], ["-f"], ["--strip-trailing-slashes"]],
)
def test_same_name_sources_match_coreutils(options: list[str]) -> None:
    # upstream: coreutils/tests/mv/childproof.sh
    layout = ["x/", "y/", "d/", "x/f=first", "y/f=second", "@100 x/f", "@200 y/f"]
    assert_tree_parity(layout, [*options, "-v", "x/f", "y/f", "d"])


# -S alone asks for backups; -S '' and a suffix with a directory mean "~".
@pytest.mark.parametrize("options", [["-S", ".bak"], ["-S", ""], ["-S", "x/y"], ["-b", "-S", "x/"]])
def test_suffix_values_match_coreutils(options: list[str]) -> None:
    # upstream: coreutils/tests/mv/backup-is-src.sh
    assert_tree_parity(["a", "b"], [*options, "-v", "a", "b"])


# A numbered backup is one more than the highest existing one.
@pytest.mark.parametrize("options", [["--backup=numbered"], ["-b"], ["--backup=existing"]])
def test_numbered_backup_index_matches_coreutils(options: list[str]) -> None:
    # upstream: coreutils/tests/mv/backup-dir.sh
    layout = ["a", "b", "b.~3~", "b.~09~", "b.~2x~", "b.~"]
    assert_tree_parity(layout, [*options, "-v", "a", "b"])


@pytest.mark.parametrize(
    ("env", "args"),
    [
        ({"VERSION_CONTROL": "numbered"}, ["-b", "-v", "a", "b"]),
        ({"VERSION_CONTROL": "nu"}, ["--backup=", "-v", "a", "b"]),
        ({"VERSION_CONTROL": "bad"}, ["-b", "a", "b"]),
        ({"VERSION_CONTROL": "bad"}, ["--backup=simple", "-v", "a", "b"]),
        ({"VERSION_CONTROL": "none"}, ["-b", "-v", "a", "b"]),
        ({"VERSION_CONTROL": ""}, ["-b", "-v", "a", "b"]),
        ({"SIMPLE_BACKUP_SUFFIX": ".env"}, ["-b", "-v", "a", "b"]),
        ({"SIMPLE_BACKUP_SUFFIX": "e/nv"}, ["-b", "-v", "a", "b"]),
        ({"SIMPLE_BACKUP_SUFFIX": ".env"}, ["-S", "", "-v", "a", "b"]),
        ({"SIMPLE_BACKUP_SUFFIX": ".env"}, ["-v", "a", "b"]),
        # Not UTF-8, but only its presence is read, or nothing is read.
        ({"POSIXLY_CORRECT": "\udcff"}, ["-v", "a", "b"]),
        ({"UNRELATED": "\udcff"}, ["-b", "-v", "a", "b"]),
    ],
)
def test_backup_environment_matches_coreutils(env: dict[str, str], args: list[str]) -> None:
    # upstream: coreutils/tests/mv/backup-dir.sh
    assert_tree_parity(["a", "b"], args, env)


# The .NET runtime would read the byte 0xff as U+FFFD, and the backup would take the place of the
# third file. The run ends before any effect, also where mv renames before it reads the variables.
# GNU goes on.
@pytest.mark.parametrize(
    ("variable", "layout", "args", "backup"),
    [
        ("SIMPLE_BACKUP_SUFFIX", ["a", "b", "b\ufffd"], ["-b", "a", "b"], "b\udcff"),
        ("SIMPLE_BACKUP_SUFFIX", ["a"], ["a", "b"], None),
        ("VERSION_CONTROL", ["a"], ["a", "b"], None),
    ],
)
def test_backup_variable_that_is_not_utf8_is_refused(
    variable: str, layout: list[str], args: list[str], backup: str | None
) -> None:
    # upstream: none - The adapter refuses an environment value that has no string in the model.
    env = parity_env()
    env[variable] = os.fsdecode(b"\xff")
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        for cwd in (Path(ref_tmp), Path(bench_tmp)):
            make_tree(cwd, layout)
        before = snapshot(Path(bench_tmp))
        assert run_coreutils_utility(COREUTILS_MV, "mv", args, Path(ref_tmp), env=env)[2] == 0
        assert (Path(ref_tmp) / "b").read_text() == "a"
        assert backup is None or (Path(ref_tmp) / backup).read_text() == "b"
        assert run_bench_utility(BENCH_MV_DLL, args, Path(bench_tmp), env=env) == (
            b"",
            b"mv: an environment variable that is not valid UTF-8 is not supported by this"
            b" benchmark\n",
            1,
        )
        assert snapshot(Path(bench_tmp)) == before


# Conflicting options; with two operands GNU has already renamed to a free name.
@pytest.mark.parametrize(
    "args",
    [
        ["-b", "-n", "a", "b"],
        ["-b", "--update=none-fail", "a", "b"],
        ["-b", "-n", "-v", "a", "new"],
        ["--backup=bad", "-v", "a", "new"],
        ["--backup=bad", "-T", "a", "new"],
        ["--backup=bad", "a", "d"],
        ["--backup=off", "-n", "a", "b"],
        ["-n", "-f", "-v", "a", "b"],
        ["-f", "-n", "-v", "a", "b"],
        ["-n", "--update=all", "-v", "a", "b"],
        ["-t", "", "a"],
        ["-t", "missing", "-b", "-n", "a"],
        ["-t", "d", "-T", "a"],
        ["-T", "a", "b", "d"],
        ["a", "b", "nodir"],
    ],
)
def test_option_conflicts_match_coreutils(args: list[str]) -> None:
    # upstream: coreutils/tests/mv/diag.sh
    assert_tree_parity(["a", "b", "d/"], args)


# Slashes and lookup errors of the destination.
@pytest.mark.parametrize(
    "args",
    [
        ["a", "b/x"],
        ["a", "b/"],
        ["a/", "b"],
        ["-T", "a", "new/"],
        ["-t", "d", "a/"],
        ["--strip-trailing-slashes", "-v", "a/", "b/"],
        ["--strip-trailing-slashes", "-T", "-v", "e/", "new/"],
        ["-v", "e/", "new/"],
        ["-T", "-b", "-v", "a", "d/"],
        ["-T", "-b", "-v", "e", "d/"],
        ["a", "new/x"],
        ["missing", "b/x"],
        ["-v", "a", "link/"],
        ["-T", "-v", "e", "link"],
    ],
)
def test_destination_paths_match_coreutils(args: list[str]) -> None:
    # upstream: coreutils/tests/mv/trailing-slash.sh
    assert_tree_parity(["a", "b", "d/", "d/g", "e/", "link->d"], args)


# Hard links among the sources stay hard links, and -u treats them as GNU does.
@pytest.mark.parametrize(
    "layout",
    [
        ["a", "a>b", "d/", "d/a=old", "d/b=old"],
        ["a", "a>b", "d/"],
        ["a", "a>b", "d/", "d/a=newer", "@2000000000 d/a"],
        ["a", "a>b", "d/", "d/a=newer", "@2000000000 d/a", "d/b=older", "@100 d/b"],
        ["a", "a>b", "d/", "d/a=newer", "@2000000000 d/a", "d/b=newer", "@2000000000 d/b"],
        ["a", "a>b", "d/", "d/b=older", "@100 d/b"],
    ],
)
@pytest.mark.parametrize("options", [[], ["-u"], ["-b"], ["-u", "--debug"]])
def test_hard_linked_sources_match_coreutils(layout: list[str], options: list[str]) -> None:
    # upstream: coreutils/tests/mv/hard-link-1.sh
    assert_tree_parity(layout, [*options, "-v", "a", "b", "d"])


@pytest.mark.parametrize(
    "args", [["-u", "-v", "a", "a", "d"], ["-u", "-v", "a", "./a", "d"], ["-v", "a", "a", "d"]]
)
def test_repeated_source_matches_coreutils(args: list[str]) -> None:
    # upstream: coreutils/tests/mv/dup-source.sh
    assert_tree_parity(["a", "d/", "d/a=newer", "@2000000000 d/a"], args)


# A directory moved under itself, and the same directory named again.
@pytest.mark.parametrize(
    "args",
    [
        ["-v", "e", "e"],
        ["-v", "e", "./e", "e"],
        ["e", "e/.", "e"],
        ["-v", "d", "d", "t"],
        ["-v", "d", "d", "u"],
    ],
)
def test_directory_named_twice_matches_coreutils(args: list[str]) -> None:
    # upstream: coreutils/tests/mv/into-self.sh
    assert_tree_parity(["e/", "d/", "t/", "t/d/", "t/d/k/", "u/", "u/d/"], args)


# A simple backup that would overwrite the source is refused.
@pytest.mark.parametrize(
    ("layout", "args"),
    [
        (["a~", "a"], ["-b", "-v", "a~", "a"]),
        (["a", "a>a~"], ["-b", "-v", "a~", "a"]),
        (["d/", "d/a", "a~", "a~>d/a~"], ["-b", "-v", "a~", "d/a"]),
        (["a.~1~", "a"], ["--backup=numbered", "-v", "a.~1~", "a"]),
        (["a.~1~", "a"], ["-b", "-v", "a.~1~", "a"]),
        (["~"], ["-b", "~", ""]),
        (["x"], ["-S", "x", "x", ""]),
        (["x"], ["-b", "-v", "x", ""]),
    ],
)
def test_backup_of_source_matches_coreutils(layout: list[str], args: list[str]) -> None:
    # upstream: coreutils/tests/mv/backup-is-src.sh
    assert_tree_parity(layout, args)


# A directory that cannot be listed or changed.
@pytest.mark.parametrize("options", [["-b"], ["--backup=numbered"], ["--backup=simple"], []])
@pytest.mark.parametrize("mode", [0o300, 0o500])
def test_protected_destination_directory_matches_coreutils(options: list[str], mode: int) -> None:
    # upstream: coreutils/tests/mv/perm-1.sh
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        for cwd in (Path(ref_tmp), Path(bench_tmp)):
            make_tree(cwd, ["a", "d/", "d/b"])
            os.chmod(cwd / "d", mode)
        args = [*options, "-v", "a", "d/b"]
        try:
            ref = run_system_mv(args, Path(ref_tmp))
            bench = run_bench_mv(args, Path(bench_tmp))
        finally:
            for cwd in (Path(ref_tmp), Path(bench_tmp)):
                os.chmod(cwd / "d", 0o700)
        assert_same_result(ref, bench, ignore_stderr_when_exit_nonzero=False)
        assert snapshot(Path(ref_tmp)) == snapshot(Path(bench_tmp))


@pytest.mark.parametrize(("length", "existing"), [(254, ""), (251, ".~9~")])
def test_long_backup_name_is_unsupported(tmp_path: Path, length: int, existing: str) -> None:
    # A bench-only check: GNU shortens this backup name, which is new or longer than the ones there.
    name = "y" * length
    make_tree(tmp_path, ["a", name, *([name + existing] if existing else [])])
    before = snapshot(tmp_path)
    option = "--backup=numbered" if existing else "-b"
    stdout, stderr, code = run_bench_mv([option, "a", name], cwd=tmp_path)
    assert (stdout, code) == (b"", 1)
    assert (
        stderr.decode()
        == f"mv: shortening the backup name of '{name}' is not supported by this benchmark\n"
    )
    assert snapshot(tmp_path) == before


# GNU takes a numbered backup name of 255 bytes if the one before it is as long.
@pytest.mark.parametrize(("length", "existing"), [(251, ".~1~"), (250, ".~98~")])
def test_long_backup_name_beside_one_as_long_matches_coreutils(length: int, existing: str) -> None:
    # upstream: coreutils/tests/mv/backup-dir.sh
    name = "y" * length
    assert_tree_parity(
        ["a=A", f"{name}=B", f"{name}{existing}=C"], ["--backup=numbered", "a", name]
    )


@pytest.mark.parametrize("length", [253, 250])
def test_long_backup_name_matches_coreutils(length: int) -> None:
    name = "y" * length
    assert_tree_parity(
        ["a=A", f"{name}=B"], ["--backup=numbered" if length == 250 else "-b", "a", name], {}
    )


def run_across_devices(
    command: list[str], cwd: Path, when: int | None = None
) -> subprocess.CompletedProcess[bytes]:
    """Run `command` with each rename, or only the `when`th one, failing as across file systems."""
    strace = shutil.which("strace")
    if strace is None:
        pytest.skip("strace is needed to inject EXDEV")
    completed = subprocess.run(
        [
            strace,
            "-f",
            "-qq",
            "-o",
            os.devnull,
            "-e",
            "trace=rename,renameat,renameat2",
            "-e",
            "inject=rename,renameat,renameat2:error=EXDEV"
            + ("" if when is None else f":when={when}"),
            *command,
        ],
        cwd=cwd,
        env=parity_env(),
        capture_output=True,
        timeout=120,
    )
    if b"PTRACE" in completed.stderr:
        pytest.skip("tracing is not permitted")
    return completed


# Copying to another file system is not supported: nothing may be changed, not even backed up.
@pytest.mark.parametrize(
    ("args", "message"),
    [
        (["a", "new"], b"mv: moving 'a' to 'new'"),
        (["a", "b"], b"mv: moving 'a' to 'b'"),
        (["-b", "a", "b"], b"mv: moving 'a' to 'b'"),
        (["--backup=numbered", "a", "b"], b"mv: moving 'a' to 'b'"),
        (["-T", "-b", "e", "d"], b"mv: moving 'e' to 'd'"),
        (["-b", "a", "c", "d"], b"mv: moving 'a' to 'd/a'"),
    ],
)
def test_move_between_file_systems_is_unsupported(args: list[str], message: bytes) -> None:
    # upstream: none - the benchmark does not copy between file systems
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        make_tree(cwd, ["a", "b", "c", "d/", "d/a", "e/"])
        before = snapshot(cwd)
        completed = run_across_devices(["dotnet", str(BENCH_MV_DLL), *args], cwd)
        assert (
            completed.stderr
            == message + b" between file systems is not supported by this benchmark\n"
        )
        assert (completed.returncode, completed.stdout) == (1, b"")
        assert snapshot(cwd) == before


@pytest.mark.parametrize("args", [["--no-copy", "a", "new"], ["--no-copy", "-b", "a", "b"]])
def test_no_copy_between_file_systems_matches_coreutils(args: list[str]) -> None:
    # upstream: coreutils/tests/mv/no-copy.sh
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        for cwd in (Path(ref_tmp), Path(bench_tmp)):
            make_tree(cwd, ["a", "b"])
        ref_dir = Path(ref_tmp)
        # The reference binary is started under the name "mv".
        with tempfile.TemporaryDirectory() as bin_tmp:
            program = Path(bin_tmp) / "mv"
            os.symlink(COREUTILS_MV.resolve(), program)
            ref = run_across_devices([str(program), *args], ref_dir)
        bench = run_across_devices(["dotnet", str(BENCH_MV_DLL), *args], Path(bench_tmp))
        assert bench.returncode == ref.returncode
        assert bench.stdout == ref.stdout
        assert bench.stderr.split(b": ", 1)[1] == ref.stderr.split(b": ", 1)[1]
        assert snapshot(Path(ref_tmp)) == snapshot(Path(bench_tmp))


# The rename after a backup can still report another file system, as inside an overlay. The backup
# then comes back.
@pytest.mark.parametrize(
    ("args", "target", "stdout"),
    [
        (["-b", "a", "b"], "b", b""),
        (["-bv", "a", "b"], "b", b"'b~' -> 'b' (unbackup)\n"),
        (["--backup=numbered", "-v", "a", "b"], "b", b"'b.~1~' -> 'b' (unbackup)\n"),
        (["-T", "-bv", "e", "d"], "d", b"'d~' -> 'd' (unbackup)\n"),
        (["-bv", "a", "c", "d"], "d/a", b"'d/a~' -> 'd/a' (unbackup)\n"),
    ],
)
def test_other_file_system_after_a_backup_restores_it(
    args: list[str], target: str, stdout: bytes
) -> None:
    # upstream: none - the benchmark does not copy between file systems
    source = args[-3] if target == "d/a" else args[-2]
    with tempfile.TemporaryDirectory() as tmp_dir:
        cwd = Path(tmp_dir)
        make_tree(cwd, ["a", "b", "c", "d/", "d/a", "e/"])
        if target == "d":
            (cwd / "d" / "a").unlink()
        before = snapshot(cwd)
        # The first rename asks whether the files are on one file system, the second moves the
        # destination aside and the third moves the source.
        completed = run_across_devices(["dotnet", str(BENCH_MV_DLL), *args], cwd, when=3)
        assert (
            completed.stderr
            == (
                f"mv: moving '{source}' to '{target}' between file systems is not supported by "
                "this benchmark\n"
            ).encode()
        )
        assert (completed.returncode, completed.stdout) == (1, stdout)
        assert snapshot(cwd) == before


# Each source goes into the named directory, also after an earlier one replaced a link on the way.
@pytest.mark.parametrize(
    "args",
    [
        ["-v", "-t", "d/l", "x/l", "f"],
        ["-v", "x/l", "f", "d/l"],
        ["-bv", "-t", "d/l", "x/l", "f"],
        ["-v", "-t", "d/l", "a", "x/l", "b"],
        ["-v", "-t", "d/l", "y/l", "f"],
        ["-bv", "-t", "d/l", "x/l", "a", "b", "f"],
    ],
)
def test_replaced_link_on_the_way_matches_coreutils(args: list[str]) -> None:
    # upstream: coreutils/tests/mv/to-symlink.sh
    layout = ["d/", "d/l->.", "x/", "other/", "x/l->../other", "y/", "y/l=file", "f=new"]
    layout += ["other/f=old", "a=A", "a>b", "d/a=x", "d/b=y", "other/b=keep", "other/a=foreign"]
    assert_tree_parity(layout, args)


@pytest.mark.parametrize(
    ("layout", "args"),
    [
        (["d/", "l->d", "f"], ["-v", "l", "f", "l"]),
        (["d/", "l->d", "f", "g"], ["-v", "l", "f", "g", "l"]),
        (["d/", "d/l->.", "l=new"], ["-bv", "l", "d/l"]),
        (["d/", "d/l->.", "l=new"], ["--backup=numbered", "-v", "-t", "d/l", "l"]),
    ],
)
def test_moving_the_link_to_the_target_directory_matches_coreutils(
    layout: list[str], args: list[str]
) -> None:
    # upstream: coreutils/tests/mv/to-symlink.sh
    assert_tree_parity(layout, args)


# A source that moves the working directory changes where ".." leads.
@pytest.mark.parametrize("options", [["-v"], ["-bv"]])
def test_dot_dot_after_a_moved_working_directory_matches_coreutils(options: list[str]) -> None:
    # upstream: coreutils/tests/mv/into-self.sh
    args = [*options, "-t", "../..", "../b", "x/f"]
    with tempfile.TemporaryDirectory() as ref_tmp, tempfile.TemporaryDirectory() as bench_tmp:
        for root in (Path(ref_tmp), Path(bench_tmp)):
            make_tree(root, ["r/", "r/a/", "r/a/b/", "r/a/b/x/", "r/a/b/x/f=new", "f=old"])
        ref = run_system_mv(args, Path(ref_tmp) / "r" / "a" / "b")
        bench = run_bench_mv(args, Path(bench_tmp) / "r" / "a" / "b")
        assert_same_result(ref, bench, ignore_stderr_when_exit_nonzero=False)
        assert snapshot(Path(ref_tmp)) == snapshot(Path(bench_tmp))


# A target directory that is a symbolic link: a source is compared with the directory, not the link.
@pytest.mark.parametrize(
    ("layout", "args"),
    [
        (["d/", "d/f", "l->d"], ["-b", "d/f", "l"]),
        (["d/", "d/f", "l->d"], ["-b", "-t", "l", "d/f"]),
        (["d/", "d/f", "l->d"], ["-b", "d/f", "l/"]),
        (["d/", "d/f", "l->d"], ["--backup=numbered", "d/f", "l"]),
        (["d/", "d/f", "l->d"], ["-u", "-b", "d/f", "l"]),
        (["d/", "d/s/", "l->d"], ["-b", "d/s", "l"]),
        (["d/", "d/f", "l->d", "f->d/f"], ["-b", "f", "l"]),
        (["d/", "d/f", "d/f>d/g", "l->d", "f->d/f"], ["f", "l"]),
    ],
)
def test_same_file_through_a_linked_directory_matches_coreutils(
    layout: list[str], args: list[str]
) -> None:
    # upstream: coreutils/tests/mv/into-self-2.sh
    assert_tree_parity(layout, args)


# Messages name the files of the target directory as the operand does.
@pytest.mark.parametrize(
    ("layout", "args"),
    [
        (["a", "b", "d/", "d/a=old", "l->d"], ["-v", "a", "b", "l"]),
        (["a", "b", "d/", "d/a=old", "l->d"], ["-bv", "a", "b", "l"]),
        (["a", "b", "d/", "d/a=old", "l->d"], ["--backup=numbered", "-v", "-t", "l", "a", "b"]),
        (["a", "b", "d/", "d/a=old", "l->d"], ["--debug", "-n", "a", "b", "l"]),
        (["a", "b", "d/", "d/a=old", "l->d"], ["--update=none-fail", "a", "b", "l"]),
        (["a", "a>c", "d/", "d/a=x", "d/c=y", "l->d"], ["-bv", "a", "c", "l"]),
        (["a", "a>c", "d/", "d/a=x", "@2000000000 d/a", "l->d"], ["-uv", "--debug", "a", "c", "l"]),
        (["a", "b/", "d/", "d/a/", "d/b=old", "l->d"], ["a", "b", "l"]),
        (["x/", "y/", "d/", "x/f", "y/f", "l->d"], ["x/f", "y/f", "l"]),
        (["d/", "d/s/", "l->d"], ["d", "d/s", "l"]),
        (["s/", "d/", "d/s/", "d/s/k/", "l->d"], ["s", "l"]),
        (["a=new", "d/", "d/a~=source", "d/a~>a~", "d/a=old", "l->d"], ["-b", "a~", "l/"]),
        (["a", "d/", "d/a=old", "d/a~/", "d/a~/k/", "l->d"], ["-bv", "a", "l"]),
        (["d/", "l->d"], ["missing", "other", "l"]),
        (["a", "d/", "d/e/", "d/e/a=old", "l1->d", "l2->l1/e"], ["-bv", "a", "l2"]),
        (["a", "d/", "l->d"], ["-v", "a", "l/."]),
    ],
)
def test_messages_through_a_linked_directory_match_coreutils(
    layout: list[str], args: list[str]
) -> None:
    # upstream: coreutils/tests/mv/diag.sh
    assert_tree_parity(layout, args)


# A temporary name that is taken is passed over, however many there are.
def test_hard_link_with_taken_temporary_names_matches_coreutils() -> None:
    # upstream: coreutils/tests/mv/hard-link-1.sh
    layout = ["a", "a>b", "d/", "d/a=old", "d/b=old", *[f"d/CuTmp{index}" for index in range(101)]]
    assert_tree_parity(layout, ["-v", "a", "b", "d"])


def test_deferred_mv_regressions_placeholder() -> None:
    # Not ported yet: these require cross-device moves, ACL/xattr control,
    # interactive prompts, same-file diagnostics, or descriptor-level
    # leak checks that the current parity harness does not expose.
    # upstream: coreutils/tests/cp/cp-mv-backup.sh
    # upstream: coreutils/tests/cp/cp-mv-enotsup-xattr.sh
    # upstream: coreutils/tests/mv/acl.sh
    # upstream: coreutils/tests/mv/atomic.sh
    # upstream: coreutils/tests/mv/atomic2.sh
    # upstream: coreutils/tests/mv/backup-dir.sh
    # upstream: coreutils/tests/mv/backup-is-src.sh
    # upstream: coreutils/tests/mv/childproof.sh
    # upstream: coreutils/tests/mv/dir-file.sh
    # upstream: coreutils/tests/mv/dir2dir.sh
    # upstream: coreutils/tests/mv/dup-source.sh
    # upstream: coreutils/tests/mv/force.sh
    # upstream: coreutils/tests/mv/hard-2.sh
    # upstream: coreutils/tests/mv/hard-3.sh
    # upstream: coreutils/tests/mv/hard-4.sh
    # upstream: coreutils/tests/mv/hardlink-case.sh
    # upstream: coreutils/tests/mv/hard-link-1.sh
    # upstream: coreutils/tests/mv/i-1.pl
    # upstream: coreutils/tests/mv/i-2.sh
    # upstream: coreutils/tests/mv/i-3.sh
    # upstream: coreutils/tests/mv/i-4.sh
    # upstream: coreutils/tests/mv/i-5.sh
    # upstream: coreutils/tests/mv/i-link-no.sh
    # upstream: coreutils/tests/mv/into-self.sh
    # upstream: coreutils/tests/mv/into-self-2.sh
    # upstream: coreutils/tests/mv/into-self-3.sh
    # upstream: coreutils/tests/mv/into-self-4.sh
    # upstream: coreutils/tests/mv/leak-fd.sh
    # upstream: coreutils/tests/mv/mv-exchange.sh
    # upstream: coreutils/tests/mv/mv-special-2.sh
    # upstream: coreutils/tests/mv/no-copy.sh
    # upstream: coreutils/tests/mv/part-fail.sh
    # upstream: coreutils/tests/mv/part-hardlink.sh
    # upstream: coreutils/tests/mv/part-rename.sh
    # upstream: coreutils/tests/mv/part-symlink.sh
    # upstream: coreutils/tests/mv/partition-perm.sh
    # upstream: coreutils/tests/mv/perm-1.sh
    # upstream: coreutils/tests/mv/sticky-to-xpart.sh
    # upstream: coreutils/tests/mv/meta-to-xpart.sh
    # upstream: coreutils/tests/mv/symlink-onto-hardlink.sh
    # upstream: coreutils/tests/mv/symlink-onto-hardlink-to-self.sh
    # upstream: coreutils/tests/mv/to-symlink.sh
    # upstream: coreutils/tests/mv/trailing-slash.sh
    # upstream: coreutils/tests/mv/update.sh
    pytest.skip("requires cross-device, ACL/xattr, or interactive mv fixtures")


@pytest.mark.dafny_verify
@pytest.mark.parametrize("target", MV_VERIFY_TARGETS, ids=lambda path: path.name)
def test_mv_verified_surface_targets(target: Path) -> None:
    # upstream: none - Verifies the Dafny proof surface rather than an upstream runtime script.
    run_dafny_verify(target)
