"""Native behavior of the core adapter that the contracts of `bench/core` rely on."""

from __future__ import annotations

import fcntl
import os
import shutil
import subprocess
from pathlib import Path

import pytest

pytestmark = pytest.mark.integration

ROOT = Path(__file__).resolve().parents[2]
EILSEQ = 84
EAGAIN = 11


@pytest.fixture(scope="module")
def probe(tmp_path_factory: pytest.TempPathFactory) -> Path:
    if shutil.which("dafny") is None or shutil.which("dotnet") is None:
        pytest.skip("dafny and dotnet are required")
    out = tmp_path_factory.mktemp("core-adapter")
    subprocess.run(
        [
            "dafny",
            "build",
            "--no-verify",
            "--standard-libraries:false",
            "--allow-warnings",
            "--allow-external-contracts",
            "--output",
            str(out / "probe.dll"),
            "tests/fixture/core_adapter_probe.dfy",
            "bench/core/IOExtern.cs",
        ],
        cwd=ROOT,
        env=dict(os.environ, MSBuildProjectExtensionsPath=f"{out / 'obj'}/"),
        check=True,
        timeout=600,
    )
    return out / "probe.dll"


def run(probe: Path, *args: str, cwd: str | bytes | None = None) -> str:
    completed = subprocess.run(
        ["dotnet", str(probe), *args], capture_output=True, cwd=cwd, check=True, timeout=60
    )
    return completed.stdout.decode()


def test_names_that_are_not_utf8_fail_instead_of_merging(probe: Path, tmp_path: Path) -> None:
    base = os.fsencode(tmp_path)
    listed = os.path.join(base, b"listed")
    os.mkdir(listed)
    for name in (b"\xff", b"\xfe"):
        Path(os.fsdecode(os.path.join(listed, name))).touch()
    os.symlink(b"\xff", os.path.join(base, b"link"))
    unnamed = os.path.join(base, b"\xfd")
    os.mkdir(unnamed)

    # The failure stays: the model is unchanged, so the next read asks the same.
    assert run(probe, "list", os.fsdecode(listed)) == f"err {EILSEQ}\nagain {EILSEQ}\n"
    assert run(probe, "link", str(tmp_path / "link")) == f"err {EILSEQ}\n"
    assert run(probe, "cwd", cwd=unnamed) == f"err {EILSEQ}\n"
    assert run(probe, "cwd", cwd=base) == f"cwd {tmp_path}\n"


def test_a_stream_stays_failed_after_a_write_that_committed_nothing(probe: Path) -> None:
    reader, writer = os.pipe()
    try:
        flags = fcntl.fcntl(writer, fcntl.F_GETFL)
        fcntl.fcntl(writer, fcntl.F_SETFL, flags | os.O_NONBLOCK)
        filled = 0
        for chunk in (b"x" * 4096, b"x"):
            try:
                while True:
                    filled += os.write(writer, chunk)
            except BlockingIOError:
                pass
        with subprocess.Popen(
            ["dotnet", str(probe), "write"],
            stdin=subprocess.PIPE,
            stdout=writer,
            stderr=subprocess.PIPE,
        ) as process:
            assert process.stdin is not None and process.stderr is not None
            assert process.stderr.readline() == f"first {EAGAIN}\n".encode()
            drained = 0
            while drained < filled:
                drained += len(os.read(reader, filled - drained))
            process.stdin.close()
            # The pipe is empty now, and the same request still gets the same answer.
            assert process.stderr.readline() == f"second {EAGAIN}\n".encode()
            assert process.wait(timeout=60) == 0
        os.close(writer)
        writer = -1
        assert os.read(reader, 1) == b""
    finally:
        os.close(reader)
        if writer >= 0:
            os.close(writer)
