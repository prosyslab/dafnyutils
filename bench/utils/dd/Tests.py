"""Observable GNU dd stream parity; the benchmark cases never create fixture trees."""

import os
import subprocess
from pathlib import Path

import pytest

from tools.execution import run_candidate
from tools.test_support import (
    BENCH_COMMAND_TIMEOUT_SEC,
    assert_result_matches_reference,
    bench_dll_path,
    coreutils_binary_path,
    evaluation_target_root,
    parity_env,
    run_bench_utility,
    run_coreutils_utility,
    run_dafny_verify,
)

ROOT = evaluation_target_root(Path(__file__).resolve().parents[3])
PROJECT = ROOT / "bench" / "utils" / "dd"
pytestmark = pytest.mark.integration


@pytest.fixture(scope="session")
def executables() -> tuple[Path, Path]:
    """Consume artifacts prepared by the supported build/layout gate."""
    candidate = bench_dll_path(ROOT, ROOT / "_build" / "bench" / "dd_bench.dll")
    assert candidate.is_file(), "build the candidate with make -C bench/utils/dd build"
    reference = coreutils_binary_path(ROOT, ROOT / "_build" / "coreutils" / "src" / "dd")
    assert reference.is_file(), "build the pinned GNU reference with make build-coreutils"
    return reference, candidate


def assert_parity(
    executables: tuple[Path, Path], args: list[str], input_data: bytes = b""
) -> tuple[bytes, bytes, int]:
    reference, candidate = executables
    expected = run_coreutils_utility(reference, "dd", args, PROJECT, input_data=input_data)
    actual = run_bench_utility(candidate, args, PROJECT, input_data=input_data)
    assert_result_matches_reference(expected, actual, ignore_stderr_when_exit_nonzero=False)
    return expected


# Suppress transfer statistics while retaining every binary byte in a plain copy.
def test_status_none_copy(executables: tuple[Path, Path]) -> None:
    # upstream: coreutils/tests/dd/misc.sh
    payload = bytes(range(256)) + b"final\x00\xff"
    assert assert_parity(executables, ["status=none"], payload) == (payload, b"", 0)


# Honor GNU informational options regardless of surrounding operand positions.
@pytest.mark.parametrize("option", ["--help", "--version"])
@pytest.mark.parametrize("surrounding", ["before", "after", "both"])
def test_informational_option_position(
    executables: tuple[Path, Path], option: str, surrounding: str
) -> None:
    # upstream: coreutils/tests/help/help-version-getopt.sh
    args = (["BEFORE"] if surrounding in {"before", "both"} else []) + [option]
    if surrounding in {"after", "both"}:
        args.append("AFTER")
    assert assert_parity(executables, args)[2] == 0


# Change only ASCII case, including already converted input and high bytes.
@pytest.mark.parametrize("conversion", ["lcase", "ucase"])
@pytest.mark.parametrize(
    "input_data", [b"abcdefghijklmnopqrstuvwxyz\n", b"ABCDEFGHIJKLMNOPQRSTUVWXYZ\n"]
)
def test_case_conversion(
    executables: tuple[Path, Path], conversion: str, input_data: bytes
) -> None:
    # upstream: coreutils/tests/dd/conv-case.sh
    assert_parity(executables, ["status=none", f"conv={conversion}"], input_data)


# Make bs override even later ibs/obs settings before padding the final input block.
def test_bs_overrides_ibs_obs(executables: tuple[Path, Path]) -> None:
    # upstream: coreutils/tests/dd/misc.sh
    assert assert_parity(
        executables, ["status=none", "bs=3", "ibs=10", "obs=10", "conv=sync"], b"x\n"
    ) == (b"x\n\0", b"", 0)


# Count bytes before globally swapping adjacent pairs across odd block boundaries.
@pytest.mark.parametrize("count_args", [["count=14B"], ["count=14", "iflag=count_bytes"]])
def test_byte_count_swab(executables: tuple[Path, Path], count_args: list[str]) -> None:
    # upstream: coreutils/tests/dd/bytes.sh
    assert assert_parity(
        executables,
        ["status=none", "ibs=3", "obs=5", "iflag=fullblock", "conv=swab", *count_args],
        b"0123456789abcdefghijklm\n",
    ) == (b"1032547698badc", b"", 0)


# Accumulate an entire input record while preserving the final short block.
def test_fullblock_stream(executables: tuple[Path, Path]) -> None:
    # upstream: coreutils/tests/dd/misc.sh
    assert assert_parity(executables, ["status=none", "bs=4", "iflag=fullblock"], b"a\nb\n") == (
        b"a\nb\n",
        b"",
        0,
    )


# Reject the malformed recursive integer operands listed by GNU's byte-count test.
@pytest.mark.parametrize("value", ["B", "B1", "Bx1", "KBB", "BB", "KBb", "KBx", "x1", "1x", "1xx1"])
def test_invalid_integer(executables: tuple[Path, Path], value: str) -> None:
    # upstream: coreutils/tests/dd/bytes.sh
    assert assert_parity(executables, ["status=none", f"count={value}"])[2] == 1


# Keep the ambiguous zero multiplier warning even when status suppresses statistics.
def test_zero_multiplier_warning(executables: tuple[Path, Path]) -> None:
    # upstream: coreutils/tests/dd/misc.sh
    result = assert_parity(executables, ["status=none", "count=0x1"])
    assert result[0] == b"" and result[2] == 0
    assert result[1] == b"dd: warning: '0x' is a zero multiplier; use '00x' if that is intended\n"


# Retain overflow caused by a recognized unit even when later suffix text is bad.
def test_overflow_before_invalid_suffix(executables: tuple[Path, Path]) -> None:
    # upstream: none - GNU dd parse_integer/xstrtoumax overflow precedence.
    assert assert_parity(executables, ["status=none", "count=9223372036854775808bad"])[2] == 1


# Let a zero multiplier cancel the overflow result before classifying its suffix.
def test_zero_cancels_suffix_overflow(executables: tuple[Path, Path]) -> None:
    # upstream: none - GNU dd parse_integer recursive zero-multiplier behavior.
    result = assert_parity(
        executables, ["status=none", "count=0x9223372036854775808bad"], b"must remain unread"
    )
    assert result == (
        b"",
        b"dd: warning: '0x' is a zero multiplier; use '00x' if that is intended\n",
        0,
    )


# Preserve the distinct direct, full-buffer and final-buffer write diagnostics.
@pytest.mark.parametrize(
    ("operands", "payload"),
    [
        (["bs=3", "iflag=fullblock"], b"ABCDE\x00\xffremaining"),
        (["bs=3", "iflag=fullblock", "conv=lcase,swab"], b"ABCDE\x00\xffremaining"),
        (["bs=64", "iflag=fullblock", "conv=lcase,swab"], b"ABCDE\x00\xffremaining"),
        (["bs=3", "iflag=fullblock", "conv=lcase,swab"], b"ABC"),
    ],
    ids=["direct", "buffered-full", "buffered-final", "swab-carry-fills-final-block"],
)
def test_full_output(executables: tuple[Path, Path], operands: list[str], payload: bytes) -> None:
    # upstream: none - Native error boundary required by docs/implementation-notes.md.
    reference, candidate = executables
    args = ["status=none", *operands]
    with Path("/dev/full").open("wb") as full:
        expected = subprocess.run(
            ["dd", *args],
            executable=str(reference),
            cwd=PROJECT,
            input=payload,
            stdout=full,
            stderr=subprocess.PIPE,
            env=parity_env(),
            timeout=BENCH_COMMAND_TIMEOUT_SEC,
            check=False,
        )
        actual = run_candidate(
            candidate,
            args,
            cwd=PROJECT,
            input=payload,
            stdout=full,
            stderr=subprocess.PIPE,
            env=parity_env(),
            timeout=BENCH_COMMAND_TIMEOUT_SEC,
            check=False,
        )
    assert expected.returncode == actual.returncode == 1
    assert expected.stderr == actual.stderr


def run_both(
    executables: tuple[Path, Path],
    args: list[str],
    input_data: bytes = b"",
    closed: tuple[int, ...] = (),
) -> tuple[subprocess.CompletedProcess[bytes], subprocess.CompletedProcess[bytes]]:
    reference, candidate = executables

    def close_descriptors() -> None:
        for descriptor in closed:
            os.close(descriptor)

    env = parity_env()
    expected = subprocess.run(
        ["dd", *args],
        executable=str(reference),
        cwd=PROJECT,
        env=env,
        input=input_data,
        capture_output=True,
        timeout=BENCH_COMMAND_TIMEOUT_SEC,
        check=False,
        preexec_fn=close_descriptors,
    )
    actual = run_candidate(
        candidate,
        args,
        cwd=PROJECT,
        env=env,
        input=input_data,
        timeout=BENCH_COMMAND_TIMEOUT_SEC,
        preexec_fn=close_descriptors,
    )
    return expected, actual


# Warn for every "0x" factor before an operand fails, and report the first operand that GNU refuses.
@pytest.mark.parametrize(
    "operands",
    [
        ["foo=0x1", "status=none"],
        ["count=0x1x0x1", "status=none"],
        ["count=0x1", "ibs=0"],
        ["count=1x0x99999999999999999999", "status=none"],
        ["count=9223372036854775807z"],
        ["ibs=9223372036854775807z"],
        ["ibs=1x9223372036854775807z"],
        ["ibs=1x9223372036854775808z"],
        ["count=+ 1"],
        ["count= k"],
        ["count=1gB"],
        ["count=8EiB"],
        ["bs=0x1"],
        ["status=x,none"],
        ["status=none,x"],
        ["conv="],
        ["conv=lcase,"],
        ["iflag=nolinks"],
        ["iflag=binary"],
        ["oflag=text"],
        ["oflag=fullblock"],
        ["conv=lcase,ucase"],
        ["conv=excl,nocreat", "conv=ascii,ebcdic"],
        ["conv=block,unblock", "cbs=1"],
        ["iflag=direct,nocache"],
        ["oflag=direct", "oflag=nocache"],
        ["status=none", "nothing"],
        ["if=nofile", "count=x"],
        ["if=x", "foo"],
    ],
    ids=" ".join,
)
def test_operand_diagnostics(executables: tuple[Path, Path], operands: list[str]) -> None:
    # upstream: coreutils/tests/dd/misc.sh and coreutils/tests/dd/bytes.sh
    assert_parity(executables, operands, b"abc\n")


# Accept every spelling of a number that GNU accepts.
@pytest.mark.parametrize(
    "operands",
    [
        ["count= +1", "bs=2"],
        ["count=k"],
        ["count=00x1"],
        ["count=1Bx2B"],
        ["count=1kBx1"],
        ["ibs=1kiB", "obs=1kD", "count=1KiB"],
        ["bs=1w", "count=b"],
        ["count=9223372036854775807"],
        ["cbs=4", "status=progress", "status=noxfer", "status=none"],
    ],
    ids=" ".join,
)
def test_number_spellings(executables: tuple[Path, Path], operands: list[str]) -> None:
    # upstream: coreutils/tests/dd/bytes.sh
    assert_parity(executables, ["status=none", *operands], b"0123456789" * 200)


# Say which closed standard stream could not be set up, used or closed.
@pytest.mark.parametrize(
    ("operands", "payload", "closed"),
    [
        (["status=none"], b"abc", (0,)),
        (["status=none", "count=0"], b"abc", (0,)),
        (["status=none"], b"abc", (1,)),
        (["status=none", "count=0"], b"abc", (1,)),
        (["status=none"], b"", (1,)),
        (["status=none"], b"abc", (0, 1)),
        (["status=none"], b"abc", (2,)),
        (["status=none", "count=0x1"], b"abc", (2,)),
        (["status=none", "count=100B"], b"abc", (0,)),
        (["status=none", "count=0B"], b"abc", (0,)),
        (["status=none", "iflag=count_bytes"], b"abc", (0,)),
        (["status=none", "bs=100", "iflag=fullblock", "count=0x1B"], b"abc", (0, 1)),
        (["status=none", "count=2B"], b"abc", (1,)),
    ],
    ids=[
        "in",
        "in-count0",
        "out",
        "out-count0",
        "out-empty",
        "in-out",
        "err",
        "err-warning",
        "in-byte-count",
        "in-byte-count0",
        "in-count-bytes",
        "in-out-byte-count",
        "out-byte-count",
    ],
)
def test_closed_streams(
    executables: tuple[Path, Path], operands: list[str], payload: bytes, closed: tuple[int, ...]
) -> None:
    # upstream: none - GNU dd cleanup() closes both standard streams and reports a failure.
    expected, actual = run_both(executables, operands, payload, closed)
    assert (actual.returncode, actual.stdout, actual.stderr) == (
        expected.returncode,
        expected.stdout,
        expected.stderr,
    )


# Name the first operand that the benchmark leaves out, or the missing status=none.
@pytest.mark.parametrize(
    ("operands", "refused"),
    [
        (["if=x", "status=none"], "operand 'if=x'"),
        (["status=none", "of=x"], "operand 'of=x'"),
        (["status=none", "skip=1", "seek=1"], "operand 'skip=1'"),
        (["status=none", "conv=lcase,notrunc"], "operand 'conv=lcase,notrunc'"),
        (["status=none", "iflag=fullblock,direct"], "operand 'iflag=fullblock,direct'"),
        (["status=none", "oflag=count_bytes"], "operand 'oflag=count_bytes'"),
        (["count=1"], "copying without 'status=none'"),
        (["status=none", "status=noxfer"], "copying without 'status=none'"),
    ],
    ids=["if", "of", "skip", "conv", "iflag", "oflag", "no-status", "status-noxfer"],
)
def test_unsupported_operand(
    executables: tuple[Path, Path], operands: list[str], refused: str
) -> None:
    # upstream: none - Benchmark scope.
    _, candidate = executables
    result = run_bench_utility(candidate, operands, PROJECT, input_data=b"abc")
    message = f"dd: {refused} is not supported by this benchmark\n".encode()
    assert result == (b"", message, 1)


# Verify every task-local module needed for the direct RunCore specification.
@pytest.mark.dafny_verify
@pytest.mark.parametrize("filename", ["Impl/DdCore.dfy", "Proof/DdProof.dfy", "Impl/Dd.dfy"])
def test_verify_module(filename: str) -> None:
    # upstream: none - Checks the proof surface independently of GNU parity.
    run_dafny_verify(PROJECT / filename)
