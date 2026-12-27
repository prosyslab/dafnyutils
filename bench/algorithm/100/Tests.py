"""Raw command-line cases for algorithm-100."""

from pathlib import Path

import pytest

from benchmarks.definition import BenchmarkDefinition
from benchmarks.runtime_cases import RuntimeCase, assert_runtime_observation, load_runtime_cases
from tools.test_support import (
    bench_dll_path,
    build_bench_utility,
    evaluation_target_root,
    run_bench_utility,
    run_dafny_verify,
)

SOURCE = Path(__file__).resolve().parent
ROOT = evaluation_target_root(SOURCE.parents[2])
UTILITY = "algorithm-100"
PROJECT = ROOT / "bench/algorithm/100"
DEFINITION = BenchmarkDefinition.from_yaml_file(SOURCE / "benchmark.yaml")


@pytest.fixture(scope="session")
def candidate() -> Path:
    build_bench_utility(ROOT, UTILITY)
    return bench_dll_path(ROOT, ROOT / "_build/bench" / f"{UTILITY}_bench.dll")


# Every original positive input reaches the executable through standard input.
@pytest.mark.parametrize("case", load_runtime_cases(SOURCE / "cases.json"))
def test_runtime_case(candidate: Path, case: RuntimeCase) -> None:
    actual = run_bench_utility(candidate, [], ROOT, input_data=case.input.encode("utf-8"))
    assert_runtime_observation(case, actual, DEFINITION.evaluation.output_contract)


# Empty standard input must produce a diagnostic rather than an unproved answer.
def test_invalid_input(candidate: Path) -> None:
    stdout, stderr, exit_code = run_bench_utility(candidate, [], ROOT)
    assert stdout == b""
    assert stderr
    assert exit_code == 2


# Unsupported command arguments must fail before the solver executes.
def test_invalid_argument(candidate: Path) -> None:
    stdout, stderr, exit_code = run_bench_utility(candidate, ["--unknown"], ROOT, input_data=b"1\n")
    assert stdout == b""
    assert stderr
    assert exit_code == 2


# Input outside the limits of the problem statement gets the invalid-input diagnostic.
@pytest.mark.parametrize(
    "text",
    [
        "0 0\n",
        "1 1\n.\n",
        "1 1\nx\n",
        "1 2\nw\n",
        "1 2001\nw" + "." * 2000 + "\n",
    ],
    ids=lambda value: "long" if len(value) > 40 else None,
)
def test_outside_limits(candidate: Path, text: str) -> None:
    stdout, stderr, exit_code = run_bench_utility(
        candidate, [], ROOT, input_data=text.encode("utf-8")
    )
    assert stdout == b""
    assert stderr == b"algorithm100: invalid input\n"
    assert exit_code == 2


# Input at the limits of the statement is accepted.
@pytest.mark.parametrize(
    ("text", "expected"),
    [
        ("1 1\nw\n", b"w\n"),
        (
            "2000 2000\nw" + "." * 1999 + "\n" + ("." * 2000 + "\n") * 1998 + "." * 1999 + "w\n",
            b"w"
            + b"+" * 1999
            + b"\n"
            + (b"+" + b"." * 1998 + b"+\n") * 1998
            + b"+" * 1999
            + b"w\n",
        ),
    ],
    ids=lambda value: "long" if len(value) > 40 else None,
)
def test_at_limits(candidate: Path, text: str, expected: bytes) -> None:
    stdout, stderr, exit_code = run_bench_utility(
        candidate, [], ROOT, input_data=text.encode("utf-8")
    )
    assert (stdout, stderr, exit_code) == (expected, b"", 0)


# Local proof checks preserve the complete implementation and proof surface.
@pytest.mark.dafny_verify
@pytest.mark.parametrize(
    "filename", ["Algorithm100Core.dfy", "Algorithm100Proof.dfy", "Algorithm100.dfy"]
)
def test_verify_module(filename: str) -> None:
    run_dafny_verify(PROJECT / filename)
