"""Raw command-line cases for algorithm-63."""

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
UTILITY = "algorithm-63"
PROJECT = ROOT / "bench/algorithm/63"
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
        "0 1\n",
        "1 0\n5\n",
        "1 1000000001\n5\n",
        "1 5\n0\n",
        "1 5\n1000000001\n",
        "2 5\n1\n",
    ],
    ids=lambda value: "long" if len(value) > 40 else None,
)
def test_outside_limits(candidate: Path, text: str) -> None:
    stdout, stderr, exit_code = run_bench_utility(
        candidate, [], ROOT, input_data=text.encode("utf-8")
    )
    assert stdout == b""
    assert stderr == b"algorithm63: invalid input\n"
    assert exit_code == 2


# Input at the limits of the statement is accepted.
@pytest.mark.parametrize(
    ("text", "expected"),
    [
        ("1 1\n1\n", b"1\n"),
        ("2 1000000000\n1000000000 1000000000\n", b"3\n"),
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
    "filename", ["Algorithm63Core.dfy", "Algorithm63Proof.dfy", "Algorithm63.dfy"]
)
def test_verify_module(filename: str) -> None:
    run_dafny_verify(PROJECT / filename)
