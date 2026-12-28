"""The guard judgement of `tools.verify_core`."""

from __future__ import annotations

from tools import verify_core

GUARD_FILE = """module M {
  lemma Helper()
  {}

  // GUARD
  lemma Claim()
    ensures false // GOAL
  {
    Helper();
  }
}
"""
FINISHED = "Dafny program verifier finished with 1 verified, 1 error\n"
REFUTED = (
    "tests/core/guards/g.dfy(8,2): Error: a postcondition could not be proved\n"
    "tests/core/guards/g.dfy(7,12): Related location: this postcondition\n"
)
TIMED_OUT = "tests/core/guards/g.dfy(7,12): Error: Verification of 'M.Claim' timed out\n"
HINT = "tests/core/guards/g.dfy(9,4): Error: a precondition could not be proved\n"


def judge(output: str, text: str = GUARD_FILE) -> list[str]:
    return verify_core.judge_guard("g.dfy", text, output)


def test_refuted_goal_passes() -> None:
    assert judge(REFUTED + FINISHED) == []


def test_goal_that_only_times_out_or_verifies_fails() -> None:
    assert judge(TIMED_OUT + FINISHED)
    assert judge(FINISHED)


def test_failure_away_from_a_goal_fails() -> None:
    helper = "tests/core/guards/g.dfy(3,2): Error: a postcondition could not be proved here\n"
    included = "bench/core/IO.dfy(7,2): Error: a postcondition could not be proved here\n"
    assert judge(helper + REFUTED + FINISHED)
    assert judge(included + REFUTED + FINISHED)
    assert judge(HINT + REFUTED + FINISHED)


def test_guard_without_a_goal_fails() -> None:
    assert judge(REFUTED + FINISHED, GUARD_FILE.replace(" // GOAL", ""))


def test_unfinished_run_fails() -> None:
    assert judge("g.dfy(7,2): Error: unresolved identifier\n1 resolution error detected\n")
