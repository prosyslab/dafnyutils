"""Verify the core contracts, their admissibility lemmas and their negative guards.

Positive files, `bench/core/*.dfy` and `tests/core/*.dfy`, must verify. A guard file in
`tests/core/guards/` states something false about the contracts. Every declaration marked
with a `// GUARD` line ends some of its lines with `// GOAL`: the assertions and
postconditions that state the false claim. Each of them must be refuted, not merely run out
of time, and nothing else in the file may fail, not even a proof hint of the guard.
"""

from __future__ import annotations

import argparse
import os
import re
import subprocess
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
GUARD_MARK = "// GUARD"
GOAL_MARK = "// GOAL"
REFUTED = "could not be proved"
# Admissibility files of a specification that does not use the current contracts yet.
WAITING_FOR_MIGRATION = {"nl_utf8_separator.dfy": "the nl specification is not migrated"}
MEMBER = re.compile(
    r"^  (?:(?:ghost|twostate|least|greatest|opaque) )*"
    r"(?:lemma|method|function|predicate|datatype|type|newtype|const|class|trait|iterator)\b"
)
ERROR = re.compile(r"^(?P<file>.+?)\((?P<line>\d+),\d+\): Error")
RELATED = re.compile(r"^(?P<file>.+?)\((?P<line>\d+),\d+\): Related location")
FINISHED = re.compile(r"^Dafny program verifier finished with \d+ verified", re.MULTILINE)


def sources(root: Path) -> tuple[list[Path], list[Path]]:
    """Return the positive files and the guard files."""
    positive = sorted((root / "bench/core").glob("*.dfy"))
    positive += sorted(
        path
        for path in (root / "tests/core").glob("*.dfy")
        if path.name not in WAITING_FOR_MIGRATION
    )
    guards = sorted((root / "tests/core/guards").glob("*.dfy"))
    if not positive or not guards:
        raise SystemExit("verify-core: core sources or guards are missing")
    return positive, guards


def guard_ranges(text: str) -> list[range]:
    """Return the lines of every declaration marked as a guard."""
    lines = text.splitlines()
    members = [number for number, line in enumerate(lines, 1) if MEMBER.match(line)]
    ranges = []
    for number, line in enumerate(lines, 1):
        if line.strip() != GUARD_MARK:
            continue
        declared = next((start for start in members if start > number), None)
        if declared is None:
            raise ValueError(f"line {number}: no declaration follows {GUARD_MARK}")
        following = next((start for start in members if start > declared), len(lines) + 1)
        ranges.append(range(declared, following))
    return ranges


def failures(name: str, output: str) -> list[tuple[str, set[int]]]:
    """Return every error with the lines of the file `name` that it points at."""
    found: list[tuple[str, set[int]]] = []
    for line in output.splitlines():
        error = ERROR.match(line)
        located = error or RELATED.match(line)
        if error:
            found.append((line, set()))
        if located and found and Path(located["file"]).name == name:
            found[-1][1].add(int(located["line"]))
    return found


def judge_guard(name: str, text: str, output: str) -> list[str]:
    """Require a refutation of each goal of each guard and no failure anywhere else."""
    ranges = guard_ranges(text)
    if not ranges:
        return ["no declaration is marked as a guard"]
    goals = {n for n, line in enumerate(text.splitlines(), 1) if line.rstrip().endswith(GOAL_MARK)}
    problems = [
        f"the guard declared at line {span.start} has no goal"
        for span in ranges
        if not goals.intersection(span)
    ]
    problems += [
        f"the goal at line {goal} is outside every guard"
        for goal in sorted(goals)
        if not any(goal in span for span in ranges)
    ]
    if not FINISHED.search(output):
        return [*problems, "Dafny did not finish verification"]
    refuted: set[int] = set()
    for line, lines in failures(name, output):
        reached = goals.intersection(lines)
        if not reached:
            problems.append(f"failure away from a goal: {line}")
        elif REFUTED in line:
            refuted |= reached
    problems += [f"the goal at line {goal} was not refuted" for goal in sorted(goals - refuted)]
    return problems


def judge_positive(returncode: int, output: str) -> list[str]:
    """Require a successful verification."""
    if returncode == 0 and FINISHED.search(output):
        return []
    failures = [line for line in output.splitlines() if ERROR.match(line)]
    return [f"Dafny exit code {returncode}", *failures[:20]]


def check(dafny: str, source: Path, cores: int, logs: Path) -> tuple[Path, list[str], int]:
    """Verify one file with the flags of task verification and judge the result."""
    started = time.monotonic()
    completed = subprocess.run(
        [
            dafny,
            "verify",
            "--standard-libraries:false",
            "--allow-warnings",
            "--boogie=/randomSeed:42",
            "--isolate-assertions",
            "--verification-time-limit:30",
            "--allow-external-contracts",
            f"--cores:{cores}",
            str(source.relative_to(ROOT)),
        ],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=False,
    )
    output = completed.stdout + completed.stderr
    (logs / f"{source.parent.name}-{source.stem}.log").write_text(output)
    if source.parent.name == "guards":
        problems = judge_guard(source.name, source.read_text(), output)
    else:
        problems = judge_positive(completed.returncode, output)
    return source, problems, int(time.monotonic() - started)


def main(argv: list[str] | None = None) -> int:
    """Verify every file, at most `--jobs` of them at a time."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4, help="Dafny processes at a time")
    parser.add_argument(
        "--cores",
        type=int,
        default=max(1, (os.cpu_count() or 4) // 4),
        help="solver processes of each Dafny process",
    )
    parser.add_argument("--dafny", default=os.environ.get("DAFNY_BENCHMARK") or "dafny")
    args = parser.parse_args(argv)
    positive, guards = sources(ROOT)
    logs = ROOT / "_build/verify-core"
    logs.mkdir(parents=True, exist_ok=True)
    for name, reason in WAITING_FOR_MIGRATION.items():
        print(f"SKIPPED tests/core/{name}: {reason}")
    failed = 0
    # Large files first, so that no long verification starts last.
    ordered = sorted(positive + guards, key=lambda path: path.stat().st_size, reverse=True)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        pending = [pool.submit(check, args.dafny, path, args.cores, logs) for path in ordered]
        for finished in as_completed(pending):
            source, problems, seconds = finished.result()
            kind = "guard" if source.parent.name == "guards" else "positive"
            verdict = "FAILED" if problems else "ok"
            print(f"{verdict} {kind} {source.relative_to(ROOT)} ({seconds}s)", flush=True)
            for problem in problems:
                print(f"    {problem}")
            failed += bool(problems)
    print(f"verify-core: {len(positive)} positive and {len(guards)} guard files, {failed} failed")
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
