"""Check that an execution entry still resolves when a release withholds the solution files.

A release delivers the entry without the body of `RunCore`, and replaces every Core and Proof
file by an empty module. What the rest of the entry uses must therefore come from the
specification files and `bench/core`.
"""

from __future__ import annotations

import re
from pathlib import Path

from benchmarks.definition import BenchmarkDefinition
from benchmarks.profiles import ResolvedBenchmark, utility_paths

_COMMENT = re.compile(r"//[^\n]*|/\*.*?\*/", re.DOTALL)
_INCLUDE = re.compile(r'^include\s+"([^"]+)"', re.MULTILINE)
_IMPORT = re.compile(r"^\s*import\s+(opened\s+)?(\w+)(?:\s*=\s*(\w+))?", re.MULTILINE)
# The body starts at the first brace that ends a line; its closing brace stands below `method`.
_RUN_CORE_BODY = re.compile(r"^( *)method RunCore\b.*?\{$(.*?)^\1\}$", re.MULTILINE | re.DOTALL)


def withheld_modules(sources: tuple[str, ...], entry: str) -> frozenset[str]:
    """Name the modules of a task whose files a release empties."""
    return frozenset(
        Path(source).stem
        for source in sources
        if source != entry
        and Path(source).parent.name != "Spec"
        and not Path(source).stem.endswith(("Spec", "Schema"))
    )


def entry_problems(source: str, spec_file: str, withheld: frozenset[str]) -> tuple[str, ...]:
    """Report what an entry takes from a withheld module outside of the body of `RunCore`."""
    problems: list[str] = []
    if spec_file not in (Path(include).name for include in _INCLUDE.findall(source)):
        problems.append(
            f"must include {spec_file} itself: a release empties the Core and Proof files"
        )
    code = _COMMENT.sub("", source)
    body = _RUN_CORE_BODY.search(code)
    if body is None:
        return (*problems, "has no method RunCore in the layout of dafny format")
    delivered = code[: body.start(2)] + code[body.end(2) :]
    for opened, alias, target in _IMPORT.findall(delivered):
        module = target or alias
        if module not in withheld:
            continue
        if opened:
            problems.append(f"must not open {module}, which a release withholds")
        problems.extend(
            f"uses {module}.{name} outside of the body of RunCore, but a release withholds {module}"
            for name in sorted(set(re.findall(rf"\b{alias}\.(\w+)", delivered)))
        )
    return tuple(problems)


def entry_source_problems(root: Path, definition: BenchmarkDefinition) -> tuple[str, ...]:
    """Check the entry of a task; a build reports an entry that does not exist."""
    paths = utility_paths(ResolvedBenchmark.from_definition(definition), definition.task_id)
    try:
        source = (root / paths["wrapper"]).read_text(encoding="utf-8")
    except FileNotFoundError:
        return ()
    sources = tuple(
        path.relative_to(root).as_posix() for path in (root / paths["utility_dir"]).rglob("*.dfy")
    )
    problems = entry_problems(
        source, Path(paths["spec"]).name, withheld_modules(sources, paths["wrapper"])
    )
    return tuple(f"{paths['wrapper']} {problem}" for problem in problems)
