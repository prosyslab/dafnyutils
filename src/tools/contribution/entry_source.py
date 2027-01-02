"""Check that an execution entry still resolves when a release withholds the solution files.

A release delivers the entry without the body of `RunCore`, and replaces every Core and Proof
file by an empty module without includes. What the rest of the entry uses must therefore come
from the specification files and `bench/core`, through includes that remain. A release also
drops the specification declarations that the contract of `RunCore` does not reach; this check
does not see that, but the publication of a task resolves the delivered entry.
"""

from __future__ import annotations

import posixpath
import re
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path

from benchmarks.definition import BenchmarkDefinition
from benchmarks.profiles import ResolvedBenchmark, utility_paths

_COMMENT = re.compile(r"//[^\n]*|/\*.*?\*/", re.DOTALL)
_INCLUDE = re.compile(r'^include\s+"([^"]+)"', re.MULTILINE)
_IMPORT = re.compile(r"^\s*import\s+(opened\s+)?(\w+)(?:\s*=\s*(\w+))?", re.MULTILINE)
_MODULE = re.compile(r"^(?:abstract\s+)?module\s+(?:\{:[^}]*\}\s*)*(\w+)", re.MULTILINE)
# The body starts at the first brace that ends a line; its closing brace stands below `method`.
_RUN_CORE_BODY = re.compile(
    r"^( *)method\s+(?:\{:[^}]*\}\s*)*RunCore\b.*?\{$(.*?)^\1\}$", re.MULTILINE | re.DOTALL
)


@dataclass(frozen=True)
class DeliveredModules:
    """Name the modules that the delivered entry reaches, whole or emptied."""

    complete: frozenset[str]
    emptied: frozenset[str]


def withheld_sources(sources: tuple[str, ...], entry: str) -> frozenset[str]:
    """Select the files of a task that a release empties."""
    return frozenset(
        source
        for source in sources
        if source != entry
        and Path(source).parent.name != "Spec"
        and not Path(source).stem.endswith(("Spec", "Schema"))
    )


def delivered_modules(
    entry: str, withheld: frozenset[str], read: Callable[[str], str]
) -> DeliveredModules:
    """Follow the includes of an entry as far as a release keeps them."""
    complete: set[str] = set()
    emptied: set[str] = set()
    seen: set[str] = set()
    pending = [entry]
    while pending:
        path = pending.pop()
        if path in seen:
            continue
        seen.add(path)
        code = _COMMENT.sub("", read(path))
        (emptied if path in withheld else complete).update(_MODULE.findall(code))
        if path not in withheld:
            folder = posixpath.dirname(path)
            pending += [
                posixpath.normpath(posixpath.join(folder, include))
                for include in _INCLUDE.findall(code)
            ]
    return DeliveredModules(frozenset(complete), frozenset(emptied))


def entry_problems(source: str, modules: DeliveredModules) -> tuple[str, ...]:
    """Report what an entry takes from a withheld file outside of the body of `RunCore`."""
    code = _COMMENT.sub("", source)
    body = _RUN_CORE_BODY.search(code)
    if body is None:
        return ("has no method RunCore in the layout of dafny format",)
    delivered = code[: body.start(2)] + code[body.end(2) :]
    problems: list[str] = []
    for opened, alias, target in _IMPORT.findall(delivered):
        module = target or alias
        if module in modules.complete:
            continue
        if module not in modules.emptied:
            problems.append(
                f"must include the file of {module} itself: "
                "a release empties the Core and Proof files"
            )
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
    entry = paths["wrapper"]

    def read(path: str) -> str:
        return (root / path).read_text(encoding="utf-8")

    sources = tuple(
        path.relative_to(root).as_posix() for path in (root / paths["utility_dir"]).rglob("*.dfy")
    )
    try:
        modules = delivered_modules(entry, withheld_sources(sources, entry), read)
        problems = entry_problems(read(entry), modules)
    except FileNotFoundError:
        return ()
    return tuple(f"{entry} {problem}" for problem in problems)
