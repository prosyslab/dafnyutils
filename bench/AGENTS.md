# Bench Verification Rules

## Task scope, planning, and subagent models

Handle simple tasks directly: inspect, code, and run basic checks without a plan,
wiki update, index change, or separate verification agent. For complex tasks, ask
the user before writing a plan; wait for their response before planning or
implementation. Apply the detailed plan workflow below only when a plan is agreed.
Keep plans in the location allowed by this repository's record policy.

When delegating, use `gpt-6-luna` with `xhigh` reasoning for context exploration,
`gpt-6.1-terra` with `high` reasoning for development, and `gpt-6.1-sol` with `high`
reasoning for independent verification and review. Do not silently substitute
models; report unavailable models or delegation capabilities.

## Final Specification Obligation

- In each utility entry point `<Utility>.dfy`, `RunCore` must have the specification entry point `Spec(...)` as its postcondition.
- The final proof obligation is `RunCore ==> Spec(...)`. A `CoreSummary ==> Spec(...)` lemma may support this proof, but does not replace it.
- `RunCore` and every method, loop and recursion it uses must prove termination. Only the shared runner (`BenchmarkItemTwostate`, `RunMain`) and the `Main` or `RunCli` wrapper that calls it may use `decreases *`.
- `Spec(...)` must be satisfiable for every input it accepts. An input without a permitted result makes a terminating `RunCore` impossible.

## IO Frames

- Declare every IO field that `RunCore` may change in its `modifies` clause, using the narrowest frame that matches its effects.
- Declare every IO object or field on which a predicate depends in its `reads` clause.
- Express IO field invariance only through `modifies` and `reads` frames. Do not use `old(...)`, unchanged-field predicates, or equivalent before/after equalities to restate frame-derived invariance.

## Spec/Core Boundary

- Define fixed user-facing text, such as help messages, version messages, and error messages, only in the spec module. Core modules should import and reuse the spec definitions instead of duplicating those strings.
- Specifications must describe observable behavior mathematically and declaratively.
- Prefer `exists`, `forall`, assign-such-that (`:|`), value relations, index and partition properties, sets and multisets, arithmetic properties, inductive judgments, `IOContract.*ContractFields`, and existential intermediate states.
- Do not compute specification results algorithmically or expose an algorithm through accumulator or index recursion, prefix-processing pipelines, recursive-descent parsers, execution state machines, or helpers that mirror Core control flow.
- Fixed text, direct classifications, natural mathematical functions, and direct map lookups may remain executable general functions.
- Core owns execution algorithms; Proof connects Core behavior to the declarative specification and discharges the final `RunCore ==> Spec(...)` obligation.
- Add a shared helper only after the same relation appears in two completed conversions. Do not add an executable-function audit tool or a shared Spec DSL.
- Implementation modules may import the spec module only to state or reuse contract summaries; spec modules must not import implementation, proof, or CLI modules.
- Keep implementation-only witnesses needed for executable construction in the implementation module and bridge them to the specification in the proof module.

## Proof Minimalism

- Minimize unnecessary `assert` statements and proof blocks. Keep only proof guidance that discharges a real verifier obligation or documents a non-obvious reasoning step.
