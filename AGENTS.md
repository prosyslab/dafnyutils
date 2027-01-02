# Repository Agent Instructions

## Task scope, planning, and subagent models

Handle simple tasks directly: inspect, code, and run basic checks without a plan,
wiki update, index change, or separate verification agent. For complex tasks, ask
the user before writing a plan; wait for their response before planning or
implementation. Apply the detailed plan workflow below only when a plan is agreed.
Keep plans in the location allowed by this repository's record policy.

When delegating, use `gpt-6-luna` or `claude-haiku-5-5` for context exploration,
`gpt-6.1-terra` or `claude-sonnet-5-6` for development, and `gpt-6.1-sol` or
`claude-opus-5-6` for independent verification and review. Always use `xhigh`
reasoning. Each Claude model is the same tier as the GPT model paired with it; use
the family your agent runtime provides, and set Claude reasoning through its
`effort` level. If neither listed model for a task is accessible, use an accessible
model of the same tier. If no same-tier model or delegation is available, report it.

## Purpose

Dafnyutils is a benchmark repository that tests whether agents can write code and
proofs from formal specifications of GNU coreutils written in Dafny. It includes
a model of system state as well as program logic. This model lets us specify and
verify effects on the system. We check the model through differential testing:
we compare its behavior with the original GNU coreutils binaries.

Dafnyutils owns problem data, specifications, hidden tests, reference material,
benchmark-construction tooling and the contributor tools in `src/tools/`. It
retains the complete `tools/coreutils_fuzzer`, including its Rust engine, Python
launcher and Docker support. The `tools` package (`src/tools/contribution`,
`src/tools/test_support.py`, `src/tools/execution.py` and the modules they use)
validates definitions, builds and verifies tasks and runs the contributor checks in
the development container, without the integration repository. The root integration
repository owns evaluation: analysis, submission grading, candidate isolation,
oracle execution, scoring policy and public-profile release checks. Its evaluator
invokes the retained fuzzer when the benchmark definition requires it, uses the
definition's target and applies root-owned budgets. Cosyn owns reusable agent
harnesses. The installed `benchmarks` package remains data-only: it must not
import the root package, evaluator, analysis client, Cosyn or `tools`. `tools`
must not import the root package, evaluator, analysis client or Cosyn. Compose
these packages only in the root integration repository. The evaluator must not
import experiment policy or Cosyn. This ownership split records the explicitly
authorized evaluator migration; benchmark behavior and integrity rules remain.
Benchmark `Tests.py` files and their scaffold templates are test material; they
import the execution helpers from `tools` (`tools.test_support`,
`tools.execution`). This exception does not apply to the installed `benchmarks`
data package.

## Instruction scope

- Follow applicable repository and directory-level instructions, subject to
  higher-priority instructions and execution permissions.
- Read additional instructions governing files you will edit.
- Subdirectory instructions may specialize this workflow, but must not silently
  weaken its evidence or benchmark-integrity requirements.
- Do not modify instructions merely to bypass a restriction on the current task.
- Do not create or maintain repository-owned `plan/` or `wiki/` directories,
  including nested tool directories. The user explicitly removed these local
  agent records. Keep temporary working plans under
  `/workspace/tmp/<task-slug>/`; maintain reusable documentation in `README.md`,
  `CONTRIBUTING.md` or the relevant `docs/` page. Integration-wide coordination
  records follow the integration repository's instructions outside this repository.
- Put non-sensitive maintenance scratch and generated artifacts in
  `/workspace/tmp/<task-slug>/`, and simple experiment artifacts in
  `/workspace/tmp/experiment/<run-id>/`. Benchmark and private evidence must use
  the protocol-authorized location and existing isolation rules. Maintained
  documentation summarizes commands and results and references external artifacts
  with their availability; it does not serve as artifact storage.
- Before finishing, confirm that repository-owned `plan/` and `wiki/` directories
  were not recreated and that `.gitignore` covers them at every depth. Independent
  submodules and generated vendor checkouts retain their own record policies.

## Required workflow: inspect -> implement -> verify -> document

### 1. Inspect and recover context

- Establish whether the task is repository maintenance or an evaluated benchmark
  run. Apply the evaluation-memory boundary below before reading prior records.
- Inspect the working tree and relevant source, specifications, tests, and build
  configuration. Preserve unrelated and pre-existing changes.
- Search for existing helpers, types, lemmas, and similar behavior before designing
  replacements.
- Resolve unclear requirements by inspecting available evidence. If behavior,
  scope, or constraints remain unclear, ask the user before implementing. Do not
  silently choose an interpretation that changes the task's meaning.

### 2. Implement

- Keep changes small and focused on the requested task.
- Obtain any newly required approval before making the corresponding change.
- Capture useful findings and failed approaches with evidence as they occur.

### 3. Verify and preserve knowledge

- Run the relevant checks and record commands, working directories, relevant
  versions, tested revision or working-tree state, outcomes, and skipped checks
  with reasons. Distinguish test success from Dafny verification success.
- If a code change invalidates documented knowledge, update that knowledge or
  mark it `stale` with a reason in the same change set.

### 4. Close or hand off accurately

- Review the final diff against the requested scope.
  Remove unrelated edits without discarding pre-existing user changes.
- Report completion only when acceptance criteria and required checks are
  satisfied, or an authorized scope change explicitly removes a requirement.
  An environment blocker or an unrun required check is not a passing result.
- Before stopping, record completed work, remaining work, blockers, relevant
  process/artifact locations, and the next concrete action.
- Report changes, validation results, and limitations in the final response.
  Do not claim work is complete merely because a process started.

## Benchmark integrity and evaluation-memory boundary

- Treat task-provided specifications, allowed inputs, expected behavior, proof
  scope, evaluator behavior, and scoring rules as fixed unless the task explicitly
  authorizes changes to those layers. Identify affected layers.
- Do not weaken specifications, remove meaningful checks, narrow benchmark inputs,
  hardcode benchmark answers, or change evaluation behavior to obtain a pass.
- Do not introduce unproved assumptions, trust annotations, or verification skips
  to manufacture proof success. Preserve the intended proof obligations.
- Do not inspect or copy evaluator-only tests, hidden expected outputs, reference
  solutions, or other prohibited material into candidate-visible files or prompts.
- Development memory is not automatically authorized benchmark input.
  Prior proofs and solutions can disclose answers. This restriction includes
  their index entries, not just document bodies.
- In an evaluated run, read only records explicitly permitted by the evaluation
  protocol. If memory permissions are unspecified, stop and clarify before reading
  prior task-specific records. A document label does not grant access permission.
- Use run-isolated documentation snapshots unless the protocol explicitly permits
  shared memory. Record the permitted document snapshot and material read in the
  run's authorized manifest. Do not silently feed new findings into later
  evaluation runs or alter a running evaluation's inputs.
- Keep restricted findings in the protocol's authorized artifact location.
  Permission to share development knowledge is not permission to
  contaminate benchmark evaluation.

## Implementation and dependencies

- Reuse existing helpers, data types, abstractions, and lemmas. Do not duplicate
  behavior merely because its current location is inconvenient. Dafny lemmas that
  "Placement of Shared Facts" in `bench/AGENTS.md` keeps apart are the exception.
- Fix root causes instead of masking failures with fallback behavior. Add a new
  behavioral heuristic only with explicit human approval.
- Use exception handling only at external boundaries such as API calls, file I/O,
  or external-data parsing. Catch specific, expected exceptions around the smallest
  relevant operation. Do not wrap an entire workflow or suppress programming bugs.
- Do not add speculative exception handling for failures without a concrete basis.
- Request approval before adding a package or library. Do not evade that approval
  by reimplementing a library-sized substitute from scratch.
- Creating an independent Git worktree is allowed, subject to execution
  permissions. Preserve other worktrees and unrelated changes; never remove or
  reset another task's work as cleanup.

## Build

- Use the repository's development container for builds, verification and tests.
  It provides the pinned .NET SDK and Dafny fork.
- If the relevant project has a `Makefile`, use its supported build targets.
  Inspect the file and project documentation; do not invent target names.
- Prefer existing test and verification targets when they provide the required
  scope. If a required target or prerequisite is unavailable, record the blocker
  and resolve it rather than silently bypassing the build procedure.

## Python

- Import names from their defining modules; do not create package-root re-export
  facades. Keep `__init__.py` files empty, and do not use wildcard imports or
  define `__all__`.
- Give each constant one canonical name. Do not create aliases by assigning one
  constant to another constant.
- Use `dataclass` for structured internal data and Pydantic `BaseModel` for models
  read from or written to external JSON. Dependency approval still applies if
  Pydantic is not already available.
- Use `"""` for multiline strings.
- Use `Enum`, not `Literal`, for a type representing a fixed set of string values.
- Never use `importlib` or import-related tricks. Resolve cyclic imports by
  redesigning module boundaries.

## Tests

- Add realistic, bug-triggerable tests of observable behavior. Do not add ad hoc
  cases merely to exercise the implementation you just wrote.
- Each test must cover one scenario, either a normal case or an error case.
  Add a one-line intention comment immediately above the test or its decorators.
- Do not test whether a prompt substring appears or does not appear in an LLM
  payload. Test the relevant behavior or structured contract instead.
- Remove existing development tests whose setup, execution, or teardown can make
  disk I/O a bottleneck or create substantial filesystem pressure. Never add or
  reintroduce them under new names, helpers, fixtures, scripts, or markers. This
  includes bulk repository, benchmark-support, or runtime tree copying; repeated
  native builds and generated compiler/build trees; bulk or deep temporary trees;
  large file/archive payloads, logs, or subprocess output captured to disk;
  repeated real writes; disk stress; and `fsync`, `fdatasync`, `sync`, or equivalent sync
  workloads, even when the synchronized files are tiny. Include delayed pytest
  temporary-directory cleanup in this review.
- Never add or retain development tests that bulk-read or hash whole installed
  toolchain or runtime trees, including through fixtures or digest helpers. Use a
  tiny, fixed synthetic tree or fake the digest boundary instead. Warm filesystem
  caches and process caches do not exempt this workload or justify reintroducing
  it under another name, helper, script, or marker.
- Before authoring or retaining a development test, trace transitive calls through
  helpers, fixtures (including shared and autouse fixtures), scripts, native tools,
  and production code, including atomic-save and forced-sync implementations.
  Bound file count, size, depth, reads, writes, sync calls, and cleanup across
  parametrization and fixture lifetimes; fake providers or command transports do
  not make real workspace publication or copying safe. If disk cost is uncertain,
  do not add the test. Never execute suspect workloads merely to identify them.
- Never add or retain Python development tests that create, use, or delete temporary
  directories, directly or through fixtures, helpers, native tools, production
  calls, or delayed cleanup. This includes `tmp_path`, `tmpdir`, their factories,
  `tempfile.TemporaryDirectory`, `mkdtemp`, and equivalent APIs. Tiny or fixed
  temporary fixtures, session scope, skips, opt-ins, integration markers, and
  faster storage are not exceptions. Delete offending tests and exclusive support;
  use in-memory data and fake external boundaries without relocating the workload.
  Preserve benchmark datasets, oracle/scoring fixtures, and fixed task contracts.
- When real Docker development tests are necessary, create at most one shared
  container for the entire test session and run all checks there. Do not create
  and remove containers repeatedly per test or parametrized case; keep meaningful
  isolation assertions within the shared session lifecycle.
- Classify development tests by execution weight with the registered
  `integration` marker. Unmarked tests are serial units; mark tests that invoke
  native Dafny tools, real subprocesses or shell scripts, concurrent process
  lifecycles, or multi-component evaluation/release/archive workflows as
  integration. Use function-level markers in mixed modules when practical.
  Keep `dafny_verify` for its existing benchmark test-selection meaning; it is
  not an execution-weight marker.
- From the Dafnyutils root, `make test` and `make test-unit` run the development
  unit tier serially. Run `make test-integration` only for final validation after
  implementation and routine checks; `make test-final` runs unit and integration
  tiers sequentially. Task commands also run from this repository in the
  development container: `make -C bench/utils/<utility> build|test|verify` (or
  `bench/algorithm/<number>`) runs one task's stages, `lint` checks the task
  definition and `final-check` runs the contributor gate.
- If no Dafny source file changes, exclude `tests/bench` from routine regression
  testing. This does not excuse skipping checks affected by changes to generated
  specifications, verifier invocation, toolchains, or evaluation code. Use focused
  checks, or obtain approval for a necessary benchmark run.
- When removing a feature, update or remove its existing tests as appropriate.
  Do not add a new test whose sole purpose is to prove that the feature is absent.

## Dafny and proofs

- Before adding, moving or deleting a lemma or shared declaration in `bench/core`
  or `tests/core`, follow "Placement of Shared Facts" in `bench/AGENTS.md`. A proof
  without a caller may be the only evidence that a contract can be satisfied.
- Read `DAFNYSTYLE.md` before modifying Dafny code. If it is unavailable, report
  the blocker instead of inventing its contents.
- On a verification timeout, first identify the expensive proof obligation. Guide
  the verifier with local `assert ... by { ... }` blocks, existing lemmas, or small
  reusable lemmas before changing the time limit.
- Increase a verification time limit only after proof guidance is insufficient or
  the remaining cost is inherent. Record the obligation, attempts, evidence, and
  justification.
- Do not hide instability by widening verification ranges, changing scope to mask
  the failure, or skipping the timed-out obligation. Preserve proof coverage and
  report exactly what was and was not verified.

## Experiments

- Run experiments in `tmux`. Record the session name, command, configuration,
  relevant versions, logs, exit status, and result artifacts. If `tmux` is
  unavailable, report the blocker rather than silently changing execution mode.
- For experiments requiring the OpenAI API, use an approved network-capable
  environment. If sandbox restrictions prevent access, request the approved
  outside-sandbox execution path. Never bypass permissions or disable safeguards.
- Never put credentials or sensitive API payloads in documentation or logs.
  Do not fabricate API results when credentials or permissions are unavailable.

## Commits

- Create commits only when requested. Keep each commit small, cohesive, and focused
  on one logical change.
- Use `[Subject] <verb-first description>`.
- `Subject` must be one short word without spaces, begin with an uppercase letter,
  and name the changed area. The description must begin with a lowercase verb.
- Example: `[Proof] simplify the sequence preservation lemma`.
- Write the entire commit message in English. After the subject, write a short
  body of about three to four sentences that states what the problem was and what
  the commit changes to fix it, naming any affected specification,
  implementation, proof, evaluator, dataset, or scoring layer. Do not describe
  validation commands, test counts or results, or process notes; mention a
  limitation only when a reader needs it.
- Include an accurate `Co-authored-by: Full Name <email>` trailer for every
  co-author who materially contributed including Codex.
- Never create merge commits. Integrate branches by rebasing onto the target
  branch and landing by fast-forward or GitHub's **Rebase and merge**.

## Explanations

- Present the key result first, then concrete supporting evidence and limitations.
- In Korean explanations, write the Korean term first and the English term in
  parentheses when needed. Do not casually mix untranslated English into Korean.
- Preserve exact code identifiers, paths, commands, and externally defined names.
  Follow the existing language of source code and repository documentation.
