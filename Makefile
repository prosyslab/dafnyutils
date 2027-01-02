# Standalone benchmark checks and local toolchain builds.

.PHONY: test test-unit test-integration test-final verify-core scaffold fmt build-coreutils clean

# verify-core runs CORE_JOBS Dafny processes, each with CORE_CORES solver processes.
CORE_JOBS ?= 4
CORE_CORES ?=

# An installed package of another checkout must not replace the sources of this one.
export PYTHONPATH := $(CURDIR)/src$(if $(PYTHONPATH),:$(PYTHONPATH))

test:
	@$(MAKE) --no-print-directory test-unit

test-unit:
	@python3 -m pytest -q

test-integration:
	@python3 -m pytest -q -m integration

test-final:
	@$(MAKE) --no-print-directory test-unit && $(MAKE) --no-print-directory test-integration

verify-core:
	@python3 -m tools.verify_core --jobs $(CORE_JOBS) $(if $(CORE_CORES),--cores $(CORE_CORES))

scaffold:
	@test -n "$(KIND)" -a -n "$(ID)" || \
		{ echo 'usage: make scaffold KIND=<coreutils|algorithm> ID=<task-id>' >&2; exit 2; }
	@python3 -m tools.scaffold --kind "$(KIND)" --id "$(ID)"

# Python and Rust are formatted everywhere because CI enforces both. Dafny is not enforced,
# so only the .dfy files you changed or added are formatted, as the pre-commit hook does.
# Scaffold templates hold {{...}} placeholders, which the Dafny parser rejects.
FMT_DFY := '*.dfy' ':(exclude)tools/benchmark_templates/'
fmt:
	ruff format .
	ruff check --fix --exit-zero .
	cargo fmt --manifest-path tools/coreutils_fuzzer/Cargo.toml --all
	{ git diff -z --name-only --diff-filter=ACMR HEAD -- $(FMT_DFY); \
		git ls-files -z --others --exclude-standard -- $(FMT_DFY); } | xargs -0 -r dafny format

build-coreutils:
	@tools/build-coreutils

clean:
	@test "$(abspath $(or $(BUILD_DIR),_build))" = "$(CURDIR)/_build" || \
		{ echo 'clean only removes the default _build directory' >&2; exit 2; }
	rm -rf -- "$(CURDIR)/_build"
