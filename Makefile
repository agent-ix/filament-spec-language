# SPDX-License-Identifier: AGPL-3.0-or-later
# Long lanes outside `ci` and `CI_CHECKS`: `fuzz-deep-input` and `proofs` (the
# Kani harnesses, which need `cargo kani` on PATH). Run them by hand or from a
# scheduled job.
.PHONY: test check-no-committed-binaries seam-probe seam-probe-capability string-edge route-lint limit-literals trace-ids function-size checked-input clean-clone-check release-check tag-release canonical-types refinement-versioning refinement-layering qualify parity cargo-deny-bans proofs fuzz-deep-input fuzz-snapshot_json fuzz-grammar_generated fuzz-typed_expression fuzz-eval_checked test-deep-format test-deep-measurements explicit-limit-qualification ci ci-default-features ci-all-features ci-clean-build ci-docs conformance pre-push build-no-std external-oracle check-test-support-off check-test-support-off-clippy check-root-features

# Fail when a tracked file is executable/binary content or exceeds
# the size ceiling. See the script's own header for the detection method and
# the ceiling's derivation.
check-no-committed-binaries:
	tools/check-no-committed-binaries.sh

# Structural validation uses all installed modules discovered at the caller's
# repository root. Keep the glob quoted so Quire expands it, including nested
# artifacts. A narrower document selection supports the native gate controls.
SPEC_VALIDATION_DOCUMENTS ?= spec/**/*.md
export SPEC_VALIDATION_DOCUMENTS
WORKSPACE_ROOT := $(abspath $(dir $(lastword $(MAKEFILE_LIST))))
QUIRE ?= quire
TRACE_ARGS ?= --id FR-097-AC-1
MATRIX_FORMAT ?= json

.PHONY: trace matrix
trace:
	@$(QUIRE) trace --scope "$(WORKSPACE_ROOT)" $(TRACE_ARGS)

matrix:
	@$(QUIRE) matrix --scope "$(WORKSPACE_ROOT)" --format "$(MATRIX_FORMAT)"

.PHONY: check-spec-validation
check-spec-validation:
	@helper="$(WORKSPACE_ROOT)/xtask/ci_spec_validation.rs"; \
	if [ ! -r "$$helper" ]; then \
	  echo "check-spec-validation: Rust validator helper is missing: $$helper" >&2; exit 1; \
	fi; \
	if ! rustc=$$(command -v rustc); then \
	  echo "check-spec-validation: rustc is required to build the Rust validator helper" >&2; exit 127; \
	fi; \
	target="$${CARGO_TARGET_DIR:-target}/ci-tools/spec-validation"; \
	mkdir -p "$$target"; \
	"$$rustc" --edition=2021 --crate-name fsl_ci_spec_validation -D warnings "$$helper" -o "$$target/check-spec-validation" || { \
	  echo "check-spec-validation: failed to build the Rust validator helper" >&2; exit 1; \
	}; \
	"$$target/check-spec-validation"

# The validator scans PATH for canonical npm @agent-ix/quire-cli JavaScript
# launchers, selecting the lexicographically first installation, then invokes
# it with the resolved Node executable. The child PATH is empty to prevent
# module installation during a gate.
# Missing modules must fail with the CLI's configuration diagnostic instead.

# QSL#214 (FR-063-AC-5): demonstrated on every full-gate run, not only when
# run by hand. Runs three normal builds (the root crate, fsl-route and
# fsl-eval) and five probe builds (fsl-semantics-check, the root crate, fsl-route,
# fsl-eval and fsl-replay under `RUSTFLAGS=--cfg seam_probe`) on their own, independent
# of whatever feature set the caller's own `cargo build`/`clippy` steps used.
seam-probe:
	cargo run --package xtask -- seam-probe
	$(MAKE) seam-probe-capability

seam-probe-capability:
	cargo test --locked --package xtask --lib seam_probe::tests::a_capability_variant_with_no_applicable_family_entry_does_not_compile -- --ignored --exact --test-threads=1

# QSL#214 (FR-064): scans the FSL crates' non-test source for a
# string comparison or string `match` outside a `#[string_edge]`-marked
# function. Part of `ci:` -- the lint gate FR-064 requires it to run in.
string-edge:
	cargo run --package arch-lint -- string-edge --fsl .

# The local push check keeps the fast source-shape checks at the front of the
# developer loop. Keep string-edge after formatting and Clippy so a push cannot
# bypass the dispatch-literal scan when those checks are run through this
# wrapper.
pre-push:
	cargo fmt --all -- --check
	cargo clippy --locked --workspace --all-targets -- -D warnings
	cargo run --locked --package arch-lint -- string-edge --fsl .

# FR-080-AC-3: scans the #185 registry crate (every file under
# fsl-route/src) for a static, OnceLock or thread_local! item -- ADR-012
# §5.3's registry evidence requires the registry stay an ordinary value,
# never ambient state.
route-lint:
	cargo run --package arch-lint -- route-lint --fsl .

# FR-255 (QSL-3573): fails when production code puts a type's maximum, an
# `UNLIMITED` constant or `unbounded()` where a limit goes, past what
# tools/arch-lint/limit-literals.allow names.
limit-literals:
	cargo run --package arch-lint -- limit-literals --fsl .

# QSL-4185: fails when a `.rs` file cites a whole-literal `FR-n-AC-m` or
# `NFR-n-AC-m` id that no `| id |` row under spec/ defines (a standard id
# carries the `FSpec-` prefix and is not read).
trace-ids:
	cargo run --package arch-lint -- trace-ids --fsl .

# QSL-4399: workspace function (300 lines) and Rust source-file (3,000 lines)
# limits; current overages are recorded in the shrink-only baseline.
# In CI_CHECKS and covered by the arch-lint size_ratchet test. The same lane
# holds every integration test binary to 60,000 lines and gives each root test
# module its reason (NFR-145, QSL-4402).
function-size:
	cargo run --package arch-lint -- size-ratchet --fsl .
	cargo run --package arch-lint -- test-binary-size --fsl .

# FR-270 (ADR-032 CK-1 to CK-5): fails when an execution, routing or replay
# stage entry takes a pre-check representation, or a stage crate calls a
# pre-check stage function.
checked-input:
	cargo run --locked -p arch-lint -- checked-input --fsl .

# NFR-017: prove the documented build works without host Cargo caches or patches.
# Run this and the release targets below with TMPDIR outside $HOME; the gate
# refuses Cargo config inherited from any ancestor of its clean clone.
clean-clone-check:
	cargo run --locked --package xtask -- clean-clone-check

# NFR-018: validate a tagged commit with the clean-clone build/source steps,
# and create release tags only after that same gate passes at HEAD.
release-check:
	cargo run --locked --package xtask -- release-check

tag-release:
	cargo run --locked --package xtask -- tag-release

# QSL-608 (FR-272): every `/// filament:canonical` type has one definition across
# the workspace's dependency graph. Part of `ci:`.
canonical-types:
	cargo run --locked -p arch-lint -- canonical-types --fsl .

# FR-340/FR-344 (ADR-017 RF-2): fails when a superseding revision in the real
# corpus does not admit a case its prior revision admitted, or when the gate
# reports anything but success (exit 0).
#
# FR-340: the corpus is generated into a temporary directory on every run from
# examples/config-version/model.semantic-ir.json. Nothing is committed.
refinement-versioning:
	@corpus=$$(mktemp -d "$${TMPDIR:-/tmp}/refinement-versioning.XXXXXX") && \
	trap 'rm -rf "$$corpus"' EXIT && \
	cargo run --package xtask -- refinement generate-versioning "$$corpus" && \
	cargo run --package xtask -- refinement versioning "$$corpus"

# FR-345: generate the real layering corpus into a temporary directory and run the layering CLI over it with no
# negotiation function. The target passes only the CLI's expected run: exit 21,
# every layer `unresolved (unsupported)` for reason `not-negotiated` over a
# non-empty candidate set, and every case and edge holding or not applicable
# (FR-345-AC-9).
refinement-layering:
	@corpus=$$(mktemp -d "$${TMPDIR:-/tmp}/refinement-layering.XXXXXX") && \
	trap 'rm -rf "$$corpus"' EXIT && \
	cargo run --package xtask -- refinement generate-layering "$$corpus" && \
	cargo run --package xtask -- refinement layering-check "$$corpus"

# FR-353: run complete-V1 conformance qualification against the published corpus.
# Without CORPUS it runs the corpus the standard publishes. The command line
# has no analysis host (FR-353-AC-6), so that run refuses until the
# Driver-hosted assembly supplies one.
qualify:
	cargo run --package xtask -- qualify $(if $(CORPUS),--corpus "$(CORPUS)")

# This standalone check needs the caller-selected orchestrating driver.
# It is intentionally absent from ci and all conformance lanes.
.PHONY: backend-agreement
backend-agreement:
	@test -n "$(CORPUS)" || { echo "usage: FSL=/absolute/path/fsl make backend-agreement CORPUS=<dir>" >&2; exit 2; }
	cargo run --package xtask -- backend-agreement --corpus "$(CORPUS)"

# FR-1051: explicit host-only cross-checks. This dedicated test target is
# `test = false`, so workspace and all-feature test runs do not execute tools.
external-oracle:
	TCK_REACH="$(TCK_REACH)" STORM_DOCKER="$(STORM_DOCKER)" CARGO_TARGET_DIR="$(WORKSPACE_ROOT)/target" ix-build run --owner "$(IX_BUILD_OWNER)" --ticket QSL-3502 --class block -- cargo test --locked --jobs 4 --package fsl-analyze --test external_oracle storm_agrees_with_each_exported_hand_value -- --test-threads=4
	TCK_REACH="$(TCK_REACH)" STORM_DOCKER="$(STORM_DOCKER)" CARGO_TARGET_DIR="$(WORKSPACE_ROOT)/target" ix-build run --owner "$(IX_BUILD_OWNER)" --ticket QSL-3502 --class block -- cargo test --locked --jobs 4 --package fsl-analyze --test external_oracle tck_reach_agrees_with_each_exported_hand_answer -- --test-threads=4 --nocapture

# FR-080-AC-2: denies the inventory/linkme/ctor crates outright
# (deny.toml), so a future contributor cannot repopulate the registry through
# a link-time/plugin-discovery mechanism instead of the ordinary value FR-075
# requires. ADR-013 §2: deny.toml's `filament-canonical` entry denies a second
# copy of FSL's one RFC 8785 implementation. The recipe runs with
# `--workspace`, so both checks cover every workspace crate, not only the
# root package's graph. Scoped to `check bans` -- deny.toml configures no
# license or advisory policy.
#
# Install: `cargo install cargo-deny --locked`. This target FAILS when
# `cargo-deny` is not on PATH, with that install command --
# `.github/workflows/ci.yml` is `workflow_dispatch`-only, so `make ci` is the
# gate that actually runs in practice, and a machine without cargo-deny must
# not be able to report a green `make ci` over a tree that depends on one of
# the three banned registry-discovery crates (PR #305 review round 2,
# finding 4). There is no `SKIP_CARGO_DENY`-style opt-out.
#
# The `cargo-deny`-backed trigger test in `fsl-route/tests/it/route_registry.rs`
# (`cargo_deny_bans_the_three_registry_crates`) still skips, rather than
# fails, when the binary is absent: it is a network/tool test exercising the
# same binary this target already requires, so this target failing first is
# what actually enforces the check locally.
cargo-deny-bans:
	@if command -v cargo-deny >/dev/null 2>&1; then \
		cargo deny --workspace check bans; \
	else \
		echo "cargo-deny-bans: cargo-deny is not installed; run \`cargo install cargo-deny --locked\` to install it" >&2; \
		exit 1; \
	fi

# =============================================================================
# Local development against sibling checkouts (one-copy-deps, agent-ix
# org-wide: IR #225, RT #88, CG #196).
#
# `use-local` writes a gitignored .cargo/config.toml that patches each
# first-party git dependency to its working tree at $(SIBLINGS)/<repo>,
# uncommitted edits included. It validates every entry before writing
# anything, so a bad entry leaves an existing config untouched. It first
# snapshots Cargo.lock to the gitignored .cargo/Cargo.lock.pre-local (only if
# no snapshot exists); `use-remote` deletes the config and restores the lock
# from that snapshot (and does nothing to the lock if there is none). So the
# lock returns to its state before the first `use-local`; lock changes made
# while a patch is active are discarded, and a `cargo update -p` made without
# a patch is kept.
# Format: <repo>:<crate>:<crate-dir>; entries are grouped by repo here, in
# any order, so each repo gets exactly one [patch] table.
# SIBLINGS is the directory holding the sibling clones: the parent of the main
# checkout, so it is also right from a linked worktree. Override to relocate.
#
# Note: this repo's own `ci:`/`ci-*` targets below still pass `--locked`
# unconditionally -- `make use-local` and `make ci` together will fail on the
# lockfile mismatch a local patch introduces. Run confined `cargo build`/
# `cargo test` (no `--locked`) under `use-local`.
# =============================================================================

SIBLINGS ?= $(shell cd "$$(git rev-parse --path-format=absolute --git-common-dir)/../.." && pwd -P)
LOCAL_PATCHES ?= filament-contract-ir:filament-contract-model:crates/filament-contract-model \
	filament-canonical:filament-canonical:. \
	ix-trace-rs:ix-trace-rs:.

.PHONY: use-local
use-local:
	@set -e; mkdir -p .cargo; \
	for spec in $(LOCAL_PATCHES); do \
	  if [ "$$(printf '%s' "$$spec" | tr -cd ':' | wc -c)" != 2 ] || printf '%s' "$$spec" | grep -q '::\|^:\|:$$'; then \
	    echo "use-local: malformed LOCAL_PATCHES entry '$$spec' (want repo:crate:dir)" >&2; exit 1; \
	  fi; \
	  repo=$${spec%%:*}; rest=$${spec#*:}; dir=$${rest#*:}; \
	  if [ ! -f "$(SIBLINGS)/$$repo/$$dir/Cargo.toml" ]; then \
	    echo "use-local: $(SIBLINGS)/$$repo is not cloned (no Cargo.toml at $(SIBLINGS)/$$repo/$$dir); clone agent-ix/$$repo next to this repo" >&2; exit 1; \
	  fi; \
	done; \
	[ -f .cargo/Cargo.lock.pre-local ] || cp Cargo.lock .cargo/Cargo.lock.pre-local; \
	: > .cargo/config.toml; \
	repos=$$(for spec in $(LOCAL_PATCHES); do printf '%s\n' "$${spec%%:*}"; done | awk '!seen[$$0]++'); \
	first=1; \
	for repo in $$repos; do \
	  [ "$$first" = 1 ] || printf '\n' >> .cargo/config.toml; first=0; \
	  printf '[patch."https://github.com/agent-ix/%s"]\n' "$$repo" >> .cargo/config.toml; \
	  for spec in $(LOCAL_PATCHES); do \
	    [ "$${spec%%:*}" = "$$repo" ] || continue; \
	    rest=$${spec#*:}; crate=$${rest%%:*}; dir=$${rest#*:}; \
	    printf '%s = { path = "%s/%s/%s" }\n' "$$crate" "$(SIBLINGS)" "$$repo" "$$dir" >> .cargo/config.toml; \
	  done; \
	done; echo "wrote .cargo/config.toml"; \
	meta=$$(mktemp); \
	if ! cargo metadata --format-version 1 >/dev/null 2>"$$meta"; then \
	  cat "$$meta" >&2; rm -f "$$meta" .cargo/config.toml; \
	  [ ! -f .cargo/Cargo.lock.pre-local ] || { cp .cargo/Cargo.lock.pre-local Cargo.lock; rm -f .cargo/Cargo.lock.pre-local; }; \
	  echo "use-local: cargo metadata failed under the patch" >&2; exit 1; \
	fi; \
	if grep -q 'patch .* was not used' "$$meta"; then \
	  cat "$$meta" >&2; rm -f "$$meta" .cargo/config.toml; \
	  [ ! -f .cargo/Cargo.lock.pre-local ] || { cp .cargo/Cargo.lock.pre-local Cargo.lock; rm -f .cargo/Cargo.lock.pre-local; }; \
	  echo "use-local: a patch was not used; the sibling's version does not satisfy the requirement" >&2; exit 1; \
	fi; \
	rm -f "$$meta"

.PHONY: use-remote
use-remote:
	rm -f .cargo/config.toml
	@if [ -f .cargo/Cargo.lock.pre-local ]; then mv .cargo/Cargo.lock.pre-local Cargo.lock; echo "restored Cargo.lock from the pre-local snapshot"; fi

# FSL #154: default-feature build of `--all-targets` (including `tests/`) is
# its own gate, separate from the `--all-features` one below.
#
# A workspace-wide build unifies features across every package, dev-
# dependencies included. `filament-spec-language`'s dev-dependency turns on
# `fsl-semantics/test-support`, `fsl-forms`'s turns on
# `fsl-cst/test-support`, and several crates' turn on
# `filament-exact/test-support` (the charge log, from the `filament-exact`
# repository), so `--workspace` builds those crates with `test-support` on
# even here. Selecting one package with `--all-targets` can also enable its
# own feature through a self dev-dependency. The isolated library and binary
# commands in `check-test-support-off-clippy` exclude dev-targets, preserve
# production defaults and lint each declaring crate with the feature off.
# These commands lint the selected crate, not its dependencies or test suites.
# `check-test-support-off` remains the separate compile-only check.
# `filament-exact`'s own default-feature gate runs in its repository.
# Explicit children keep feature-lane executables separate even on warm runs.
# Every command receives its lane's directory; tooling outside these lanes
# continues to use the caller's root and its own Cargo feature selection.
# Resolve paths in the shell from environment data so quotes, backticks and
# dollars remain literal path bytes instead of becoming Make expansions.
ifneq ($(origin CI_DEFAULT_TARGET_DIR),undefined)
override CI_DEFAULT_TARGET_DIR := $(value CI_DEFAULT_TARGET_DIR)
export CI_DEFAULT_TARGET_DIR
endif
ifneq ($(origin CI_ALL_TARGET_DIR),undefined)
override CI_ALL_TARGET_DIR := $(value CI_ALL_TARGET_DIR)
export CI_ALL_TARGET_DIR
endif

ci-default-features:
	CARGO_TARGET_DIR="$${CI_DEFAULT_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/ci-default-features}" cargo fmt --all -- --check
	CARGO_TARGET_DIR="$${CI_DEFAULT_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/ci-default-features}" cargo clippy --locked --workspace --all-targets -- -D warnings
	CARGO_TARGET_DIR="$${CI_DEFAULT_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/ci-default-features}" cargo run --locked --package xtask -- test-suites default-workspace --locked --workspace --exclude fsl-analyze
	CARGO_TARGET_DIR="$${CI_DEFAULT_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/ci-default-features}" cargo test --locked -p fsl-analyze --lib
	CARGO_TARGET_DIR="$${CI_DEFAULT_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/ci-default-features}" cargo test --locked -p fsl-analyze --test it --test it_package --test it_oracle --test it_monitor_protocol --test qsl_3680_timed_windows --test it_refinement_cx1
	RUST_MIN_STACK=16777216 CARGO_TARGET_DIR="$${CI_DEFAULT_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/ci-default-features}" cargo test --locked -p fsl-analyze --test it_model_check
	RUST_MIN_STACK=16777216 CARGO_TARGET_DIR="$${CI_DEFAULT_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/ci-default-features}" cargo test --locked -p fsl-analyze --test it_state_graph
	RUST_MIN_STACK=16777216 CARGO_TARGET_DIR="$${CI_DEFAULT_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/ci-default-features}" cargo test --locked -p fsl-analyze --test it_timed
	RUST_MIN_STACK=16777216 CARGO_TARGET_DIR="$${CI_DEFAULT_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/ci-default-features}" cargo test --locked -p fsl-analyze --test it_zone
	RUST_MIN_STACK=16777216 CARGO_TARGET_DIR="$${CI_DEFAULT_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/ci-default-features}" cargo test --locked -p fsl-analyze --test it_protocol
	RUST_MIN_STACK=16777216 CARGO_TARGET_DIR="$${CI_DEFAULT_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/ci-default-features}" cargo test --locked -p fsl-analyze --test it_probabilistic --test it_probabilistic_product
	RUST_MIN_STACK=16777216 CARGO_TARGET_DIR="$${CI_DEFAULT_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/ci-default-features}" cargo test --locked -p fsl-analyze --test it_statistical
	RUST_MIN_STACK=16777216 CARGO_TARGET_DIR="$${CI_DEFAULT_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/ci-default-features}" cargo test --locked -p fsl-analyze --test it_hyper
	RUST_MIN_STACK=16777216 CARGO_TARGET_DIR="$${CI_DEFAULT_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/ci-default-features}" cargo test --locked -p fsl-analyze --test it_refinement
	CARGO_TARGET_DIR="$${CI_DEFAULT_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/ci-default-features}" cargo test --locked -p fsl-analyze --doc
	CARGO_TARGET_DIR="$${CI_DEFAULT_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/ci-default-features}" cargo clippy --locked -p fsl-semantics -p fsl-semantics-check --all-targets -- -D warnings
	CARGO_TARGET_DIR="$${CI_DEFAULT_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/ci-default-features}" cargo run --locked --package xtask -- test-suites default-fsl-semantics --locked -p fsl-semantics -p fsl-semantics-check
	CARGO_TARGET_DIR="$${CI_DEFAULT_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/ci-default-features}" cargo clippy --locked -p fsl-cst --all-targets -- -D warnings
	CARGO_TARGET_DIR="$${CI_DEFAULT_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/ci-default-features}" cargo run --locked --package xtask -- test-suites default-fsl-cst --locked -p fsl-cst
	CARGO_TARGET_DIR="$${CI_DEFAULT_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/ci-default-features}" cargo clippy --locked -p fsl-conformance --lib -- -D warnings
	CARGO_TARGET_DIR="$${CI_DEFAULT_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/ci-default-features}" cargo clippy --locked -p fsl-package --lib -- -D warnings
	CARGO_TARGET_DIR="$${CI_DEFAULT_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/ci-default-features}" cargo clippy --locked -p fsl-package-write --lib -- -D warnings
	CARGO_TARGET_DIR="$${CI_DEFAULT_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/ci-default-features}" cargo clippy --locked -p fsl-replay --lib -- -D warnings

# The repo's tests: the test lines of ci-default-features, without fmt and clippy.
test: export CARGO_TARGET_DIR := $(or $(value CI_DEFAULT_TARGET_DIR),$(or $(value CARGO_TARGET_DIR),target)/test)
test:
	cargo run --locked --package xtask -- test-suites default-workspace --locked --workspace --exclude fsl-analyze
	cargo test --locked -p fsl-analyze --lib
	cargo test --locked -p fsl-analyze --test it --test it_package --test it_oracle --test it_monitor_protocol --test qsl_3680_timed_windows --test it_refinement_cx1
	RUST_MIN_STACK=16777216 cargo test --locked -p fsl-analyze --test it_model_check --test it_state_graph --test it_timed --test it_zone --test it_protocol --test it_probabilistic --test it_probabilistic_product --test it_statistical --test it_hyper --test it_refinement
	cargo test --locked -p fsl-analyze --doc
	cargo run --locked --package xtask -- test-suites default-fsl-semantics --locked -p fsl-semantics -p fsl-semantics-check
	cargo run --locked --package xtask -- test-suites default-fsl-cst --locked -p fsl-cst

# One invocation per declaring crate prevents feature unification between
# selected packages. Only fsl-bench and xtask also declare binary targets.
# Default features stay enabled; `--no-deps` limits lint findings to the owner.
check-test-support-off-clippy:
	cargo clippy --locked -p fsl-analyze --lib --no-deps -j 4 -- -D warnings
	cargo clippy --locked -p fsl-bench --lib --bins --no-deps -j 4 -- -D warnings
	cargo clippy --locked -p fsl-certificate-mutation --lib --no-deps -j 4 -- -D warnings
	cargo clippy --locked -p fsl-command --lib --no-deps -j 4 -- -D warnings
	cargo clippy --locked -p fsl-conformance --lib --no-deps -j 4 -- -D warnings
	cargo clippy --locked -p fsl-cst --lib --no-deps -j 4 -- -D warnings
	cargo clippy --locked -p fsl-definitional-reference --lib --no-deps -j 4 -- -D warnings
	cargo clippy --locked -p fsl-engine-arms --lib --no-deps -j 4 -- -D warnings
	cargo clippy --locked -p fsl-engine-explicit --lib --no-deps -j 4 -- -D warnings
	cargo clippy --locked -p fsl-engine-kernel --lib --no-deps -j 4 -- -D warnings
	cargo clippy --locked -p fsl-engine-probabilistic --lib --no-deps -j 4 -- -D warnings
	cargo clippy --locked -p fsl-engine-protocol --lib --no-deps -j 4 -- -D warnings
	cargo clippy --locked -p fsl-engine-statistical --lib --no-deps -j 4 -- -D warnings
	cargo clippy --locked -p fsl-engine-zone --lib --no-deps -j 4 -- -D warnings
	cargo clippy --locked -p fsl-eval --lib --no-deps -j 4 -- -D warnings
	cargo clippy --locked -p fsl-eval-kernel --lib --no-deps -j 4 -- -D warnings
	cargo clippy --locked -p fsl-export --lib --no-deps -j 4 -- -D warnings
	cargo clippy --locked -p fsl-forms --lib --no-deps -j 4 -- -D warnings
	cargo clippy --locked -p fsl-jit --lib --no-deps -j 4 -- -D warnings
	cargo clippy --locked -p fsl-model-intake --lib --no-deps -j 4 -- -D warnings
	cargo clippy --locked -p fsl-package --lib --no-deps -j 4 -- -D warnings
	cargo clippy --locked -p fsl-package-base --lib --no-deps -j 4 -- -D warnings
	cargo clippy --locked -p fsl-package-read --lib --no-deps -j 4 -- -D warnings
	cargo clippy --locked -p fsl-package-write --lib --no-deps -j 4 -- -D warnings
	cargo clippy --locked -p fsl-qualification --lib --no-deps -j 4 -- -D warnings
	cargo clippy --locked -p fsl-replay --lib --no-deps -j 4 -- -D warnings
	cargo clippy --locked -p fsl-replay-base --lib --no-deps -j 4 -- -D warnings
	cargo clippy --locked -p fsl-replay-certificate-check --lib --no-deps -j 4 -- -D warnings
	cargo clippy --locked -p fsl-replay-clause --lib --no-deps -j 4 -- -D warnings
	cargo clippy --locked -p fsl-replay-engine --lib --no-deps -j 4 -- -D warnings
	cargo clippy --locked -p fsl-replay-outcome --lib --no-deps -j 4 -- -D warnings
	cargo clippy --locked -p fsl-replay-planner --lib --no-deps -j 4 -- -D warnings
	cargo clippy --locked -p fsl-replay-settle --lib --no-deps -j 4 -- -D warnings
	cargo clippy --locked -p fsl-replay-spine --lib --no-deps -j 4 -- -D warnings
	cargo clippy --locked -p fsl-semantics --lib --no-deps -j 4 -- -D warnings
	cargo clippy --locked -p fsl-semantics-check --lib --no-deps -j 4 -- -D warnings
	cargo clippy --locked -p fsl-semantics-library --lib --no-deps -j 4 -- -D warnings
	cargo clippy --locked -p fsl-semantics-model --lib --no-deps -j 4 -- -D warnings
	cargo clippy --locked -p xtask --lib --bins --no-deps -j 4 -- -D warnings

# NFR-144-AC-1: each crate that declares `test-support`, alone and with the
# feature off. `--lib --bins` leaves dev-dependencies out, so a crate that
# lists itself as one still builds without it. This is a compile check only.
check-test-support-off:
	cargo check --locked -p fsl-analyze --lib --bins
	cargo check --locked -p fsl-bench --lib --bins
	cargo check --locked -p fsl-command --lib --bins
	cargo check --locked -p fsl-conformance --lib --bins
	cargo check --locked -p fsl-certificate-mutation --lib --bins
	cargo check --locked -p fsl-cst --lib --bins
	cargo check --locked -p fsl-definitional-reference --lib --bins
	cargo check --locked -p fsl-engine-arms --lib --bins
	cargo check --locked -p fsl-engine-explicit --lib --bins
	cargo check --locked -p fsl-engine-kernel --lib --bins
	cargo check --locked -p fsl-engine-probabilistic --lib --bins
	cargo check --locked -p fsl-engine-protocol --lib --bins
	cargo check --locked -p fsl-engine-statistical --lib --bins
	cargo check --locked -p fsl-engine-zone --lib --bins
	cargo check --locked -p fsl-eval --lib --bins
	cargo check --locked -p fsl-eval-kernel --lib --bins
	cargo check --locked -p fsl-export --lib --bins
	cargo check --locked -p fsl-forms --lib --bins
	cargo check --locked -p fsl-jit --lib --bins
	cargo check --locked -p fsl-model-intake --lib --bins
	cargo check --locked -p fsl-package --lib --bins
	cargo check --locked -p fsl-package-read --lib --bins
	cargo check --locked -p fsl-package-write --lib --bins
	cargo check --locked -p fsl-package-base --lib --bins
	cargo check --locked -p fsl-qualification --lib --bins
	cargo check --locked -p fsl-replay --lib --bins
	cargo check --locked -p fsl-replay-base --lib --bins
	cargo check --locked -p fsl-replay-certificate-check --lib --bins
	cargo check --locked -p fsl-replay-clause --lib --bins
	cargo check --locked -p fsl-replay-engine --lib --bins
	cargo check --locked -p fsl-replay-outcome --lib --bins
	cargo check --locked -p fsl-replay-planner --lib --bins
	cargo check --locked -p fsl-replay-settle --lib --bins
	cargo check --locked -p fsl-replay-spine --lib --bins
	cargo check --locked -p fsl-semantics --lib --bins
	cargo check --locked -p fsl-semantics-check --lib --bins
	cargo check --locked -p fsl-semantics-library --lib --bins
	cargo check --locked -p fsl-semantics-model --lib --bins
	cargo check --locked -p fsl-semantics-value --lib --bins
	cargo check --locked -p xtask --lib --bins

# Each root feature in the build `ci-all-features` cannot show alone. Its
# `--all-targets` lets dev-dependencies turn `test-support` on for the library
# too, so the first line builds the library as a consumer does.
check-root-features:
	cargo check --locked -p filament-spec-language --lib --features population-fixtures
	cargo check --locked -p filament-spec-language --features checked-handoff --test it --test it_request --test it_handoff

ci-all-features:
	CARGO_TARGET_DIR="$${CI_ALL_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/ci-all-features}" cargo clippy --locked --workspace --all-targets --all-features -- -D warnings
	CARGO_TARGET_DIR="$${CI_ALL_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/ci-all-features}" cargo run --locked --package xtask -- test-suites all-features-workspace --locked --workspace --all-features --exclude fsl-analyze
	CARGO_TARGET_DIR="$${CI_ALL_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/ci-all-features}" cargo test --locked -p fsl-analyze --lib --all-features
	CARGO_TARGET_DIR="$${CI_ALL_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/ci-all-features}" cargo test --locked -p fsl-analyze --test it --test it_package --test it_oracle --test it_monitor_protocol --test qsl_3680_timed_windows --test it_refinement_cx1 --all-features
	RUST_MIN_STACK=16777216 CARGO_TARGET_DIR="$${CI_ALL_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/ci-all-features}" cargo test --locked -p fsl-analyze --test it_model_check --all-features
	RUST_MIN_STACK=16777216 CARGO_TARGET_DIR="$${CI_ALL_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/ci-all-features}" cargo test --locked -p fsl-analyze --test it_state_graph --all-features
	RUST_MIN_STACK=16777216 CARGO_TARGET_DIR="$${CI_ALL_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/ci-all-features}" cargo test --locked -p fsl-analyze --test it_timed --all-features
	RUST_MIN_STACK=16777216 CARGO_TARGET_DIR="$${CI_ALL_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/ci-all-features}" cargo test --locked -p fsl-analyze --test it_zone --all-features
	RUST_MIN_STACK=16777216 CARGO_TARGET_DIR="$${CI_ALL_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/ci-all-features}" cargo test --locked -p fsl-analyze --test it_protocol --all-features
	RUST_MIN_STACK=16777216 CARGO_TARGET_DIR="$${CI_ALL_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/ci-all-features}" cargo test --locked -p fsl-analyze --test it_probabilistic --test it_probabilistic_product --all-features
	RUST_MIN_STACK=16777216 CARGO_TARGET_DIR="$${CI_ALL_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/ci-all-features}" cargo test --locked -p fsl-analyze --test it_statistical --all-features
	RUST_MIN_STACK=16777216 CARGO_TARGET_DIR="$${CI_ALL_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/ci-all-features}" cargo test --locked -p fsl-analyze --test it_hyper --all-features
	RUST_MIN_STACK=16777216 CARGO_TARGET_DIR="$${CI_ALL_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/ci-all-features}" cargo test --locked -p fsl-analyze --test it_refinement --all-features
	CARGO_TARGET_DIR="$${CI_ALL_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/ci-all-features}" cargo test --locked -p fsl-analyze --doc --all-features

# Full-depth formatter identity checks are isolated by their exact test name
# from root IT and remain part of the aggregate gate in this named target.
# They run in the default lane's artifact directory with the same
# `--workspace` feature selection as `ci-default-features`, so the test
# executables that lane already built are reused. `--tests` selects the test
# targets implicitly, so a target whose required features are off (fsl-source's
# `it`) is skipped as in that lane; naming `--test it` would make it an error.
# Nothing is recompiled in a directory of its own. Each name must still select exactly one ignored test.
# Run the full-depth cases with three threads to shorten this lane's wall
# time. The bounded runner supplies the memory limit.
test-deep-format:
	@set -eu; \
	for test in \
		formatter_identity::deep_sum_source_generator_keeps_format_identity \
		formatter_identity::deep_else_if_source_generator_keeps_format_identity \
		formatter_identity::deep_let_source_generator_keeps_format_identity \
		formatter_identity::replay_large_source_generator_keeps_format_identity \
		formatter_identity::dependency_chain_and_order_variants_keep_format_identity; do \
		listing=$$(CARGO_TARGET_DIR="$${CI_DEFAULT_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/ci-default-features}" cargo test --locked --workspace --tests -- --ignored --exact "$$test" --list); \
		count=$$(printf '%s\n' "$$listing" | awk -v expected="$$test: test" '$$0 == expected { count++ } END { print count+0 }'); \
		if [ "$$count" -ne 1 ]; then \
			echo "test-deep-format: expected exactly one ignored test for $$test, found $$count" >&2; \
			exit 1; \
		fi; \
	done; \
	CARGO_TARGET_DIR="$${CI_DEFAULT_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/ci-default-features}" cargo test --locked --workspace --tests -- --ignored --exact --test-threads=3 \
		formatter_identity::deep_sum_source_generator_keeps_format_identity \
		formatter_identity::deep_else_if_source_generator_keeps_format_identity \
		formatter_identity::deep_let_source_generator_keeps_format_identity \
		formatter_identity::replay_large_source_generator_keeps_format_identity \
		formatter_identity::dependency_chain_and_order_variants_keep_format_identity

# The full-scale front-end, clean-clone and release measurements and the
# minimal-feature build run one at a time, so no other test competes with them.
# They run in the default lane's artifact directory, like test-deep-format.
# Each name must still select exactly one ignored test.
test-deep-measurements:
	@set -eu; \
	for test in \
		scale_and_runtime_measurements::parser_and_forms_per_declaration_time_stays_bounded_at_200k \
		scale_and_runtime_measurements::deep_input_generator_returns_outcomes_for_ten_thousand_inputs \
		clean_clone::tests::main_head_clean_clone_has_no_failed_steps_or_out_of_boundary_sources \
		release::tests::current_release_tag_has_no_failed_release_check_steps \
		the_native_build_requires_no_optional_feature; do \
		listing=$$(CARGO_TARGET_DIR="$${CI_DEFAULT_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/ci-default-features}" cargo test --locked --workspace --tests -- --ignored --exact "$$test" --list); \
		count=$$(printf '%s\n' "$$listing" | awk -v expected="$$test: test" '$$0 == expected { count++ } END { print count+0 }'); \
		if [ "$$count" -ne 1 ]; then \
			echo "test-deep-measurements: expected exactly one ignored test for $$test, found $$count" >&2; \
			exit 1; \
		fi; \
	done; \
	CARGO_TARGET_DIR="$${CI_DEFAULT_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/ci-default-features}" cargo test --locked --workspace --tests -- --ignored --exact --test-threads=1 --nocapture \
		scale_and_runtime_measurements::parser_and_forms_per_declaration_time_stays_bounded_at_200k \
		scale_and_runtime_measurements::deep_input_generator_returns_outcomes_for_ten_thousand_inputs \
		clean_clone::tests::main_head_clean_clone_has_no_failed_steps_or_out_of_boundary_sources \
		release::tests::current_release_tag_has_no_failed_release_check_steps \
		the_native_build_requires_no_optional_feature

# Large package-emission qualification; run only this exact test in its
# named lane so the 100,000-step families do not enter the default test run.
explicit-limit-qualification:
	cargo test --locked -j 4 --package fsl-package-write --lib -- --ignored --exact --test-threads=4 emit::tests::deep_bodies::explicit_limit::two_100000_step_families_measure_complete_wire_and_native_work

# The no-default-features checks: a from-clean build (its own target-dir, so
# it never reuses this build's cached artifacts) and the parse example.
#
# FR-042-AC-15/FR-050-AC-8: a `--lib`, `--no-default-features`
# check with only `checked-handoff` turned on demonstrates the acceptance
# itself -- the public writer builds with no dev-dependency in its closure --
# rather than resting on a claim in prose. `cargo check` (not `build`) is
# enough: the property under test is which dependencies the lib target
# resolves, not that its object code is produced.
# Preserve the caller's literal target root across the Make/shell boundary.
# An empty value retains Cargo's default target root.
ifneq ($(origin CARGO_TARGET_DIR),undefined)
override CARGO_TARGET_DIR := $(value CARGO_TARGET_DIR)
export CARGO_TARGET_DIR
endif

ci-clean-build:
	cargo build --locked --workspace --no-default-features --target-dir "$${CI_CLEAN_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/clean}"
	cargo check --locked -p filament-spec-language --lib --no-default-features --features checked-handoff --target-dir "$${CI_CLEAN_TARGET_DIR:-$${CARGO_TARGET_DIR:-target}/clean}"

# NFR-015: each no_std-capable crate builds with `std` off. A closure-tier row
# builds for the governed target (its sysroot has no `std`); a `std` path added
# outside `#[cfg(feature = "std")]` fails here. Own target dir, so no other
# lane's artifacts are reused (NFR-013).
build-no-std:
	rustup target add thumbv7em-none-eabi
	cargo build --locked -p fsl-foundation --no-default-features --target thumbv7em-none-eabi --target-dir "$${CARGO_TARGET_DIR:-target}/no-std"
	cargo clippy --locked -p fsl-foundation --no-default-features --target thumbv7em-none-eabi --target-dir "$${CARGO_TARGET_DIR:-target}/no-std" -- -D warnings
	cargo test --locked -p fsl-foundation --no-default-features --target-dir "$${CARGO_TARGET_DIR:-target}/no-std"
	cargo check --locked -p fsl-package --no-default-features --target-dir "$${CARGO_TARGET_DIR:-target}/no-std"
	cargo clippy --locked -p fsl-package --no-default-features --target-dir "$${CARGO_TARGET_DIR:-target}/no-std" -- -D warnings
	cargo test --locked -p fsl-package --no-default-features --target-dir "$${CARGO_TARGET_DIR:-target}/no-std"

# PLAT-856: `rustdoc::broken_intra_doc_links` and `missing_docs` are only
# enforced fully under a real `cargo doc` build -- clippy never runs
# rustdoc, so a doc build is its own gate, not a byproduct of ci-all-features.
ci-docs:
	RUSTDOCFLAGS="-D warnings" cargo doc --locked --workspace --no-deps --all-features

# The deep-input fuzz target (FR-356-AC-7, TC-903) over the S1 parser and
# the S3 checker: 10,000 generated sources nested 1 to 100,000 levels deep.
# Depths are spread over orders of magnitude (`fsl_bench::deep_input`).
# It resolves against the root `Cargo.lock`, copied in (fuzz/Cargo.lock is
# gitignored), and builds on the caller's active toolchain (selected by
# `rust-toolchain.toml`), with no sanitizer:
# FSL's crates forbid `unsafe`, so the run checks panics, aborts
# and stack overflows. Needs `cargo install cargo-fuzz`. Not part of `ci:`.
FUZZ_RUNS ?= 10000
FUZZ_SECONDS ?= 60
.PHONY: fuzz-parse_bytes fuzz-format_idempotent fuzz-certificate_check

fuzz-certificate_check:
	cp Cargo.lock fuzz/Cargo.lock
	cd fuzz && cargo fuzz run -j 4 -s none --target-dir "$${CARGO_TARGET_DIR:-target}" certificate_check -- -max_total_time=$(FUZZ_SECONDS) -max_len=64

fuzz-parse_bytes:
	cp Cargo.lock fuzz/Cargo.lock
	cd fuzz && cargo fuzz run -j 4 -s none --target-dir "$${CARGO_TARGET_DIR:-target}" parse_bytes -- -max_total_time=$(FUZZ_SECONDS) -max_len=65536

fuzz-format_idempotent:
	cp Cargo.lock fuzz/Cargo.lock
	cd fuzz && cargo fuzz run -j 4 -s none --target-dir "$${CARGO_TARGET_DIR:-target}" format_idempotent -- -max_total_time=$(FUZZ_SECONDS) -max_len=65536


# Kani proofs, one `cargo kani` run per workspace crate whose sources hold a
# `#[kani::proof]` harness; the crates are discovered, so a new harness or crate
# needs no edit here. A full run of the 30 harnesses (fsl-eval 5,
# fsl-replay 24) took 33 minutes on titan (2018 s wall).
# Outside `ci` and `CI_CHECKS`, like `fuzz-deep-input`: run it by hand or from a
# scheduled job. It fails when a harness fails, when `cargo kani` is not
# installed, and when a discovered crate runs no harness.
proofs:
	@cargo run --locked --package xtask -- proofs

# Type-check the proof harnesses without generating solver input.
.PHONY: proofs-compile-fsl-eval proofs-compile-fsl-replay-certificate-check
proofs-compile-fsl-eval:
	@cargo kani -p fsl-eval --lib -Z unstable-options --no-codegen --output-format terse -j 4

proofs-compile-fsl-replay-certificate-check:
	@cargo kani -p fsl-replay-certificate-check --lib -Z unstable-options --no-codegen --output-format terse -j 4

fuzz-deep-input:
	cp Cargo.lock fuzz/Cargo.lock
	cd fuzz && cargo fuzz run -s none deep_input -- -runs=$(FUZZ_RUNS) -max_len=64

.PHONY: fuzz-package_read
fuzz-package_read:
	cp Cargo.lock fuzz/Cargo.lock
	cd fuzz && cargo fuzz run -s none package_read -- -max_total_time=$(FUZZ_SECONDS)

fuzz-snapshot_json:
	cp Cargo.lock fuzz/Cargo.lock
	cd fuzz && cargo fuzz run -s none snapshot_json -- -runs=$(FUZZ_RUNS)

fuzz-grammar_generated:
	cp Cargo.lock fuzz/Cargo.lock
	cd fuzz && cargo fuzz run -s none grammar_generated -- -runs=$(FUZZ_RUNS)

fuzz-typed_expression:
	cp Cargo.lock fuzz/Cargo.lock
	cd fuzz && cargo fuzz run -s none typed_expression -- -runs=$(FUZZ_RUNS)

fuzz-eval_checked:
	cp Cargo.lock fuzz/Cargo.lock
	cd fuzz && cargo fuzz run -s none eval_checked -- -runs=$(FUZZ_RUNS)

.PHONY: fuzz-jit_differential
fuzz-jit_differential:
	cp Cargo.lock fuzz/Cargo.lock
	cd fuzz && cargo fuzz run -j 4 -s none --target-dir "$${CARGO_TARGET_DIR:-target}" jit_differential corpus/jit_differential -- -runs=8 -seed=1958

.PHONY: fuzz-request_intake
fuzz-request_intake:
	cp Cargo.lock fuzz/Cargo.lock
	cd fuzz && cargo fuzz run -j 4 -s none --target-dir "$${CARGO_TARGET_DIR:-target}" request_intake -- -max_total_time=$(FUZZ_SECONDS)

.PHONY: fuzz-protocol_source
fuzz-protocol_source:
	cp Cargo.lock fuzz/Cargo.lock
	cd fuzz && cargo fuzz run -j 4 -s none --target-dir "$${CARGO_TARGET_DIR:-target}" protocol_source -- -max_total_time=$(FUZZ_SECONDS)

# Each aggregate prerequisite depends on validation, rather than racing it as
# a sibling under -j (or continuing past it under -k). Standalone lane commands
# retain their existing behavior; this ordering belongs to the aggregate gate.
CI_CHECKS := conformance check-no-committed-binaries ci-default-features ci-all-features check-test-support-off check-test-support-off-clippy check-root-features test-deep-format test-deep-measurements ci-clean-build seam-probe arch-lint-guards checked-input canonical-types refinement-versioning facade-tests refinement-layering cargo-deny-bans ci-docs build-no-std examples-check termination-scaling parser-nesting-probes string-edge-install
CI_TARGETS := $(CI_CHECKS)
# The public aggregate validates the native documents before the xtask wrapper
# runs the focused conformance lanes.
# Incremental compilation metadata is a multi-gigabyte part of this workspace's
# local CI target tree, while the gate runs complete, fingerprinted checks
# rather than edit/compile cycles. Disable that metadata and dev/test debug
# symbols for the entire aggregate, including the xtask wrapper and its child
# Cargo commands; Cargo still reuses complete artifacts when inputs are
# unchanged. `debug = 0` leaves debug assertions enabled.
ci: export CARGO_INCREMENTAL := 0
ci: export CARGO_PROFILE_DEV_DEBUG := 0
ci: export CARGO_PROFILE_TEST_DEBUG := 0
ci: export CARGO_PROFILE_DEV_DEBUG_ASSERTIONS := true
ci: export CARGO_PROFILE_TEST_DEBUG_ASSERTIONS := true
# NFR-002-AC-2: pin-check (the FR-760-AC-3 check) runs in the recipe, after
# validation, so no Cargo process starts while a selected document is invalid;
# as a sibling prerequisite it would race validation under -j and -k.
# FR-563: parity is a prerequisite with its own validation edge, so it runs
# after validation and before this recipe.
ci: check-spec-validation parity
	@cargo run --locked --package xtask -- pin-check
	@$(CONFORMANCE_XTASK) ci

# FR-760-AC-3: Cargo manifests are the pin check's source of truth.
.PHONY: pin-check
pin-check:
	@cargo run --locked --package xtask -- pin-check

.PHONY: ci-internal
ci-internal: $(CI_TARGETS)

# FSpec inputs come from the pinned published package dependency.
CONFORMANCE_XTASK = cargo run --locked --package xtask --

conformance:
	@$(CONFORMANCE_XTASK) conformance

# FR-563: compare the linked JIT backend with the interpreter over the pinned
# complete-V1 corpus and FR-295's default generated units.
.PHONY: parity
parity: check-spec-validation
	@$(CONFORMANCE_XTASK) parity

# FR-912: compare the pinned consumer-fact inventory with live public-API tests.
.PHONY: facade-tests
facade-tests:
	cargo run --locked --package xtask -- facade-tests

# FR-765 (QSL-2101): the filament-examples gate over this checkout. Runs the
# sibling filament-driver's examples gate (driver FR-021) with every language
# package of its `fsl` build patched to this checkout's crates, then the
# negative check that a verdict this checkout no longer gives fails the target
# (`xtask/tests/examples_check.rs`). Hosted CI stays manual; this is local.
# A missing driver or examples checkout is an error, never a skip.
# The ignored acceptance tests that read the examples checkout also run here by
# exact name; FSL_RUN_INPUTS_FIXTURES is its authoritative run-inputs directory.
FSL_DRIVER_DIR ?= $(SIBLINGS)/filament-driver
FSL_EXAMPLES_DIR ?= $(SIBLINGS)/filament-examples
export FSL_DRIVER_DIR FSL_EXAMPLES_DIR
EXAMPLES_XTASK ?= cargo run --locked --package xtask --
EXAMPLES_CHECK_TESTS ?= cargo test --locked --package xtask --test examples_check
# The ignored acceptance tests run as their own target; a test of the gate alone
# empties this variable.
EXAMPLES_ACCEPTANCE_RUN ?= $(MAKE) --no-print-directory examples-acceptance
.PHONY: examples-check
examples-check:
	@$(EXAMPLES_XTASK) examples-check
	$(EXAMPLES_CHECK_TESTS)
	$(EXAMPLES_ACCEPTANCE_RUN)

.PHONY: examples-acceptance
examples-acceptance:
	FSL_RUN_INPUTS_FIXTURES="$(FSL_EXAMPLES_DIR)/examples/run-inputs" cargo test --locked -j 4 --package fsl-command --test it --features test-support -- --ignored --exact --test-threads=4 cli_contract::run::canonical_run_acceptance_values_from_authoritative_examples
	FSL_RUN_INPUTS_FIXTURES="$(FSL_EXAMPLES_DIR)/examples/run-inputs" cargo test --locked -j 4 --package fsl-command --test it --features test-support -- --ignored --exact --test-threads=4 cli_contract::run::canonical_run_acceptance_plans_retain_dispositions_and_severity
	cargo test --locked -j 4 --package fsl-command --test it --features test-support -- --ignored --exact --test-threads=4 cli_contract::analyze::rover_staged_vote_probability_missed_reports_not_markov
	cargo test --locked -j 4 --package fsl-command --test it_run --features test-support -- --ignored --exact --test-threads=4 temporal_capture_run::the_canonical_false_guard_capture_example_is_inactive

# Timing probe: wall time of the termination check over 5k to 40k self-recursive
# members; asserts only the refusal count, so it runs by exact name in the benchmark profile.
.PHONY: termination-scaling
termination-scaling:
	cargo test --locked --profile benchmark -j 4 --package fsl-semantics-check --lib -- --test-threads=4 --ignored --exact --nocapture check::termination::scaling::termination_scaling_over_self_recursive_members

# Parser nesting probes: the longest chain of each shape the default ceilings
# admit, and wall-clock parse time of long chains (benchmark profile).
.PHONY: parser-nesting-probes
parser-nesting-probes:
	cargo test --locked --package fsl-cst --test it -- --ignored --exact --nocapture nesting_levels::probe_longest_chains_at_default_ceilings
	cargo test --locked --profile benchmark -j 4 --package fsl-cst --test it -- --test-threads=4 --ignored --exact --nocapture nesting_levels::probe_chain_parse_time

# FR-064-AC-10: installs fsl-string-edge from its private Git source over the
# network and runs it from outside FSL; needs network and private Git access.
# `string-edge` above only runs the source scanner.
.PHONY: string-edge-install
string-edge-install:
	cargo test --locked --package fsl-string-edge --test it -- --ignored --exact consumer::the_documented_git_install_and_library_dependency_work_outside_fsl

# FR-059/FR-060 (ADR-011 §7.1 T-12, #215): architecture-conformance
# checks over the FSL/IR/RT/CG ecosystem.
#
# `arch-lint-direction` (FR-059, FB-05/FB-11) needs real local checkouts of
# the three backend repositories; point IR_CLONE/RT_CLONE/CG_CLONE at them.
# It is not part of `ci:` for that reason.
#
# FR-060 T12-B/T12-C: `NodeKey`'s and `EffectiveId`'s mints outside
# `check`/`model` (ADR-013 OBS-018 and FB-13) are a named, shrinking debt
# list, reported as debt, not failures.
# `arch-lint-api-surface`'s T12-A rule is CG-side (#249 review, HIGH-2/
# MEDIUM-4): it scans CG_CLONE for calls into the `fsl-replay` facade crate.
# Without CG_CLONE, T12-A reports NOT EVALUATED, T12-B, T12-C and T12-D still
# run and report, and the target exits 2 (usage) for the missing input.
# `arch-lint-api-surface-fsl` passes `--fsl-only`, which skips T12-A, so the
# FSL-tree rules gate `ci:` without CG_CLONE.
#
# `arch-lint` runs the checks that need only this repository:
# api-surface-fsl, qualified-core and trusted-base.
# Run arch-lint-layering separately to inventory strict policy violations.
IR_CLONE ?=
RT_CLONE ?=
CG_CLONE ?=

.PHONY: arch-lint-layering arch-lint-direction arch-lint-api-surface arch-lint-api-surface-fsl arch-lint arch-lint-qualified-core arch-lint-trusted-base arch-lint-crate-split

arch-lint-layering:
	cargo run --jobs 4 --locked -p arch-lint -- layering --fsl .

arch-lint-direction:
	cargo run --locked -p arch-lint -- direction \
		--fsl . --ir $(IR_CLONE) --rt $(RT_CLONE) --cg $(CG_CLONE)

arch-lint-api-surface:
	cargo run --locked -p arch-lint -- api-surface --fsl . $(if $(CG_CLONE),--cg $(CG_CLONE))

# The API-surface rules over FSL's own tree only (T12-B to T12-E and
# FR-100-AC-8), with T12-A, which scans CG_CLONE, skipped. Needs only this
# repository, so it is part of `ci:`.
arch-lint-api-surface-fsl:
	cargo run --locked -p arch-lint -- api-surface --fsl . --fsl-only

# FR-284 (ADR-029 CB-2, CB-3): no FSL core crate depends on a crate above
# the core, a CG or RT crate, or a frontend crate, and no core crate's
# shipped source reads ambient input or writes to the process. FR-1051-AC-18
# also keeps the definitional reference independent of fsl-eval. Needs only
# this repository and passes on it, so it is part of `ci:`.
arch-lint-qualified-core:
	cargo run --locked -p arch-lint -- qualified-core --fsl .

# FR-1051: each certificate checker names only its trusted base, shares no
# other function with the producer and takes no producer-built value; every
# sharing that stands is an entry of the check's data under an FR-1051 row.
# Needs only this repository, so it is part of `ci:`.
arch-lint-trusted-base:
	cargo run --locked -p arch-lint -- trusted-base --fsl .

# QSL-4435: choose a static split plan with CRATE_SPLIT_PLAN. Each plan owns
# its source root, ratchets and optional facade snapshot/inventories.
CRATE_SPLIT_PLAN ?= spec/architecture/replay-split.toml
.PHONY: arch-lint-crate-split
arch-lint-crate-split:
	cargo run --locked -p arch-lint -- crate-split $(CRATE_SPLIT_PLAN) --fsl .

# The guards command never runs the independent-library compile. Keep that
# compile as a separately named prerequisite so CI retains FR-059-AC-22.
# Backend repository roots are optional on local FSL CI; the FSL-only checks
# and the changed-file base scan always run.
ARCH_LINT_BASE ?= origin/main
ARCH_LINT_JOBS ?= 4
.PHONY: arch-lint-guards arch-lint-guards-slow arch-lint-default-feature-lib
arch-lint-default-feature-lib:
	cargo run --locked -p arch-lint -- default-feature-lib --fsl . -j $(ARCH_LINT_JOBS)

arch-lint-guards: arch-lint-default-feature-lib
	cargo run --locked -p arch-lint -- guards --rules all --fsl . --base $(ARCH_LINT_BASE)

arch-lint-guards-slow:
	cargo run --locked -p arch-lint -- guards-slow --rules all --fsl . --base $(ARCH_LINT_BASE)


# Inventory unclassified recursion and stale exceptions against FR-356.
.PHONY: recursion-scan
recursion-scan:
	cargo run --jobs 4 --locked -p arch-lint -- recursion-scan --fsl .

# Runs the checks that need only this repository.
# `arch-lint-direction` needs IR_CLONE/RT_CLONE/CG_CLONE, and
# `arch-lint-api-surface` needs CG_CLONE (see above); each runs separately.
arch-lint: arch-lint-api-surface-fsl arch-lint-qualified-core arch-lint-trusted-base


# The committed performance benchmarks (`fsl-bench/`), one
# criterion bench per axis group, each runnable by name. `make bench` runs all
# fourteen; `make bench-probe` prints the counts, refusal boundaries and one-shot
# large-input timings (with peak RSS) the criterion benches do not record.
# Compare a candidate with current main in one interleaved session; see
# `fsl-bench/BENCHMARKING.md` for the live-run method. No stored baseline is used.
# Pass criterion options through BENCH_ARGS, e.g. `BENCH_ARGS='--noplot'`.
# Not part of `ci:`
# -- timing is not a pass/fail gate.
BENCH_ARGS ?=
BENCH_AXES := parser checker cst model evaluator evaluator_kernel text_cluster mc frame_candidates reach key en4 package performance_cases
BENCH_GENERIC_AXES := $(filter-out evaluator_kernel package performance_cases,$(BENCH_AXES))
BENCH_PACKAGE_FILTER := $(filter package/emit package/read replay/request,$(BENCH_ARGS))
BENCH_PACKAGE_A_BENCH_TARGET ?= target/package-a-bench
BENCH_PACKAGE_B_BENCH_TARGET ?= target/package-b-bench
BENCH_PACKAGE_A_PROBE_TARGET ?= target/package-a-probe
BENCH_PACKAGE_B_PROBE_TARGET ?= target/package-b-probe
BENCH_PACKAGE_A_RESULTS ?= target/package-a-results.json
BENCH_PACKAGE_B_RESULTS ?= target/package-b-results.json
BENCH_EXAMPLES_ROOT ?=
ifeq ($(strip $(BENCH_PACKAGE_FILTER)),)
BENCH_PACKAGE_REPORT := report
else
BENCH_PACKAGE_REPORT := report-axis $(BENCH_PACKAGE_FILTER)
endif

.PHONY: bench bench-probe bench-package-ab $(addprefix bench-,$(BENCH_AXES))

bench: $(addprefix bench-,$(BENCH_AXES))

$(addprefix bench-,$(BENCH_GENERIC_AXES)): bench-%:
	cargo bench --locked --profile benchmark -j 4 -p fsl-bench --bench $* -- $(BENCH_ARGS)

bench-package:
	cargo run --locked -p fsl-bench --bin fsl-bench-package-report -- start
	cargo bench --locked --profile benchmark -j 4 -p fsl-bench --bench package -- $(BENCH_ARGS)
	cargo run --locked --profile benchmark -j 4 -p fsl-bench --features counters --bin fsl-bench-probe -- package replay/request 1
	cargo run --locked --profile benchmark -j 4 -p fsl-bench --features counters --bin fsl-bench-probe -- package replay/request 10
	cargo run --locked --profile benchmark -j 4 -p fsl-bench --features counters --bin fsl-bench-probe -- package replay/request 100
	cargo run --locked -p fsl-bench --bin fsl-bench-package-report -- $(BENCH_PACKAGE_REPORT)

bench-performance_cases:
	FSL_BENCH_EXAMPLES_ROOT="$(BENCH_EXAMPLES_ROOT)" cargo bench --locked --profile benchmark -j 4 -p fsl-bench --bench performance_cases -- $(BENCH_ARGS)

bench-package-ab:
	cargo run --locked -j 4 -p fsl-bench --bin fsl-bench-package-report -- start
	cargo run --locked -j 4 -p fsl-bench --bin fsl-bench-package-report -- run-ab "$(BENCH_PACKAGE_A_BENCH_TARGET)" "$(BENCH_PACKAGE_B_BENCH_TARGET)" "$(BENCH_PACKAGE_A_PROBE_TARGET)" "$(BENCH_PACKAGE_B_PROBE_TARGET)" "$(BENCH_PACKAGE_A_RESULTS)" "$(BENCH_PACKAGE_B_RESULTS)"

bench-evaluator_kernel:
	cargo run --locked -p fsl-bench --bin fsl-bench-kernel-report -- start
	cargo bench --locked --profile benchmark -j 4 -p fsl-bench --bench evaluator_kernel -- $(BENCH_ARGS)
	cargo run --locked -p fsl-bench --bin fsl-bench-kernel-report -- report -- $(BENCH_ARGS)

# One process per `check`/`eval` size: peak RSS is process-wide.
BENCH_PROBE := cargo run --locked --profile benchmark -j 4 -q -p fsl-bench --bin fsl-bench-probe --
bench-probe:
	$(BENCH_PROBE) parse
	$(BENCH_PROBE) cst
	for n in 2000 8000 50000 200000; do $(BENCH_PROBE) parse-volume $$n || exit 1; done
	for n in 250 1000 2000 4000 8000; do $(BENCH_PROBE) check chain $$n || exit 1; done
	for n in 1000 5000; do $(BENCH_PROBE) check independent $$n || exit 1; done
	for n in 3 4 5 6 7 8 9 10 11 12; do $(BENCH_PROBE) check text-cluster $$n || exit 1; done
	for b in 1 64 256; do $(BENCH_PROBE) check deep-wide $$b || exit 1; done
	for n in 1 1000; do $(BENCH_PROBE) eval $$n || exit 1; done
	$(BENCH_PROBE) model 4000 4 100
	for s in "2 2" "3 3" "4 4" "5 4"; do $(BENCH_PROBE) mc state_graph $$s || exit 1; done
	for s in "3 3" "4 4" "5 4"; do $(BENCH_PROBE) mc state_graph_symmetric $$s || exit 1; done
	for a in safety deadlock liveness; do for s in "2 2" "3 3" "4 4"; do $(BENCH_PROBE) mc $$a $$s || exit 1; done; done
	for s in "2 1" "3 3" "4 5"; do $(BENCH_PROBE) mc frame_candidates $$s || exit 1; done
	for n in 1 50 400; do $(BENCH_PROBE) mc observation $$n || exit 1; done
	for a in reach_1 reach_2 reach_4 reach_all; do for b in 2 4 6; do $(BENCH_PROBE) mc $$a $$b || exit 1; done; done
	for s in "1 1" "50 4" "500 8"; do $(BENCH_PROBE) mc encode $$s || exit 1; done
	for e in 400 120 48; do $(BENCH_PROBE) mc sample $$e || exit 1; done
	$(BENCH_PROBE) mc-marginal state_graph 3 3 -- 5 4
	$(BENCH_PROBE) mc-marginal safety 3 3 -- 4 4

# =============================================================================
# Documentation figures
# =============================================================================
# docs/images/figures.json defines the figures; `ixd build` (agent-ix/ix-diagrams) renders them.
# Install it with: cargo install --git https://github.com/agent-ix/ix-diagrams ix-diagrams

IXD ?= ixd

.PHONY: figures
figures:
	$(IXD) build docs/images/figures.json --out docs/images

.PHONY: figures-check
figures-check:
	$(IXD) build docs/images/figures.json --out docs/images --check

# Manual mutation run (QSL-2120), not part of CI_CHECKS. -p chooses the
# mutated packages and matches test_package in .cargo/mutants.toml, whose
# tests run for every mutant (slow by design); --jobserver-tasks caps the jobserver
# that cargo-mutants hands to Cargo, which otherwise ignores -j 4.
.PHONY: mutants
mutants:
	cargo mutants --config .cargo/mutants.toml -p fsl-eval -p fsl-semantics-check -p fsl-cst -j 1 --jobserver-tasks 4

.PHONY: fuzz-temporal_trace
fuzz-temporal_trace:
	cp Cargo.lock fuzz/Cargo.lock
	cd fuzz && cargo fuzz run -j 4 -s none --target-dir "$${CARGO_TARGET_DIR:-target}" temporal_trace -- -max_total_time=60 -max_len=34
