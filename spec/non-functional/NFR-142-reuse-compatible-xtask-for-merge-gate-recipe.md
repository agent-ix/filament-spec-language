---
id: NFR-142
org: agent-ix
title: "Reuse a compatible xtask from a stable tool checkout"
type: NFR
quality_attribute: performance_efficiency
relationships: []
---
# NFR-142: Reuse a compatible xtask from a stable tool checkout

## Statement

When the merge-gate recipe uses a prebuilt `xtask`, the command SHALL require
an explicit PR workspace and refuse reuse if the tool checkout's Git tree
differs from the PR Git tree in any xtask recipe source or Cargo build input.
The command SHALL fetch `origin/main` in the PR workspace and accept a PR head
behind that fetched main only when the PR's recipe-relevant path set has no
overlap with main's changes since their merge-base. Otherwise, it SHALL require
the PR workspace to merge current `origin/main` before emitting a recipe.
For every non-spec PR recipe, the command SHALL include the repository's
formatting, string-edge and canonical-type checks.

## Scope

This requirement covers merge-gate recipe invocations that reuse a prebuilt
executable built in a clean checkout. Cargo's existing freshness checks decide
whether that executable needs rebuilding. A tooling PR may build and run the
executable from its own clean PR checkout. For the rolling check on `main`, the
PR head is `main`, so the check continues to evaluate the current main tree.

## Rationale

Running `cargo run` in each PR checkout can repeatedly compile the xtask
dependency graph before its runtime base check. Building from a stable checkout
lets Cargo reuse its existing build. Requiring non-overlapping recipe-relevant
paths allows unrelated PRs to proceed while `main` advances, without allowing
changes to the package, tests, or recipe inputs that the selected gate uses.

Path non-overlap is a textual compatibility check; it cannot prove semantic
compatibility between independent changes. The rolling merge-gate check on the
current `main` head covers this limitation by evaluating the integrated tree.

## Measurement and Evaluation

| Metric | Target | Threshold | Method |
| --- | --- | --- | --- |
| Accepted recipes from checkouts with differing xtask build inputs | 0 | 0 | unit-testing |
| Accepted invocations from a separate tool checkout with compatible recipe inputs | 1 | 1 | unit-testing |
| Accepted behind-main PRs with disjoint recipe-relevant paths | 1 | 1 | unit-testing |
| Accepted behind-main PRs with overlapping or unconditional paths | 0 | 0 | unit-testing |

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| NFR-142-AC-1 | The command requires `--workspace <path>` and interprets every changed path relative to that PR workspace. | unit-testing |
| NFR-142-AC-2 | The command uses Git changed-path data to refuse reuse when `Cargo.toml`, `Cargo.lock`, `.cargo`, `rust-toolchain.toml`, `xtask/Cargo.toml`, `xtask/build.rs`, or `xtask/src/**` differ between the clean tool checkout and the selected PR head; it refuses when relevant build paths in either checkout have uncommitted changes. | unit-testing |
| NFR-142-AC-3 | With a separate tool checkout, the command fetches `origin/main` in both checkouts, verifies the tool checkout `HEAD` is an ancestor of its fetched `origin/main`, and verifies the PR checkout's merge-base with fetched `origin/main` exists. It accepts a behind-main PR only when its recipe-relevant paths do not overlap main's changed paths since that merge-base. If either fetch, tool ancestry, merge-base, or overlap check fails, the command emits no recipe. | unit-testing |
| NFR-142-AC-4 | When the selected PR workspace is the same checkout from which the executable was built, the command checks that workspace's relevant build paths are clean, fetches `origin/main`, and skips the separate-tool history and tree comparison. It requires merging current `origin/main` when recipe-relevant paths overlap. | unit-testing |
| NFR-142-AC-5 | The PR recipe-relevant path set contains paths reported by Git for PR changes, every package footprint selected by the recipe, and the exact source paths of selected integration-test modules. The command compares this set with main's changed paths using exact and directory-prefix overlap. Any main change within a selected package footprint is overlap, including a sibling file. Changes to `Cargo.toml`, `Cargo.lock`, `.cargo/**`, `rust-toolchain.toml`, or `xtask/**` on either side are unconditional overlap. | unit-testing |
| NFR-142-AC-6 | Before deciding, the command prints the PR-head, fetched-main, and merge-base commit SHAs. It reports deterministic overlapping paths and an explicit accept or merge-required verdict. | unit-testing |
| NFR-142-AC-7 | Documentation states that textual path non-overlap cannot establish semantic compatibility and that the rolling merge-gate check on current `main` covers this limitation. | review |
| NFR-142-AC-8 | A fresh repository checkout provides `cargo xtask merge-gate-recipe` through its tracked Cargo alias. | unit-testing |
| NFR-142-AC-9 | When `--preflight` validates recipe selectors, the command invokes `cargo test --no-run --message-format=json` at most once for each selected package, resolves each selector to its test executable, and checks that selector by listing both ordinary and ignored tests from the executable. For every selector that passes preflight, the recipe lines printed to stdout remain identical to a non-preflight invocation for the same paths; existing no-match notes and refusals remain unchanged. | unit-testing |
| NFR-142-AC-10 | Every non-spec PR recipe includes `cargo fmt --all -- --check`, `cargo run --locked -p arch-lint -- string-edge --fsl .` and `cargo run --locked -p arch-lint -- canonical-types --fsl .`; the spec-only recipe remains `NO CARGO`. | unit-testing |
| NFR-142-AC-11 | With `--run --owner <owner> --ticket <ticket> --class <class>`, the driver submits each recipe command through its own `ix-build run` lease, with at most `--jobs N` concurrent submissions (default 8), further bounded by the host per-owner queue limit, and reports results in recipe order. Executed Cargo commands use four build jobs; test binaries use four threads unless the recipe requires fewer. Printing remains the default; execution runs the full recipe unless `--affected` is explicit, including for must-fix work. | unit-testing |
| NFR-142-AC-12 | With `--affected`, the driver selects package commands from the verified PR diff using the transitive reverse workspace dependency graph and packages sharing trace criteria with changed Rust files, including criteria removed from the base version. Commands outside that closure are printed with a skip reason. Workspace checks remain selected. Build-input changes, root shared test files, unavailable or malformed selection data, and empty affected sets conservatively retain every command with a reason. With no explicit paths, affected mode obtains paths from Git's PR diff. | unit-testing |
| NFR-142-AC-13 | The execution driver persists completed command results and logs in the worktree's Git directory for the exact PR head SHA. A rerun submits incomplete or unsuccessful commands in recipe order and reuses successful results only when the SHA, command and log still match. Completion of later concurrent commands survives interruption of an earlier command. Atomic state replacement and an exclusive run lock prevent partial state and concurrent writers. Malformed state fails closed. A head change during execution invalidates the run and its cached results. | unit-testing |
| NFR-142-AC-14 | With `--affected --requirement-tests`, the driver uses `quire trace --scope <workspace> --file <changed-rust-file> --format json` at PR head to collect criterion IDs from `.claims.implements` and `.claims.verifies`, and includes IDs found in the merge-base version of each changed Rust file so removed criteria remain selected. It queries each ID exactly with `quire trace --scope <workspace> --id <criterion> --format json`, then selects test symbols from `.claims.verifies` and narrows matching Cargo test targets to those symbols while retaining compile and workspace checks. The option requires `--affected`; default and ordinary affected recipes are unchanged. Missing, malformed, or incomplete trace data conservatively retains all recipe commands with a reason. | unit-testing |

## Verification

Focused tests cover explicit workspace selection, matching and differing Git
trees, uncommitted build inputs, fetch and ancestry refusals, same-checkout
tooling-PR behavior, a behind-main disjoint PR, direct path overlap, package
footprint overlap, exact selected integration-test modules, unconditional
manifest/lock/xtask overlap, and deterministic SHA/path/verdict output. The
documented workflow runs Cargo in the stable tool checkout before invoking its
executable.
