# Merge gate recipe

For ordinary PRs, use a clean tool checkout on `origin/main` history, separate
from the per-PR checkout. It can lag unrelated `origin/main` commits. Run
Cargo there before invoking the recipe executable:

```text
CARGO_INCREMENTAL=0 cargo build --locked -p xtask
```

Cargo's normal freshness checks reuse the existing build and rebuild only when
the tool checkout's inputs require it. The tool checkout may lag unrelated
`origin/main` changes; it must be on the current main history. Invoke its
executable and explicitly select the PR checkout. Pass changed paths relative
to the selected workspace root:

```text
cargo xtask merge-gate-recipe --workspace /path/to/pr-worktree --preflight <changed-path>...
```

The same explicit workspace selection is required when calling from elsewhere:

```text
/path/to/tool-checkout/target/debug/xtask merge-gate-recipe --workspace /path/to/pr-worktree --preflight <changed-path>...
```

The command requires a clean tool checkout and clean relevant source paths in
the selected PR checkout. It fetches current `origin/main` in both checkouts
and requires the tool checkout `HEAD` to be an ancestor of its fetched main.
The PR checkout may lag `origin/main` when its changed paths, the package
footprints selected by the recipe, and the exact selected integration-test
module files do not overlap main's changed paths since their merge-base. A
change to `Cargo.toml`, `Cargo.lock`, `.cargo/**`, `rust-toolchain.toml`, or
`xtask/**` on either side always requires merging main. For a selected package,
any main change within that package footprint counts as overlap, including a
sibling file. The recipe prints the PR-head, fetched-main, and merge-base SHAs,
the sorted overlapping paths, and an accept or merge-required verdict. It uses
Git's changed-path output to refuse reuse when xtask recipe sources or Cargo
build inputs differ between the tool checkout and PR head. If those inputs
differ, update the tool checkout to a revision containing those changes and
build there before retrying.

Path non-overlap checks textual paths and cannot prove semantic compatibility
between independent changes. The rolling merge-gate check on the current main
head covers this limitation by evaluating the integrated tree.

For a tooling PR that changes xtask recipe or build inputs, build and invoke
from the same clean PR checkout instead. Cargo's freshness check builds the
PR's executable in that checkout, and the command checks the PR's relevant
build paths are clean and applies the same overlap check against its fetched
`origin/main`. It skips the separate stable-tool comparison, which would
correctly reject the new tooling changes:

```text
CARGO_INCREMENTAL=0 cargo build --locked -p xtask
target/debug/xtask merge-gate-recipe --workspace /path/to/this-pr-worktree --preflight <changed-path>...
```

To execute a recipe, use `--run` and supply the admission identity:

```text
target/debug/xtask merge-gate-recipe --workspace /path/to/pr-worktree --run --jobs 8 --owner peter@draco:gate-driver --ticket QSL-3631 --class point <changed-path>...
```

Each command gets its own `ix-build run` lease. `--jobs` limits concurrent
submissions (default 8; accepted range 1–148); ix-build still controls admission
and memory. The driver caps submissions at the host’s per-owner queue limit
and reports the effective job count. Results appear in recipe order with exit status, duration and log
path. Execution uses `-j 4` and `--test-threads=4`, preserving stricter serial
test controls. Timed controls use macOS `time -l` or Linux `time -v`.
Run filter preflight separately from `--run`.

The full recipe is the execution default, including for `must-fix`. Add
`--affected` to restrict package commands to the PR's crate dependency and
trace-criterion closure. This mode can obtain changed paths from the Git PR
diff when none are supplied. It considers both current and removed Rust trace
attributes and includes transitive workspace consumers. Every omitted command
is printed as `SKIPPED` with its reason. Workspace checks always run; build
input changes, root shared fixtures, unavailable selection data and empty
affected sets retain every command with a reason.
Selection is conservative at package granularity within the path recipe;
trace tags can retain additional packages, and do not narrow test filters.

Execution saves results after each completion under
`<worktree-git-dir>/merge-gate-state/<head>/state.json`, beside command logs.
Rerun the same invocation after a timeout: it starts with the first incomplete
command and also reuses later successful completions. Failed commands are
retried. A different head SHA, changed command or missing log forces execution;
malformed state is refused. A head change during execution discards the run’s
cached results and refuses success. A process-held lock prevents concurrent runs
for the same head and is released automatically on process exit. State lives
outside the source checkout and is never committed. To deliberately repeat
successful commands, remove that head's state directory while no run is active.

By default the command only prints the recipe and does not invoke Cargo. Add
`--preflight` before the paths to build selected test targets once per package
with Cargo JSON artifact output, then check each name filter by running its
resolved test binary with `--list` in normal and ignored modes. Package build
and selector listing durations are reported on stderr. An explicit filter with
no non-ignored matches fails closed. A local library-module filter with no
matches is reported as a note.

Every non-spec recipe includes the repository's static checks:

```text
cargo fmt --all -- --check
cargo run --locked -p xtask -- string-edge
cargo run --locked -p xtask -- canonical-types
```

The output is one command per line, with target `--no-run` compilation commands
first, named-filter test commands next, these three static checks after them,
any external driver note after those, and `cargo check --locked --workspace
--all-targets` last. A test command has a named module or test filter, except
where a shared file's reader is a whole target: a library that declares it, a
test target whose tests are not all in out-of-line top-level modules, and the
bounded `qualification_adapters` target. Run the printed commands in that order. The recipe itself
only lists tests; it does not execute them. For spec-only changes it prints
`NO CARGO: spec-only change.`

`fsl-analyze` integration tests are split across the `it` (analysis API and CLI),
`it_package`, `it_oracle`, `it_monitor_protocol`, `it_probabilistic`,
`it_statistical`, `it_hyper`, `it_model_check`, `it_state_graph`, `it_timed`,
`it_zone`, `it_protocol`, `it_refinement`, and `it_refinement_cx1` (the one heavy CX-1 refinement
liveness test, isolated) Cargo targets; `fsl-bench` runs its `tests/it` tree as
`property_generators`, with that target's required features. The root crate's integration
tests are the `it`, `it_request` and `it_handoff` targets (the last builds only with
`checked-handoff`), and `fsl-command`'s are `it`, `it_run` and `it_export`. A normal
`cargo test -p fsl-analyze` runs every target. An analyzer target-root change
selects every module of the crate. A low-level library root or crate manifest
change also selects its named downstream consumer controls.

To find who declares a changed module file, the recipe reads every library and
test target of the workspace from `cargo metadata --no-deps`, including
auto-discovered `tests/*.rs` targets and packages under `tools/`, and walks each
target's module tree. A changed module file, at any depth, runs that module in
each test target that declares it. A helper-only module (no test in it or below
it) runs every test of each target that declares it: one filter per top-level
module when those modules hold all its tests, otherwise the unfiltered target.
A library that declares the file runs all of that package's library tests. A
consumer filter selects every target containing a matching test. The command
fails, and prints no recipe, when no target declares a changed module file or a
filter matches no test.

A shared test file is a file under a crate's, the workspace root's, or
`tools/fsl-probability-check`'s `tests/fixtures/` or `tests/support/`. Its
readers, in every library and test target, are:

- each target that declares it as a module. Because its items are used beside
  it, the recipe runs the whole top-level module that declares it, or every
  test of the target when the target root, or a top-level module with no test,
  declares it;
- each file that reads it through `include!`, `include_str!` or
  `include_bytes!`. The path is resolved from a literal, or from a `concat!` of
  literals that may start with `env!("CARGO_MANIFEST_DIR")`. A `concat!` that
  ends in a part that is not a literal reads every file under its literal
  prefix;
- each file with a string literal that names the file (the last path
  component, for example `link.native`), or a directory holding it as a
  relative path of more than one component, against the workspace root or
  the reader's package (for example `tests/fixtures/facade-contract-consumer`),
  so that a test reading it by path is found.

A library reader runs every test of that library. A test reader runs its
top-level module, or every test of the target when the target root, or a
top-level module with no test, holds the reference. A reader that builds the
file name at run time without naming it is not found.

A root shared file inside a workspace package (the `tests/fixtures/*-consumer`
packages) also runs that package's library tests and every test of each of its
test targets; a package with no test is left to the workspace check, with a
note. A crate's shared file with no reader runs every library test and
integration module of its crate, with a note. A root shared file with no reader (or a
deleted one) fails closed: the command prints no recipe.

A file under `xtask/tests/fixtures/` runs all xtask library tests and its
readers.

Any changed `.json` or `.native` file, wherever it is, also runs
`cargo test -p fsl-conformance --test it -- catalog_coverage`. That module
reads every checked-in document and source with a directory walk, so it names
none of them.

| Changed paths | Local controls | Consumer controls |
| --- | --- | --- |
| `fsl-package/src/emit/**` | `fsl-package` lib `emit` tests, one thread, skip 100k tests and the 2/1000 nested-form stress test | Analyze engine filters `monitor_`, `timed_`, `hyper`, `probabilistic`; command `run_requirement_items`; selected package reader modules; TC-736 and other large controls run alone with timing enabled |
| `fsl-package/src/**` outside `emit/**` | Touched library module | `fsl-eval` `checked_route_owner`; `fsl-replay` `emit_admit_agreement` and the TC-736 library control; analyzer `analyze_package_selection`; command `run_requirement_items` and `run_items`; probability-check `roundtrip` |
| `fsl-foundation/src/**` | Touched library module | Identity/source controls in `fsl-cst` `cst_identity`, `fsl-source` `quire_source`, `fsl-forms` `source_grammar_vectors`, `fsl-semantics` `identity_golden_vectors`, `fsl-package` `source_object_identity_rows_public`, `fsl-command` `check_source_identity`, `fsl-replay` `source_diagnostic_outcome` and root `layer_crate_reexports` |
| `fsl-foundation/src/lib.rs`, `fsl-foundation/Cargo.toml` | Named top-level library modules | Same identity/source controls as `fsl-foundation/src/**` |
| `fsl-source/src/**` | Touched library module | `fsl-replay` `source_diagnostic_outcome`, command `extraction_request_refusals` and `formal_source` |
| `fsl-source/src/lib.rs`, `fsl-source/Cargo.toml` | Named top-level library modules | Same source controls as `fsl-source/src/**` |
| `fsl-cst/src/**` | Touched library module | `fsl-forms` `source_grammar_vectors`, package `checked_ir_surface`, replay `compile_package_facade` and `compile_text_literals`, and `fsl-cst` `complete_cst` and `complete_grammar` |
| `fsl-cst/src/lib.rs`, `fsl-cst/Cargo.toml` | Named top-level library modules | Same CST controls as `fsl-cst/src/**` |
| `fsl-forms/src/**` | Touched library module | `fsl-semantics` `type_decisions`, evaluator `union_value_profile`, analyzer `package_forms`, command `fr311_s3_forms` and root `forms_package_contracts` |
| `fsl-forms/src/lib.rs`, `fsl-forms/Cargo.toml` | Named top-level library modules | Same forms controls as `fsl-forms/src/**` |
| `fsl-analyze/src/analyze/exact.rs`, `exact/**` | Touched library module | `fsl-analyze` filters `probabilistic` and `timed_`; every `fsl-probability-check` IT module; exact `certificate_kinds::value_bounds_certificates_are_accepted` regression |
| `fsl-analyze/src/exact_probabilistic*` | Touched library module | `fsl-analyze` filters `probabilistic` and `timed_`; every `fsl-probability-check` IT module |
| `fsl-semantics-check/src/check/probabilistic*`, `check/mod.rs` | Touched library module | `fsl-analyze` filters `timed_`, `timed_within_200`, `timed_within_201`; every `fsl-probability-check` IT module |
| `tools/fsl-probability-check/**` | None | `tests/it/<module>.rs` runs that module; fixtures and support files run their readers; the IT root and source run every module |
| `fsl-analyze/src/zone_check/**` | Touched library module | `fsl-analyze` filter `timed_`, plus the focused `timed_within_200` and `timed_within_201` regressions |
| `fsl-analyze/src/analyze/request.rs`, `fsl-analyze/src/analyze.rs` | Touched library module | The four analyze IT engine filters plus the source/package parity modules `analyze_package_selection`, `analyze_request_wire`, `analyze_package_provider`, `analyze_composition_cli` |
| `fsl-analyze/src/analyze/document.rs`, `fsl-analyze/src/analyze/document/**` | Touched library module | As `request.rs` |
| Other `fsl-analyze/src/**` | Touched library module | All four analyze IT engine filters: `monitor_`, `timed_`, `hyper`, `probabilistic` |
| `fsl-replay/src/**` | Touched replay library module | `fsl-command` IT `dependency_handoff`, `run_requirement_items`, `run_text_witness`; analyze IT `probabilistic_replay`, `bounded_probabilistic_replay`, `package_probabilistic`; `fsl-replay/src/lib.rs` also runs the exact `xtask` library test `canonical_types::tests::replay_origin_reexport_names_exact_owner_path` |
| `fsl-eval/src/simulation/**` | Touched library module | Analyze IT `protocol_bounded_lasso`, `race_freedom`, `native_correlation` (concrete protocol state keys, message ordinals, delivery identities); `simulation/model.rs` also runs `protocol_bounded_lasso::echo_cycle_keys_preserve_read_delivery_labels_and_pair_unread_steps` |
| `fsl-replay/src/certificate*`, `probability_certificate*`, `exact_probabilistic*`, `spine*` | Touched replay library module | The `fsl-replay/src/**` consumers plus every `fsl-probability-check` IT module |
| `fsl-replay/src/lib.rs`, `fsl-replay/Cargo.toml`, `product_action.rs`, `identity.rs`, `limits.rs`, `proof_result*`, `outcome*`, `request*`, `statistical*`, `model_check/limits*` | Touched replay library module (crate fallback for `lib.rs` and the manifest) | The `fsl-replay/src/**` consumers plus every `fsl-probability-check` IT module; these are the replay files the certificate checker and `probability_certificate` import |
| `fsl-inspect/src/**` | `fsl-inspect` render tests | `fsl-command` IT `run_text_witness` |
| `fsl-command/src/**` | Touched library module plus IT modules selected by explicit command-area rules | Driver pin changes also require driver targets `frontend_cli`, `binary_process`, `cli_contract` |
| Known `fsl-eval` and `fsl-semantics-check` paths | Touched library module | Explicit table of root/consumer IT filters; unknown paths add analyze `timed_` and a note |
| One or more test files only | The changed test modules or named tests; every test of each declaring target for a helper-only module | If a changed diff adds/removes `#[ignore]`, xtask `ignored_reason_tests::` |
| `xtask/src/<module>.rs` | The changed xtask library module | None |
| `xtask` crate root or manifest | Named top-level xtask library modules | None |
| `Cargo.toml`, `Cargo.lock` | Workspace check | All named low-level consumers and emitter controls, plus the TC-736 replay control |
| `spec/**` only | No Cargo commands | None |
| Crate `lib.rs`, `main.rs`, or root `mod.rs` | Named top-level library modules | Crate-specific consumer routes |
| `<crate>/tests/fixtures/**`, `<crate>/tests/support/**` | Readers in the crate; with a note, all library tests and integration-test modules of the crate when the file has no reader | Readers in other packages |
| Root `tests/fixtures/**`, `tests/support/**` | Readers in any package; no recipe when the file has no reader | — |
| `xtask/tests/fixtures/**` | All xtask library tests | Readers in any package |
| Any `*.json`, `*.native` | — | `fsl-conformance` IT `catalog_coverage`, which walks every checked-in document and source |
| `README.md`, `docs/**`, `Makefile`, `.github/**` | Note only; workspace check if combined with code | — |
| Other crate source or integration modules | Touched library or integration module | No inferred consumers |

Changes to `fsl-package-read/src/reader_protocol_projection.rs`,
`fsl-package/src/checked_v2.rs`, or `fsl-forms/src/spans.rs` also run the
large-input control below. Emitter changes run it too. Emitter module runs are
serial because parallel runs exceeded the build queue memory limit. The isolated
controls include the 100k emitter cases, the nested-form stress case, and the
three `fsl-replay` TC-736 large-input tests:

```text
/usr/bin/time -v cargo test --locked -p fsl-package --lib -- emit::tests::protocol_locations::a_function_body_100000_deep_projects_on_a_small_stack --exact --test-threads=1
```

Each control runs alone with `/usr/bin/time -v`. The regular emitter command
uses `--test-threads=1 --skip 100000 --skip
every_nested_form_emits_in_the_stratified_grammar_at_2_and_1000_levels`.
