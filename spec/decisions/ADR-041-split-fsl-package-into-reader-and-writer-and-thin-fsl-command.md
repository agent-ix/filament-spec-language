---
id: ADR-041
title: "Split fsl-package into base, reader and writer crates; fsl-command keeps the edge"
type: ADR
relationships:
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-039
    type: depends_on
---
# ADR-041: Split fsl-package into base, reader and writer crates; fsl-command keeps the edge

## Status

Proposed, 2026-12-08. Refines the layer-4 (`package`) and `command` rows of
ADR-011 section 6.1. `fsl-package` stays the crate that consumers name; its
body moves into the crates below it, in the manner of ADR-039.

## Context

Measured on `main` at `b60f2eba5c`. Line counts are production lines: a file
is counted up to its first `#[cfg(test)]` module body, and files under
`tests/` or named `tests.rs` are excluded. Reference counts come from text
search over production text, not from compilation, so they are estimates.

### fsl-package

The crate has 226 source files and 187,936 lines. 85,477 are production lines
(the 11-22 audit measured 54,534; the crate has grown since). The largest
production files are `emit.rs` (15,194), `reader_protocol_projection.rs`
(7,864 of 8,817), `bare_term.rs` (2,968) and `protocol_view.rs` (2,254).
`lib.rs` re-exports 272 names, 31 of them Contract IR types.

The writer and the readers are one module graph:

- The reader `checked_v2.rs` (1,948 lines) also holds the round trip that
  emits and then reads: `read_import_view`, `read_evaluation_package`,
  `AdmittedPackageRead` and `ClosureReader` call `emit_checked` and hold an
  `Emission` (`checked_v2.rs:36`, `:1231` to `:1948`).
- `checked.rs` (the S4 `CheckedPackage`) calls the emitter from
  `link_with` and `source_emission_operation` (`checked.rs:167`, `:1338`).
- Reader modules name writer types: `bare.rs` names
  `emit::SourceObjectMemberFacts` and `SourceObjectOperationFacts` (12
  references), `reader_protocol_projection.rs` takes `&Emission` (5) and calls
  `emit::body_locations::is_walk_node` (`:4033`), `verification_plan.rs`
  returns `EmitRefusal`.
- The writer names reader modules: `emit.rs` uses the timed-model types and the
  occurrence-role spellings of `checked_v2` (14 references), and
  `emit/monitor_plan.rs:357` reads its base package with
  `read_checked_package_v2_at`.

With every top-level module placed in one planned crate (section "Crates"),
49 production references point from a lower planned crate to a higher one, in
9 module pairs. The about 40 references from `emit` into `checked_views`,
`reader_protocol_projection`, `protocol_view` and `bare_slot` that earlier
counts reported are all in `emit/tests/` and do not cross a production
boundary.

There are 20 public `emit_*` free functions in `emit.rs` (`:6605` to
`:9044`), 14 of them named `emit_checked*`; 7 of the 14 exist only under
`test` or `test-support`. `SourceEmissionOperation` has 11 more `emit*`
methods (`emit/source_operation.rs:117` to `:305`).

`protocol_artifact_v1.rs` (50 lines) and `protocol_artifact_v2.rs` (91 lines)
have no user outside their own tests (`fsl-package/tests/it/`). Search of
filament-driver, filament-contract-codegen, filament-contract-ir,
filament-eval, filament-protocol and agent-ix code search found none. They are
kept only by FR-513-AC-16 and AC-17.

The independent certificate checker (ADR-039 rank 2) reads packages, but one
path re-emits: `fsl-replay/src/certificate/zone_certificate.rs:1304` calls
`fsl_package::emit_checked` to get the abstract package of a refinement, and
`certificate/closure.rs:124` names `TemporalClockSelection`, an emitter input.

Users of `fsl_package` (files with production references): fsl-replay 115,
fsl-analyze 70, fsl-eval 67, fsl-command 32; outside the workspace
filament-integration 32, filament-contract-codegen 37, filament-driver 21,
filament-protocol (10 production files, unpinned `branch = "main"`), and Contract IR's
producer conformance tests (3).

### fsl-command

60,343 production lines (79,482 in all). Normal dependencies on 13 FSL crates
and 11 other agent-ix crates. `command.rs` is 7,924 lines (7,366 production)
and holds 8 `run*`, 6 `compile*`, 2 `prepare_run*` and
`export_with_limits_and_overrides` (`:3078` to `:4602`); each variant adds one
argument to the one before. filament-driver calls it from 17 files and
xtask from 35, 34 of them for `unique_json::read`.

By owner, the production lines are:

| Part | Lines | Files |
| --- | --- | --- |
| Orchestration: intake, run, compile, settle, items, clause, monitor, replay, prove glue | 13,600 | `command.rs`, `command/{package_run,items,clause,settle,requirements,runtime_sources,output_file,monitor,replay,prove,relationships}.rs`, `sources.rs` |
| Handoff and manifests | 4,300 | `checked_handoff*`, `command/{handoff,dependency_manifest}.rs` |
| Generate, analyze, plan lifecycles | 7,400 | `command/{generate,analyze*,plan*}.rs` minus plan search |
| Request and result wire records | 5,800 | `command/{wire*,request_shape,plan_request,model_based_test}.rs`, `unique_json.rs` |
| Output rendering | 2,200 | `command/output*` |
| Caller limits and overrides | 1,100 | `command/{limits,overrides}.rs` |
| TLA+ and Lean export backend | 15,100 | `command/export*` |
| Plan search engines | 4,600 | `command/{synthesis,plan_synthesis,hybrid_plan_synthesis}.rs` |
| Temporal-logic lowering | 2,100 | `command/tl*` |
| Flow-report intake | 1,300 | `command/flow.rs` |
| Refinement transfer route | 1,100 | `command/transfer.rs` |
| Replay request reader | 1,100 | `replay_request.rs` |
| Package-input producer | 800 | `emit_checked_v2.rs` |

`lib.rs:50` and `:58` depend on `fsl-inspect`, which the ADR-011 command
row forbids.

## Decision

### fsl-package: crates and ranks

A crate refers only to crates of lower rank.

| Rank | Crate | Holds | Production lines (estimate) |
| --- | --- | --- | --- |
| 0 | `fsl-package-base` | The S4 `CheckedPackage` value and its accessors; the records both sides exchange: the `Emission` record and its row types, `EmissionIdentity`, `SourceObjectMemberFacts`, `SourceObjectOperationFacts`, the timed-model value types, `TemporalClockSelection`; the limit types `EmitLimits`, `V2ReadLimits`, `NativeJoinLimits`; `ObligationIdentity` and its wire form; `native_row`, `number`, `term_scan`; the wire-spelling helpers until ADR-042 moves them to Contract IR | 2,700 today, about 5,000 after the moves |
| 1 | `fsl-package-read` | The I2 reader and admission (`checked_v2` minus the round trip, `package_admission`), the package-route views (`bare*`, `checked_views`, `protocol_view`, `reader_protocol_projection`, `analysis_view`, `evaluation_view`, `composition_*`, `refinement_view`, `occurrence_source`, `protocol_*`), `equality_file`, `source_model_read`, `reference_catalog`, the read half of `verification_plan` | about 53,000 |
| 2 | `fsl-package-write` | The emitter (`emit.rs`, `emit/`), `analysis_emission`, `source_supply`, the emission methods of `CheckedPackage` (`link_with`, `source_emission_operation`), the emit half of `verification_plan`, and the round trip (`read_import_view`, `read_evaluation_package`, `read_evaluation_emission`, `ClosureReader`, `supply_closure`) | about 28,500 |
| top | `fsl-package` | The facade: re-exports only | under 100 |

The one remaining dependency between the writer and the reader points from
the writer to the reader: the round trip and `emit_monitor_plan_over` read
bytes the writer has just written. The reader never names the writer.

`AdmittedPackageRead` stays in the reader. It holds the `Emission` record from
the base, not the writer's process types, so `analysis_view`,
`evaluation_view` and `reference_catalog` keep reading it. Only the writer
constructs it.

All three crates depend on `fsl-semantics` and `filament-contract-model` as
layer 4 does today. `fsl-package-base` keeps the `no_std` build of today's
crate; the reader and writer require `std`.

### Criteria for placing an item

ADR-039's four criteria apply unchanged. In addition:

1. A type both sides exchange is a record and goes to the base with its
   fields. Its methods go with it only if they read fields; a method that
   computes a wire fact goes to the side that calls it.
2. A wire fact the reader and writer both compute (for example the body-walk
   node set, `is_walk_node`) is not shared between them. The reader takes it
   from Contract IR (ADR-042); the writer keeps its own producer
   implementation.
3. Code that takes an in-process `CheckedPackage` and only reads it belongs to
   the reader. Code that writes bytes, or emits to read back, belongs to the
   writer.

### The independent checker

The rank-2 crate of ADR-039 (`fsl-replay-certificate-check`) depends on
`fsl-package-read` and `fsl-package-base`, never on `fsl-package-write` or the
facade. Before that crate is extracted (QSL-4425), the re-emission at
`zone_certificate.rs:1304` is removed. Today the certified refinement item
carries the abstract package in process (`abstract_package: &CheckedPackage`,
`zone_certificate.rs:622`) and the checker emits it to compare with the
certificate's `EmittedPackage` (`:278`). Instead, the caller that builds the
item, which already depends on the writer, emits the abstract package under
the same limits and passes the `EmittedPackage`; the checker compares bytes.
The value compared does not change; which crate runs the emitter does. The
item type is owned by the replay lane, so this cut is agreed on QSL-4425
before that extraction.

### The v1 and v2 names

- `protocol_artifact_v1` and `protocol_artifact_v2` are deleted with their
  tests, and FR-513-AC-16 and AC-17 are retired in the same pull request. No
  producer, reader or consumer uses them.
- The module `checked_v2` becomes `read` in `fsl-package-read`, and its
  submodules keep their names. The `v2` named the only wire version FSL reads.
- Public type names that carry `V2` (`V2ReadLimits`, `V2ReadRefusal`,
  `CheckedPackageV2` from Contract IR) keep them here. Renaming public names
  belongs to QSL-4380, not to this split.

### Entry points to fold (scope of QSL-4390)

`fsl-package-write` has one public emit entry point taking a request:
`emit(package, &EmitRequest)`, with members `limits`, `temporal_selections`,
`cancel`, `purpose` (`Package`, `Analysis`, `Dependency { linked }`),
`regions` and `protocol_results`. Folded into it:
`emit_checked`, `emit_checked_with_cancel`,
`emit_checked_with_temporal_selections`,
`emit_checked_with_temporal_selections_and_cancel`,
`emit_checked_for_analysis`, `emit_checked_for_analysis_with_cancel`,
`emit_checked_with_protocol_results`,
`emit_checked_with_protocol_results_and_temporal_selections_and_cancel`,
`emit_linked_dependency`,
`emit_dependency_with_temporal_selections_and_cancel`, `emit_package`,
`emit_package_with_temporal_selections`, and the 11 `emit*` methods of
`SourceEmissionOperation`. The test-only variants (`*_for_fixture`,
`*_with_probe`, `*_with_fault`) become `test-support` members of the request,
not functions. `emit_timed_models` and `emit_monitor_plan_over` take a
different input and stay separate.

`fsl-command`: `run`, `run_with_overrides`, `run_with_limits`,
`run_with_limits_and_overrides`, `run_with_plan_fault`, `run_with_providers`,
`run_with_providers_and_limits_and_overrides` and
`run_with_execution_backend_and_providers_and_limits_and_overrides` fold into
`run(&RunRequest)`; `compile`, `compile_outcome`, `compile_with_overrides`,
`compile_outcome_with_overrides`, `compile_outcome_with_limits_and_overrides`
and `compile_outcome_with_probe` into `compile(&CompileRequest)`;
`prepare_run` and `prepare_run_with_overrides` into `prepare_run(&RunRequest)`.
`export_with_limits_and_overrides` becomes a `RunRequest` member. Callers to
change are in filament-driver (17 files) and xtask (35 files).

### fsl-command keeps the edge

`fsl-command` is the edge of the FSL toolchain: it decodes request files,
calls the stages, and renders outcomes. QSL-4427 makes it the only owner of
request decoding and outcome rendering. It keeps:

- orchestration (13,600 lines), the handoff writer (4,300) and the generate,
  analyze and plan lifecycles (7,400);
- request decoding and result wire records (5,800), and output rendering
  (2,200), as two modules, `request` and `render`, beside orchestration;
- `CommandLimits`, which composes the engines' own limit types into one
  caller-limit object. The engine limit types stay with their engines
  (QSL-4418).

Moves out, to the owner named:

| Part | Lines | New owner |
| --- | --- | --- |
| TLA+ and Lean export | 15,100 | new crate `fsl-export`, at the rank of the analysis engines (A) |
| Plan search engines | 4,600 | the planning engine home named by QSL-4384 |
| Refinement transfer route | 1,100 | the engine home named by QSL-4384 |
| Temporal-logic lowering, with `tl-syntax`, `tl-mltl` and `filament-mltl` | 2,100 | the temporal owner named by QSL-4382 and QSL-4384 |
| Flow-report intake | 1,300 | `fsl-model-intake` |
| Replay request reader | 1,100 | stays the one replay decoder, in `request`; the `fsl-replay` copies are deleted by QSL-4427 |
| `unique_json` | 300 | `fsl-foundation`, the one strict JSON intake for every crate and xtask |
| `render_sources` and the `fsl-inspect` dependency | under 100 | filament-driver, which renders for its CLI |
| `emit_checked_v2` | 800 | renamed `package_inputs`; its producer CLI shim stays a thin caller of `compile` |

After the moves `fsl-command` holds about 35,000 production lines and drops
`fsl-inspect`, `olean-export`, `tl-syntax`, `tl-mltl` and `filament-mltl`
from its normal dependencies.

### Order of extraction pull requests

Each step is one pull request in filament-spec-language with its guard.

1. Package-split map and guard: `spec/architecture/package-split.toml` maps
   every top-level module of `fsl-package` to its planned crate, and the
   ADR-039 split tool counts references across the planned boundaries with a
   ratchet at 49. No code moves.
2. Inversions in place: move the shared records into a `base` module, the
   round trip and the emission methods of `CheckedPackage` into the writer
   modules, split `verification_plan`; the ratchet reaches 0. Delete
   `protocol_artifact_v1` and `_v2` and retire FR-513-AC-16 and AC-17.
3. Extract `fsl-package-base`, then `fsl-package-read`, then
   `fsl-package-write`, one pull request each, with their `layering.toml` rows
   and a root-surface file for the facade. Consumers do not change.
4. Entry-point folding in QSL-4390.
5. `fsl-command`: move `unique_json` and `render_sources`, then
   `fsl-export`, then the engine and intake moves once QSL-4384 and QSL-4382
   name the homes.
6. Consumers that only read move from the facade to `fsl-package-read`
   (QSL-4428), the checker first.

### Guards

| Boundary | Guard |
| --- | --- |
| Reader does not name writer | Cargo: `fsl-package-read` has no dependency on `fsl-package-write`. Before extraction: the `package-split.toml` ratchet in arch-lint, which only falls |
| Checker reads without the writer | `layering.toml` row for `fsl-replay-certificate-check` lists `fsl-package-read` and `fsl-package-base` and not `fsl-package-write` or `fsl-package`; `arch-lint layering` refuses the edge |
| Facade adds nothing | `fsl-package/src/lib.rs` holds only `pub use` lines; `package-root-surface.txt` lists every public path and does not change during the split |
| One emit entry point | the public-surface ratchet (QSL-4430) counts public `emit*` functions in `fsl-package-write`; the count only falls, to 3 |
| fsl-command stays the edge | its `layering.toml` row drops `fsl-inspect`, `olean-export` and the TL crates as the moves land; the size ratchet (QSL-4399) holds `command.rs` and the crate total at their new values |
| One strict JSON reader | an arch-lint rule refuses `serde_json::from_slice` on request files outside `fsl_foundation::unique_json` |

## Consequences

- The independent checker can be built without the emitter, and a change to
  the emitter no longer rebuilds the readers.
- Consumers see no change in the extraction steps; they keep `fsl_package`
  paths through the facade until QSL-4428 moves them.
- Every wire fact that both sides compute has a reader copy in Contract IR and
  a producer copy in the writer, and nowhere else (ADR-042).
- `fsl-command` loses about 25,000 lines and five external dependencies.

## Alternatives Considered

- Two crates, reader and writer, with the shared records in the reader.
  Rejected: the writer would then depend on the reader for its own output type,
  and the checker would still pull in a crate the writer is designed around.
- Put the round trip (`read_evaluation_package` and the others) in the reader.
  Rejected: it calls the emitter, so the reader would depend on the writer.
- Move `AdmittedPackageRead` to the writer. Rejected: three reader views name
  it; holding the `Emission` record from the base keeps them in the reader.
- Share `is_walk_node` and the other walk rules between the emitter and the
  readers. Rejected: producer and checker share no decision code (ADR-026
  CF-6, ADR-028 CE-7, FR-1051); ADR-042 gives the reader side to Contract IR.
- Keep `protocol_artifact_v1` and `_v2` as a vocabulary "for later". Rejected:
  nothing uses them, and keeping an unused versioned API is a compatibility
  layer.
- Split `fsl-command` into request, render and run crates. Rejected: QSL-4427
  makes decoding and rendering the edge's job, and the edge is one crate. The
  crate shrinks by moving out what is not the edge.
- Split `emit.rs` by size first. Rejected: splits follow ownership; the
  file's internal split follows the crate split and QSL-4390.
