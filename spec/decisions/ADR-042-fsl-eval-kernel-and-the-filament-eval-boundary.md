---
id: ADR-042
title: "Split the source-free kernels out of fsl-eval, and what moves to filament-eval"
type: ADR
relationships:
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-039
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-1051
    type: depends_on
---
# ADR-042: Split the source-free kernels out of fsl-eval, and what moves to filament-eval

## Status

Proposed, 2026-12-08. Refines the layer-5 row of ADR-011 section 6.1. Fits
ADR-040 (Proposed: engine homes), which keeps stepping and exploration in
`fsl_eval::simulation`, and ADR-041 (Proposed: the `fsl-semantics` split).
Changes no verdict, code, cause, canonical byte or work accounting.

## Context

`fsl-eval` holds the S6a std reference evaluator (`value`), the model and
protocol transition systems (`simulation`), and the property kernels the
engines step with (`automaton`, `fairness`, `probabilistic`, `temporal`,
`hyper`, `smt`). The `filament-eval` repository holds the shared
evaluation interface: `filament-checked` (C) and `filament-eval` (E), both
`no_std` leaves that RT and CG may depend on (ADR-011 FB-05), and a second,
independent interpreter of checked closures (filament-eval FR-015, FSL
FR-403). The two interpreters are kept apart on purpose: FR-402 compares
them over one corpus. They are not a duplicate to remove.

Measured on `main` at `b60f2eba5c` (`filament-eval` at `4ec8fec`). "Lines"
are file lines of the module's files, including test files and inline tests.
"Refs" are text matches in shipped files with comments and trailing test
modules removed; re-exports, `super::` paths and grouped `use` lists are not
resolved.

| Module | Lines | `fsl_semantics` refs (model / source / other) | `fsl_package` refs | `fsl_foundation` refs | Uses of `crate::simulation` |
| --- | --- | --- | --- | --- | --- |
| `simulation` | 182,559 (`model` 83,694; `protocol` 59,950) | 227 / 179 / 23 | 217 | 183 | - |
| `value` | 39,047 | 125 / 76 / 80 | 124 | 118 | 41 |
| `temporal` | 31,071 | 6 / 10 / 0 | 38 | 9 | 38 |
| `automaton` | 15,291 | 0 / 5 / 0 | 0 | 5 | 14 |
| `smt` | 8,521 | 6 / 14 / 0 | 2 | 3 | 14 |
| `hyper` | 5,206 | 1 / 0 / 2 | 1 | 0 | 36 |
| `fairness` | 2,186 | 0 | 0 | 1 | 0 |
| `probabilistic` (`probabilistic.rs` and `probabilistic/`) | 2,092 | 0 | 0 | 3 | 12 |
| `execution` | 1,557 | 5 | 2 | 2 | 0 |

146 of 317 shipped `fsl-eval` files name `fsl_semantics` (after removing
test files and trailing test modules).

The direct counts make `automaton`, `fairness`, `hyper`, `probabilistic` and
most of `temporal` and `smt` look source-free (about 64,000 lines). The
transitive picture is smaller. Each of these modules reaches model-bound
code through `simulation`:

- `automaton` names `simulation::model::encode::Enc` (the canonical
  encoding tree) in 8 files, `PlaceConstraint` in 2, `EncodingRefusal` and
  `NotSimulated` once each. Only 9 of its 21 files (1,210 code lines) name
  nothing of FSL.
- `hyper` steps `ModelSystem`, `ModelSimState` and `StateKey` (31 refs in
  10 of 11 files). It is a model-bound engine.
- `smt` builds over `SymbolicSubject` and `ModelSystem` and reads
  `model::clause_observation::Observation`; 4 of 14 files (272 code lines)
  are free.
- `temporal`: files with a direct reference to `fsl_semantics`,
  `fsl_package`, `filament_observation` or `crate::value` hold 16,987 lines;
  the other 14,084 lines refer to `facts`, `letters`, `outcome`, `window`
  and `engine`, which are in the first group or name `simulation`.
- `probabilistic/key.rs` names `ModelKeyError`, `ModelRestoreBudget` and
  `encode_reference`; the rest is free.
- `fairness` names only `fsl_foundation::walk::drop_children`.

The certificate checker in `fsl-replay` keeps its own automaton code
(`fsl-replay/src/certificate/automaton`, 25 files, 9,006 lines). It shares
with the producer only the data types FR-1051 B-9 lists
(`fsl_eval::automaton` keys, letters, guards, state ids and states), and
derives its own monitor and keys. FR-1051 B-2 places the `filament_eval`
crate in the trusted base as a whole crate.

## Decision

### D-1 Class of each module

| Module | Class | Decision |
| --- | --- | --- |
| `automaton` | Source-free kernel after cuts K-1 to K-4 | Moves to `fsl-eval-kernel` |
| `fairness` | Source-free kernel | Moves to `fsl-eval-kernel`. QSL-4385 decides whether its `scc` joins the one producer SCC kernel |
| `probabilistic` with `policy_budget.rs` | Source-free kernel after K-5 | Moves to `fsl-eval-kernel` (`policy_budget` names only `automaton`; `simulation` keeps using it from below) |
| `simulation` | Model-bound (stepping, keys, model and protocol systems) | Stays. Its search core (`explore`, `choice`, `discovery`, `trace`, `bounds`, `reduction`, `order`, `frontier`, `sample`) is source-free but stays, as ADR-040 D-1 decides; it moves only as `key.rs` and the encoding tree in K-1 and K-2 |
| `temporal` | Mixed: model-bound and package-bound today | Stays. Stage 2 candidate (D-6) |
| `hyper` | Model-bound | Stays |
| `smt` | Model-bound | Stays; its 272 free lines are not split off for size |
| `value` | Checker-bound: the S6a std reference adapter that implements `filament-eval`'s `CheckedClosure` | Stays. QSL-4412 repoints it from `fsl_semantics::source` to `filament_checked` |
| `execution`, `model_subject`, `fault`, `semantic_incomplete` | Model-bound or entry | Stay |

### D-2 The kernel crate

`fsl-eval-kernel` is a new crate in the FSL workspace, at layer 5 below
`fsl-eval`, inside the qualified core. It is producer and shared-data code
for the property kernels. It is not ADR-040's `fsl-engine-kernel`, which is
layer-A producer machinery shared between engine families.

| Takes | Lines today |
| --- | --- |
| `automaton` | 15,291 |
| `fairness` | 2,186 |
| `probabilistic.rs`, `probabilistic/` | 2,092 |
| `policy_budget.rs` | 227 |
| `simulation/key.rs` (`StateKey`, `EncodingRefusal`, key maps and sets), without the one function that takes a `ModelKeyBudget` (K-2) | 782 |
| The canonical encoding tree from `simulation/model/encode.rs`: `Enc`, `SharedEnc`, `EncodeAdmission`, `Canonicalizer` and its writer, about lines 35 to 1,580; the model encoders after line 1,580 stay (K-1) | about 1,550 |
| `PlaceConstraint` and its `ClockOp` from `simulation/model/timed.rs` (K-3) | about 60 |
| Total | about 22,200 |

Its normal dependencies are exactly: `filament-exact`, `filament-canonical`,
`filament-semantic-value`, `filament-walk`, `filament-checked` (without
`construct`), `fsl-foundation`, `ix-trace-rs`, `serde`, `serde_json` and
`thiserror`. It names no `fsl-semantics`, `fsl-package`, `fsl-forms`,
`fsl-cst`, `fsl-eval`, `fsl-replay` or `filament-observation`. It uses
`std` (`std::sync`, `std::thread`; `key.rs` spills keys to a file).

`fsl-eval` re-exports the moved modules at their current paths
(`fsl_eval::automaton`, `fsl_eval::fairness`, `fsl_eval::probabilistic`,
`fsl_eval::simulation::{StateKey, EncodingRefusal, ...}`), the facade form
ADR-039 allows, so its 275 `automaton`, 155 `probabilistic` and 94
`fairness` path uses elsewhere in the workspace do not change.

Dependency direction:

```
fsl-analyze, fsl-replay (engines, checkers), filament-driver, codegen
  -> fsl-eval (value, simulation, temporal, hyper, smt; re-exports)
       -> fsl-eval-kernel (automaton, fairness, probabilistic, keys, encoding tree)
            -> fsl-foundation, filament-checked, filament-semantic-value,
               filament-exact, filament-canonical, filament-walk
       -> fsl-semantics, fsl-package
```

### D-3 Cuts and ports

| Cut | What | Decision |
| --- | --- | --- |
| K-1 | `automaton` names `Enc` | Move the encoding tree down (D-2). The model value encoders stay in `fsl-eval` and produce `Enc` values |
| K-2 | `automaton/key.rs` and `temporal` name `EncodingRefusal`; `key.rs` has one function taking `&mut dyn ModelKeyBudget` and returning `ModelKeyError` | Move `key.rs` down; that one function becomes a function in `simulation::model`, where its budget and error live |
| K-3 | `automaton/{timed_claim, timed_window}` name `PlaceConstraint` | Move `PlaceConstraint` and `ClockOp` down. The mapping from the checker's `ClockOp` (`evaluator_clock_op`) stays in `simulation::model::timed` |
| K-4 | `automaton/key.rs` and `timed_window.rs` name `fsl_semantics::source::{temporal_property_form, TemporalClauseNode, TimedPropertyForm, ProtocolNodeId}`; `automaton/policy.rs` wraps `simulation::NotSimulated` | After QSL-4412, read the temporal clause from `filament_checked` (`CheckedTemporalClause`, `CheckedTemporalClauseNode`; `ProtocolNodeId` is among the 158 names). If QSL-4412 leaves `TimedPropertyForm` or `temporal_property_form` in FSL, the port is `TemporalClauseForm`: a trait in the kernel with the one reading the automaton needs, implemented by an FSL adapter in `fsl-eval`. `PolicyStateError::Instances` takes a kernel-owned payload; `fsl-eval` converts `NotSimulated` into it (`NotSimulated` names `fsl_semantics::family::classify_extent_at` and stays) |
| K-5 | `probabilistic/key.rs` names `ModelKeyError`, `ModelRestoreBudget`, `encode_reference` | Port `ProbabilisticKeyBudget`: a trait in the kernel for the reservation and the reference text; `simulation::model` implements it. Errors keep their variants and order |

Each port is a trait with one FSL implementation; the cause each error
carries, and its order, stays as it is. Every cut reads the body it moves.

### D-4 What moves to the `filament-eval` repository

Nothing, in this initiative. The kernel crate is built in the FSL workspace
with a dependency rule (D-5) that keeps it eligible to move. The reasons:

1. **The crate `filament-eval` is the wrong host.** ADR-011 defines E as a
   `no_std` leaf whose dependencies are C, SV, K, W, `filament-canonical`
   and `thiserror`, in FB-05's shared-leaf class for RT and CG. The kernels
   need `std` and serve no backend. A move would need a new crate in that
   repository and an FB-05 decision for it.
2. **The trusted base.** FR-1051 B-2 trusts `filament_eval` as a whole
   crate. Producer translation and monitor code placed in it would enter
   the certificate checkers' trusted base, which B-9 forbids for
   `automaton` (data types only).
3. **The FSL vocabulary the kernels report with.** The kernels name
   `fsl_foundation` limits, settings and wire helpers (`LimitExceeded`,
   `LimitKind`, `Setting`, `node_wire`, `scalar_wire`) that decide codes and
   causes. A crate in another repository cannot name `fsl-foundation`
   without a repository cycle, and re-creating that vocabulary there risks
   code and cause drift.
4. **Change cost.** Every kernel change would cross two repositories, a
   release and a pin move, with the dependency-move comparison each time,
   during the optimisation work that follows this initiative.

The kernel moves to the `filament-eval` repository, as a separate `std`
crate and never into `filament-eval` itself, when both hold: a consumer
outside FSL needs it, and the `fsl-foundation` items it names live in a
shared leaf. That move is then a path change with the D-5 rule already
true. Nothing changes in `filament-eval` until then; its FR-015 interpreter
and the FR-402 comparison stay as they are.

### D-5 Relation to the certificate checker's automaton (FR-1051)

The checker in `fsl-replay/src/certificate/automaton` stays separate and
keeps its own monitor, translation and key derivation. After the move it
imports the same B-9 data types from their new defining crate. In the PR
that moves them:

- FR-1051's trusted-base crates row adds `fsl-eval-kernel`;
- rows B-5 (state keys) and B-9 (automaton data types) name the kernel
  crate's paths for the moved items; the item list in `arch-lint
  trusted-base` data changes with them;
- no function of the kernel joins the trusted base. `trusted-base` fails a
  checker file that names a kernel function, as it fails one that names an
  `fsl_eval::automaton` function today.

### D-6 Stage 2: the temporal monitor core

`temporal` stays in `fsl-eval` under this record. Its 14,084 lines without
a direct FSL reference depend on `facts` (names `fsl_package::CheckedNodeId`
and `checked_views`), `window` (names `fsl_semantics::source`), `letters`,
`outcome` and `engine` (name `simulation::model::ClauseOutcome`). Moving the
monitor core needs ports for checked-view facts and clause outcomes. It is
a separate decision, made after QSL-4412 and K-1 to K-5, on a census of
resolved references.

### D-7 Order of pull requests

1. QSL-4412 merges first: K-4 and `value` depend on where the checked
   temporal clause types live.
2. Guard and cuts, one PR in FSL: `spec/architecture/eval-split.toml` for
   `arch-lint crate-split` (the generalised ADR-039 tool, as in ADR-040 and
   ADR-041), ratchet at the measured count, then K-1 to K-5 inside
   `fsl-eval`. The ratchet ends at zero.
3. Extraction, one PR: create `fsl-eval-kernel`, `git mv` the files, the
   re-exports in `fsl-eval`, its `layering.toml` row, its qualified-core
   entry, and the FR-1051 rows and trusted-base data of D-5. Path edits
   only. This PR and ADR-041's extraction PR touch disjoint crates and
   may land in either order.
4. Stage 2 (D-6), if the census supports it.

### D-8 Guards

| Boundary | Guard | Lands |
| --- | --- | --- |
| Kernel names no model, package or checker code, before extraction | `arch-lint crate-split` over `eval-split.toml`, ratchet only falls | PR 2 |
| The same, after extraction | Cargo, and a `layering.toml` row for `fsl-eval-kernel` with an exact normal list (D-2) | PR 3 |
| Producer and checker share no kernel function | `arch-lint trusted-base` with the D-5 rows and item data | PR 3 |
| No hidden `fsl-eval` path survives as a second definition | `fsl-eval` re-exports only; `#![deny(unused_crate_dependencies)]` in the kernel | PR 3 |
| Evaluator reads checked graph data only from `filament-checked` | FB-14 / T12-H, extended by QSL-4412 to follow re-exports | QSL-4412 |
| `filament-eval` stays a `no_std` FB-05 leaf | Its existing `build-no-std` target and `deny.toml`; no change in this record | already in place |

## Consequences

- About 22,000 lines build and test without `fsl-semantics` and
  `fsl-package`; a change to the model systems no longer rebuilds the
  property automata.
- The ticket's estimate of 64,000 movable lines is replaced by about 22,000
  now and a stage-2 decision on about 14,000 more.
- Consumers see no path change.
- `filament-eval` is unchanged.

## Alternatives Considered

- Move `automaton`, `fairness`, `hyper`, `probabilistic` and most of
  `temporal` and `smt` into the `filament-eval` crate. Rejected: D-4 items
  1 and 2; and `hyper`, `temporal` and `smt` are model-bound once their
  `simulation` uses are counted.
- A new `std` crate in the `filament-eval` repository now. Rejected for now
  (D-4 items 3 and 4); it is the target once its two conditions hold.
- Move the `simulation` search core into the kernel as well. Rejected:
  ADR-040 D-1 keeps stepping and exploration in `fsl_eval::simulation`
  (FR-1051 B-5 to B-7), its `TransitionSystem` names `ProtocolRefusal` and
  `ModelKeyExpansionError`, and no kernel module needs it.
- Merge the FSL reference evaluator (`value`) with the `filament-eval`
  interpreter. Rejected: FR-015 and FR-403 require two independent
  implementations compared by FR-402.
- One crate per kernel (`automaton`, `fairness`, `probabilistic`). Rejected:
  `probabilistic` and `policy_budget` name `automaton`, the three
  share the keys and encoding tree, and three crates of 2,000 to 15,000
  lines would split by size, not owner.
