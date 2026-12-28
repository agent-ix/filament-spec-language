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
  - target: ix://agent-ix/filament-spec-language/FR-400
    type: depends_on
---
# ADR-042: Split the source-free kernels out of fsl-eval, and what moves to filament-eval

## Status

Accepted; the split is carried out. The current crate map is the README `## Crates` section; the open gaps are listed under "Implementation status" below.

Accepted, 2026-12-08. Refines the layer-5 row of ADR-011 section 6.1. Fits
ADR-040 (Accepted: engine homes), which keeps stepping and exploration in
`fsl_eval::simulation` and key encoding in `fsl-eval-kernel` (D-1 as
amended), and ADR-041 (Accepted: the `fsl-semantics` split).
Changes no verdict, code, cause, canonical byte or work accounting.

The zero-crossing and zero-cycle split target remains the goal. At audit head
eefc19b6, the measured reference counts are zero upward, zero sideways, and
the largest strongly connected component has seven modules. The open cycle
gap is distinct from those reference counts.

## Implementation status at audit head eefc19b6

The kernel boundary and zero-ratchet remain targets. Current gaps are:
`filament-checked/construct` is still enabled in kernel dev-dependencies and
`test-support`; FR-1051 classifies `fsl-eval-kernel` as Producer, not trusted
base; the active split ratchets are 16 upward references, 0 sideways
references, and 9 modules in cycles. The separate measurement at eefc19b6
found 0 upward references, 0 sideways references, and a largest SCC of 7
modules (266,942 of 269,014 lines); `#![deny(unused_crate_dependencies)]`
is absent; and `capture_vector`,
`policy` and `timed_window` remain in `fsl-eval` despite the automaton move
target. These facts do not relax D-2, D-5, D-7, D-8 or the K-cut goals. In
particular, the construct dev-dependency remains a gap, not an exception.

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
  encoding tree) in 9 files, `PlaceConstraint` in 2, `EncodingRefusal` and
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
- `fairness` names only `filament_walk::drop_children`.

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
| `fairness` | Source-free kernel | Moves to `fsl-eval-kernel`, with its `scc` (see "Fairness SCC" below) |
| `probabilistic` with `policy_budget.rs` | Source-free kernel after K-5 | Moves to `fsl-eval-kernel` (`policy_budget` names only `automaton`; `simulation` keeps using it from below) |
| `simulation` | Model-bound (stepping, model and protocol systems) | Stays. Stepping and exploration stay in `fsl_eval::simulation`, as ADR-040 D-1 decides, including its source-free search core (`explore`, `choice`, `discovery`, `trace`, `bounds`, `reduction`, `order`, `frontier`, `sample`). State keys and the canonical encoding tree are defined in `fsl-eval-kernel`, reached through `fsl_eval::simulation` (K-1, K-2) |
| `temporal` | Mixed: model-bound and package-bound today | Stays. Stage 2 candidate (D-6) |
| `hyper` | Model-bound | Stays |
| `smt` | Model-bound | Stays; its 272 free lines are not split off for size |
| `value` | Checker-bound: the S6a std reference adapter that implements `filament-eval`'s `CheckedClosure` | Stays. QSL-4412 repoints it from `fsl_semantics::source` to `filament_checked` |
| `execution`, `model_subject`, `fault`, `semantic_incomplete` | Model-bound or entry | Stay |

#### Fairness SCC

`fsl_eval::fairness::scc` (205 lines; `components`, `is_live`,
`live_components`, `Component`) is producer code and not in the trusted
base. FR-1051 B-12 admits only the fairness data types (`Constraint`,
`Obligation`, `Strength`, `FairnessError`, `Edge`, `EdgeLabel`, `Identity`,
`Vertex`, `LassoFairness`, `LoopStep`) and the C-2 constructors
`Vertex::new`, `Identity::new` and `LoopStep::new`, and says checker code
owns component traversal and fair-cycle refinement. The checker has its own
SCC in `fsl-replay/src/certificate/scc.rs`, which imports only those data
types; `fsl_eval::fairness::analyze` appears there only in a test. The
producer SCC's one caller is `fairness::refine`, so it moves with
`fairness` to `fsl-eval-kernel` and stays a separate copy there. It does not
join the producer SCC kernel of QSL-4385: that kernel's home is
`fsl-engine-kernel` (ADR-040), which `fsl-eval-kernel` cannot depend on.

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
| `PlaceConstraint` from `simulation/model/timed.rs` (K-3) | about 60 |
| Total | about 22,200 |

Its normal dependencies are exactly: `filament-exact`, `filament-canonical`,
`filament-semantic-value`, `filament-walk`, `filament-checked` (without
`construct`), `fsl-foundation`, `ix-trace-rs`, `serde`, `serde_json` and
`thiserror`. It names no `fsl-semantics`, `fsl-package`, `fsl-forms`,
`fsl-cst`, `fsl-eval`, `fsl-replay` or `filament-observation`. It uses
`std` (`std::sync`, `std::thread`; `key.rs` spills keys to a file).

Neither production nor development dependencies enable
`filament-checked`'s `construct`; only `fsl-semantics` may (FR-400-AC-1,
AC-3), and FR-400 routes test code that needs checked terms through the
checker. The earlier `fsl-eval-kernel` manifest enabled `construct` in a
dev-dependency, which was an implementation gap against this target. In that
snapshot, two inline test modules of `automaton` built checked formulas with
`filament_checked::construct::checked_formula` (`timed_window.rs` from
line 976, 4 tests; `timed_claim.rs` from line 2,291, 4 tests). This PR removes
that dependency: checker-built inputs feed the kernel's private oracle tests,
and `fsl-eval` integration tests exercise the checked public boundary. No test
is dropped.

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
| K-2 | `automaton/key.rs` and `temporal` name `EncodingRefusal`; `key.rs` has one function taking `&mut dyn ModelKeyBudget` and returning `ModelKeyError`: `StateKey::from_canonical_bytes_with_budget` (`simulation/key.rs:204`) | Move `key.rs` down; that one function becomes a free function in `simulation::model`, where its budget and error live, built on the kernel's public constructor `StateKey::from_canonical_bytes` and one new public read, the `Layout` of the private `StateKeyStorage` that the function charges. Its two callers change path: `fsl-eval/src/simulation/protocol.rs:5009` and `fsl-replay/src/shared_wire/state.rs:141` (a B-12 module). The function keeps its body, its work and reservation charges and their order |
| K-3 | `automaton/{timed_claim, timed_window}` name `PlaceConstraint` | Move `PlaceConstraint` down. It compares with `filament-checked`'s `ClockOp`: FSL holds no second checked type (FR-272-AC-10), so there is no mapping |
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
- every row that names a moved item names the kernel crate's defining
  path, and the item list in `arch-lint trusted-base` data changes with it:
  - B-5: state keys (`StateKey`, `EncodingRefusal`, key maps and sets) are
    defined in `fsl-eval-kernel`, reached through `fsl_eval::simulation`;
  - B-9: the position automaton data, the 20 native automaton state items
    listed under "Native automaton state data", and the discriminator
    `AUTOMATON_STATE_KEY_V1`;
  - B-10: the value type `fsl_eval::probabilistic::MonitorVerdict` of the
    locked-run mapping (the mapping `LOCKED_RUN_TERMINAL` stays in
    `fsl_eval::simulation::model`, B-6);
  - B-12: the 10 `fsl_eval::fairness` and 14 `fsl_eval::probabilistic`
    native interface items, and the C-2 constructors
    `fairness::graph::Vertex::new`, `fairness::graph::Identity::new` and
    `fairness::lasso::LoopStep::new`;
- the trusted set does not grow. The functions it already admits move with
  their types, unchanged: `Vertex::new`, `Identity::new`, `LoopStep::new`
  (B-12), and `Letter::from_bits`, `Letter::bits` and `Atom::index` (B-9).
  No other kernel function is admitted; `trusted-base` fails a checker file
  that names one, as it fails one that names an `fsl_eval::automaton`
  function today.

### D-6 Stage 2: the temporal monitor core

`temporal` stays in `fsl-eval` under this record. Its 14,084 lines without
a direct FSL reference depend on `facts` (names `fsl_package::CheckedNodeId`
and `checked_views`), `window` (names `fsl_semantics::source`), `letters`,
`outcome` and `engine` (name `simulation::model::ClauseOutcome`). Moving the
monitor core needs ports for checked-view facts and clause outcomes. It is
a separate decision, made after QSL-4412 and K-1 to K-5, on a census of
resolved references.

This placement decision concerns the FSL-native monitor core only. It does
not assign ownership of TL production/property automata. Under the QSL-5065
temporal architecture, TL formula production and evaluation remain in the TL
libraries, while `TemporalTrace` remains an independent FSL reading for
comparison and checking. If TL monitor or property automata are placed in a
separate AGPL layer above the permissive TL libraries, only the owner and
direct dependency/feature clauses for those automata and the FSL bridge
change: the FSL adapter calls the AGPL integration crate rather than linking
the automata from `tl-mltl` directly, and `fsl-command` wires that adapter
feature. Formula syntax and correspondence semantics remain unchanged. This
ADR's D-5 independent certificate checker and the semantics/comparison
requirements in FR-757, FR-931 and FR-932 do not.

### Temporal producer migration and retirement order

The migration SHALL proceed in this order:

1. Establish the shared checked graph/lowering boundary and remove the
   duplicate graph/lowering implementation.
2. Switch finite and infinite discrete batch paths to their qualified TL
   correspondences, including finite trace/history and exact lasso inputs
   where the selected correspondence admits them.
3. Switch stream progression to the qualified TL incremental path.
4. Move property automata to the selected property placement: the TL
   libraries' property API, or a separate AGPL adapter above those libraries.
   If the AGPL adapter is selected, route through its FSL-facing feature edge;
   if TL owns the property API, route through the direct TL edge. Both choices
   retain the same prepared boundary and no reverse dependency into FSL.
5. Switch fixtures and exceptions last, after qualification covers the prior
   steps.

Each migration stage SHALL advance only after parity evidence for that
stage's operation. Evidence SHALL cover the full layer-2 discrete execution
domain, including ordinary production cases outside FR-527's narrower public
correspondence admission; it SHALL not use the public finite and closed-past
lasso rows as the whole qualification population.

For the shared graph/lowering stage, evidence SHALL compare the checked graph
and typed formula handoff, including authenticated package, occurrence,
profile, clock and slot binding, atom-to-predicate mapping, and typed stops.
For the finite and infinite discrete batch stage, evidence SHALL compare the
complete batch product across finite and infinite paths: typed wire edition
and semantic correspondence, input trace/history or exact lasso, every
activation verdict, typed stops with original payload and priority, and
time/storage budget usage. For stream progression, evidence SHALL compare
incremental prefix/carry state and its complete typed outcomes across the same
domain. These stage gates SHALL not
require parity for a later operation before that operation is introduced.

Before property automata are retired, qualification SHALL compare the
complete model-by-property product over the full layer-2 domain and SHALL run
independent replay with TL producer behavior unavailable. A swapped atom, a
forged classification, a wrong package instance and a broken automaton SHALL
fail at their intended comparisons. Fixtures and exception switches stay
last, after all earlier stage-specific evidence passes.

`TemporalTrace` remains as the independent native checker/reference path after
producer removal. Each stage retains the authenticated prepare/feed boundary,
typed cells and host stops, independent FSL-supplied time and storage budgets,
batch/incremental/property entry points, and account-before-commit behavior
specified by FR-757.

### D-7 Order of pull requests

Order across the split records (the same text is in ADR-041):
QSL-4377, then QSL-4412, then the fsl-semantics cuts (QSL-4438), then the
fsl-eval kernel cuts (QSL-4439), because both edit
`fsl-eval/src/simulation/model*`. The population typed-identifier PR
(ADR-045) lands after QSL-4438. The fsl-package inversions (QSL-4441,
ADR-043) are independent but follow the ADR-039 stop rule: a cut that
needs a file another open PR changes waits.

Within this record:

1. QSL-4412 merges first: K-4 and `value` depend on where the checked
   temporal clause types live.
2. QSL-4438 (ADR-041's cuts) merges next. Its C-6 and C-8 caller edits are
   in `fsl-eval/src/simulation/model/input.rs` and `simulation/model.rs`,
   which K-1, K-2, K-3 and K-5 also edit.
3. Guard and cuts, one PR (QSL-4439): `spec/architecture/eval-split.toml`
   for `arch-lint crate-split`, ratchet at the measured count, then K-1 to
   K-5 inside `fsl-eval`. The ratchet ends at zero.
4. Extraction, one PR (QSL-4417): create `fsl-eval-kernel`, `git mv` the
   files, the re-exports in `fsl-eval`, its `layering.toml` row, its
   qualified-core entry, and the FR-1051 rows and trusted-base data of D-5.
   Path edits only, except the 8 automaton tests that need `construct`
   (D-2), which move and build their formulas through the checker.
5. Stage 2 (D-6), if the census supports it.

### D-8 Guards

| Boundary | Guard | Lands |
| --- | --- | --- |
| Kernel names no model, package or checker code, before extraction | `arch-lint crate-split spec/architecture/eval-split.toml` (the tool is owned by QSL-4435), ratchet only falls | QSL-4439 |
| The same, after extraction | Cargo, and a `layering.toml` row for `fsl-eval-kernel` with an exact normal list (D-2) | QSL-4417 |
| Producer and checker share no kernel function beyond those already admitted | `arch-lint trusted-base` with the D-5 rows and item data | QSL-4417 |
| No hidden `fsl-eval` path survives as a second definition | `fsl-eval` re-exports only; `#![deny(unused_crate_dependencies)]` in the kernel | QSL-4417 |
| Evaluator reads checked graph data only from `filament-checked` | FB-14 / T12-H; QSL-4412 adds the `one_checked_type` guard, and QSL-4446 extends T12-H to follow re-exports (FR-060) | QSL-4412 (guard), QSL-4446 (T12-H) |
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
- Fold `fairness::scc` into the producer SCC kernel of QSL-4385.
  Rejected: that kernel lives in `fsl-engine-kernel` (ADR-040), which
  `fsl-eval-kernel` cannot depend on.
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
