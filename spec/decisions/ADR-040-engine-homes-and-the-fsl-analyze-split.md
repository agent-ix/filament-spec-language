---
id: ADR-040
title: "Engine homes and the split of fsl-analyze by engine family"
type: ADR
relationships:
  - target: ix://agent-ix/filament-spec-language/ADR-039
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-029
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-1051
    type: depends_on
---
# ADR-040: Engine homes and the split of fsl-analyze by engine family

## Status

Accepted; the split is carried out. The current crate map is the README `## Crates` section; the open gaps are listed under "Implementation status" below. Under D-9 the FR-650 plan-certificate check stays in `fsl-engine-plan`.

Accepted, 2026-12-08. Amends the layer-A row of ADR-011 section 6.1 (D-2a),
the `[[crates]]` map of ADR-039 for the replay checkers named in D-4, and
ADR-039 criterion 3 for this split (D-10). Changes no verdict, code, cause,
certificate byte or work accounting.

The crate placements below describe the target. The settlement modules listed
in Context that remain under `fsl-analyze` are unresolved moves, not evidence
that the target has been met.

The accepted residual cycles in the engine-homes graph remain an open gap.
The evidence recorded in `spec/architecture/engine-homes.toml` is nine
modules in cycles; this is residual work, not a revised target or permission
to retain cycles. The corresponding `eval-split.toml` evidence records 16
upward references and nine modules in cycles. These counts do not establish
that the zero-crossing and zero-cycle goals have been met, and this record
does not add a cycle allowance.

## Implementation status at audit head eefc19b6

The target placements remain unchanged; the following are open implementation
gaps. Engine-family crates do not depend on `fsl-monitor`, and `fsl-monitor`
has a normal dependency on the `fsl-replay` facade, contrary to D-2a's stated
path. The protocol adapter inventory in D-2 omits `project.rs`, `realize.rs`
and `recording.rs`; the current engine-homes rows classify only the listed
files and do not make the omission disappear. The settlement move is also
incomplete: `fsl-analyze` retains settlement files and the recorded 73-line
allowance. D-9's named `fsl-engine-plan` checker placement is an allowed
exception, not evidence that the move is complete. D-10's widened-item list
is absent from `engine-homes.toml`; its facade, visibility and test-support
goals remain constraints. The test-support fixture gaps below and residual
cycles are not accepted changes to those goals.

## Context

An engine has four parts: the search kernel it steps and explores with, the
engine with its item adapter, the certificate checker and replays that judge
its output, and the settlement map that turns its outcome into a terminal
record. Today these parts are spread over three crates, and two of them use
the same module names. Measured on `main` at `b60f2eba5c` (file lines,
including test files inside `src/`; inline `#[cfg(test)]` modules are not
separated):

- `fsl-analyze/src` holds 280,138 lines in one crate: `analyze` 81,945,
  `exact_probabilistic` 60,276, `model_check` 50,346, `protocol_analysis`
  27,495, `zone_check` 21,959, `statistical` 11,190, `plan_search` 5,457,
  `provider` 3,561, the five `monitor*` modules 8,501, `contract_check` 2,279,
  `plan_source` 2,155, `plan` 1,563, `schedulability` 977, `value_check` 804,
  `task_admission` 740, and smaller ones. Its `tests/` hold 373,750 more.
- Seven module names exist in both `fsl-analyze` and `fsl-replay`:
  `model_check`, `protocol_analysis`, `statistical`, `exact_probabilistic`,
  `value_check`, `contract_check` and `monitor_plan`.
- The engine families refer to each other inside `fsl-analyze`. A text
  search of `crate::` paths in shipped files (re-exports and `super::` paths
  not resolved, so a lower bound) finds 116 references between the planned
  crates of D-2; 104 of them point sideways or upward (table under D-6).
- Shared producer machinery sits inside one engine: other engines take the
  retained graph, the SCC kernel, reduction admission, the fair walk and the
  untimed refinement kernel from `model_check` (`graph.rs`, `scc.rs`,
  `product.rs`, `reduce.rs`, `fair_walk.rs`, `fair_summary.rs`,
  `false_extension.rs`, `scripted.rs`, `instance_end.rs`,
  `refinement_kernel/`; 10,936 lines).
- Engines name the adapter layer above them: `EngineBounds`,
  `analyze::accounting`, `checked_model_subject`, `ClaimItem` and the
  request limit `RecordingCompensationLimits` are defined in `analyze` and
  named by `model_check`, `zone_check`, `statistical` and
  `protocol_analysis`.
- ADR-029 (References) says the engine owns no settlement map; its
  certificate checkers and its settlement map sit in layer 6. `fsl-analyze`
  still holds settlement maps: `zone_check/settle.rs` (806 lines, FR-235),
  `exact_probabilistic/settle.rs` (349, one half of FR-203; the other half
  is `fsl-replay/src/exact_probabilistic.rs`), and the `settle` functions
  of `value_check` and `contract_check`. Shipped `fsl-analyze` code names
  `TerminalValue` on 181 lines in 21 files (text search).
- `plan_search/certificate.rs` holds the FR-650 certificate writer and its
  checker in one file. The checker (`check`, line 321) is called with the
  producer's own `PlanRules` object (`plan_search.rs:2484`), so goal,
  policy and objective are evaluated by the code that produced the plan.
  FR-282's checker table does not list it and FR-1051 does not class it.
- The producer SCC kernel `model_check/scc.rs` (313 lines) has three
  producer copies (`model_check/state_graph/decide.rs`,
  `zone_check/divergence.rs`, `exact_probabilistic/elapsed_region.rs`), one
  kernel serves the checker (`fsl-replay/src/certificate/scc.rs`, 2,519 lines), and
  `fsl_eval::fairness::scc` serves the fair-SCC refinement. QSL-4385 and
  QSL-4386 own those; this record gives them homes only.

## Decision

### D-1 The home of each part of an engine

| Part | Home | Rule |
| --- | --- | --- |
| Stepping and exploration | `fsl-eval::simulation` (core) | Transition systems, steps and finite exploration (FR-101): the parts both a producer and a checker may call (FR-1051 B-5 to B-7). It holds no decision procedure of an engine. |
| State key encoding | `fsl-eval-kernel` (ADR-042) | `StateKey`, `Enc` and the canonical encoding tree are defined there and reached through `fsl_eval::simulation`. |
| Shared producer machinery | `fsl-engine-kernel` (new, layer A) | Code that two or more engine families call and no checker calls: the retained graph, the one producer SCC kernel, products, reduction admission, fair walks, the untimed refinement kernel, the native instance fold and record selector (`instance_records`), and the engine-facing vocabulary (`EngineBounds`, work accounting, `checked_model_subject`, `claim_family`, `fault`, `extent_failure`). |
| Adapters moved out of `fsl-command` | `fsl-analyze` (A3) | ADR-043 moves plan search, refinement transfer and TL lowering out of `fsl-command`. They name `fsl_analyze::analyze` and settlement types, so they are adapters and go to A3, never into an engine crate. ADR-043's author decides, module by module, whether any of them is pure orchestration and stays in `fsl-command`. |
| Engine | one `fsl-engine-<family>` crate per family (new, layer A) | The search, the certificate and counterexample writers, the engine's own request and limit types, and its provider manifest. It names no settlement vocabulary and no other family. |
| Item adapter | `fsl-analyze` (layer A, top) | Request and document decoding, the item adapters (`analyze/*_item.rs`, `analyze/exact.rs`), dispatch across engines, `EngineReport`, the provider and the analyze result document. The only producer crate that names more than one family. |
| Engine outcome type | `fsl-replay-base` (ADR-039 rank 0) | The type a settlement map reads: as ADR-018 LA-3 already does for EN-1's `ModelCheckOutcome`, every family's outcome, stop and refusal types that settlement reads live in the core. |
| Certificate checker and replay | `fsl-replay-certificate-check` (ADR-039 rank 2) | Every file FR-1051 classes as checker code, including the replay checkers in `model_check`, `refinement` and `contract_check` (D-4). |
| Settlement map | `fsl-replay-settle` (ADR-039 rank 4) | Every map from an engine outcome to an FSpec FR-331 terminal record, for every family (ADR-029). |

Settlement may know the crate that issues a completion, for the completion type only; the two authorized exceptions are `fsl-replay-settle` to `fsl-engine-protocol` and `fsl-engine-arms`, whose algorithms settlement does not call.

A producer and an independent checker share no decision code (ADR-026 CF-6,
ADR-028 CE-7, FR-1051). The kernel crate is producer code: a checker never
names it, and the checker keeps its own SCC and graph code.
`fsl_eval::fairness::scc` is not folded into the producer SCC kernel:
`fsl-eval-kernel` cannot depend on layer A, and FR-1051 B-12 names fairness
items that the checker reads.

### D-2 Crates of the producer side, and their ranks

A crate may depend only on crates of a lower rank and on the core.
Equal-rank crates have no edge between them.

| Rank | Crate | Takes from `fsl-analyze/src` | Lines |
| --- | --- | --- | --- |
| A0 | `fsl-engine-kernel` | the ten `model_check` files listed in Context; `analyze/accounting.rs` and the vocabulary named in D-1; `claim_family`, `fault`, `extent_failure`; `exact_probabilistic::model_constraints` | about 11,600 |
| A1 | `fsl-monitor` | `monitor`, `monitor_session`, `monitor_entries`, `monitor_plan` (FR-251 runtime monitors, which protocol recording assessment reads) | 6,366 |
| A2 | `fsl-engine-explicit` | EN-1 to EN-3: the rest of `model_check` (check, liveness, hyper, refine, state graph, digital clocks, quotient, SMT handoff) | 39,410 |
| A2 | `fsl-engine-probabilistic` | EN-5: `exact_probabilistic` without `settle.rs` | 59,927 |
| A2 | `fsl-engine-zone` | EN-6 and EN-7: `zone_check` without `settle.rs`, `schedulability`, `task_admission`, `tie_rule` | 23,017 |
| A2 | `fsl-engine-statistical` | EN-4: `statistical` without `provider` | 11,190 |
| A2 | `fsl-engine-protocol` | ADR-036: `protocol_analysis` without its adapter files | 22,145 |
| A2 | `fsl-engine-plan` | FR-650: `plan_search` and the required producer operation interface in `plan_source`; native reader bindings remain in the analyzer | 7,612 |
| A2 | `fsl-engine-arms` | the `value-validity` and `operation-contract` arms: `value_check`, `contract_check`, without their `settle` functions | 3,083 |
| A3 | `fsl-analyze` | `analyze`, `provider`, `plan`, `step_simulation`, `monitor_root`, `statistical/provider.rs`; native plan reader, step and stop bindings in `plan_adapter`, `plan_search` and `plan_source`; and the protocol adapter files `protocol_analysis/item.rs`, `conformance.rs`, `recording_workflow_bindings.rs` | about 94,800 |

Line counts are of today's files and move with them; the A0 and A3 totals
are estimates because a few items move by item, not by file. Every crate is
under 100,000 lines, the ADR-039 target.

Dependency direction, top to bottom:

```
fsl-command, fsl-inspect, filament-driver
  -> fsl-analyze (A3: adapters, document, dispatch; facade paths)
       -> fsl-engine-explicit | -probabilistic | -zone | -statistical
          | -protocol | -plan | -arms                        (A2, no edges between)
            -> fsl-monitor (A1)
              -> fsl-engine-kernel (A0)
                -> core: fsl-replay-base (rank 0), fsl-eval, fsl-route,
                   fsl-package, fsl-semantics, fsl-foundation
  -> fsl-replay (facade), whose settle crate calls its checker crate
```

The FR-650 plan producer uses the existing difference-bound matrix operations
in `fsl-engine-kernel` for dense-time coverage. Its independent certificate
checker reconstructs coverage using its own zone algebra. [The QSL-4475 timed
design review](https://linear.app/agent-ix/issue/QSL-4475#comment-214c238d)
records the distinction.

The independent event-position plan reader carries an undefined atom's exact
position and original cause in `UndefinedEvaluation`. FR-1051 B-12 admits
this outcome data. The checker owns window interpretation and final-state
stutter. Its zone adapter converts the original unit reservation refusal to
the native-key denial locally.

The independent weighted plan checker reads native guards, clock lineage and
exact arithmetic for one original draw through the single FR-1051 B-13
operation `native_weighted_draw_regions`. The checker builds positive-draw
obligations, partitions timestamp cells and checks complete support using its
own zone algebra. FR-1051 B-9 continues to govern temporal translation.

`fsl-analyze` reaches the checkers only through settlement and the
check entries FR-1051 lets producer code name. Engine crates and the kernel
depend on `fsl-replay-base` only within the replay split. The eight engines
of D-2 may depend on that base where their existing layering row permits
the dependency kind; this permission does not extend to other outside
consumers. They may not depend on the `fsl-replay` facade or a higher replay
split crate through a normal, development or build dependency, including an
optional, target-specific, renamed or workspace-inherited declaration.
Normal permission also permits development use; build permission remains
separate. Source references resolve to their defining owner: a facade alias
does not make higher behavior base vocabulary. Native reader, replay and
encoding operations that remain higher are bound by the analyzer through
the producer's required operation interfaces; evidence construction and
settlement stay with their higher owners. This is the target
boundary; its completion requires the resolved dependency and feature
checks and the actual test registrations, not textual import absence.

**The protocol arena edge is cut, not accepted.** Today
`fsl-analyze/src/protocol_analysis/realize.rs:38` and
`model_check/refinement_kernel/step_view.rs:24` name
`fsl_replay::protocol_analysis::arena`, which ADR-039 maps to the replay
engine rank (3). If that edge stayed, the protocol engine and the kernel
would pull rank 3 into their builds, and through it the checker crate, and
so would every engine that uses the kernel. The cut: `protocol_analysis::arena`
(1,527 lines) and the protocol analysis type modules it reads
(`protocol_analysis.rs`, `strategy.rs`) move to the replay base rank. FR-1051
B-12 already lists `protocol_analysis` among the replay result-data type
items. The arena's error type wraps `ReplayRefusal` (`execute.rs:297`, engine
rank) and `CauseCodecError` (`result/wire.rs:56`, settle rank), so those two
types move down with it. This cut belongs to the replay lane's ADR-039
series (QSL-4407). Until it lands, the plan file records both edges as the
only allowed temporary edges to rank 3.

### D-2a Amendment to ADR-011 layer A

ADR-011 section 6.1 orders layer A as `analyze` < `plan` < `monitor`. This
record changes that to `fsl-engine-kernel` < `fsl-monitor` < engine families
< `fsl-analyze`. The runtime monitor library moves below the engines because
protocol recording assessment (FR-895, `protocol_analysis/recording.rs`)
calls `monitor::monitor` with `MonitorRequest` and `MonitorLimits`: 12
references, which would point upward if monitor stayed on top. The
offline-monitor entry `monitor_root` and the FR-753 plan coordinator `plan`
stay in `fsl-analyze`, so the monitor entry is still above the dispatch, as
ADR-011 has it. The `monitor` -> `analyze::refusal_document` references (3)
are cut by moving that item to the kernel (D-6). The ADR-011 row is
rewritten in the PR that creates the crates.

### D-3 Mirrored module pairs and their owners

| Name | `fsl-analyze` (lines) | `fsl-replay` (lines) | Decided owner |
| --- | --- | --- | --- |
| `model_check` | 50,346 | 43,757 | Engine: `fsl-engine-explicit` (39,410) and `fsl-engine-kernel` (10,936). Replay side by FR-1051 class: outcome, counterexample, item, identity and limit types to base (5,331); `replay`, `finite_hyper_replay`, `hyper_replay`, `refinement_replay`, `graph_replay`, `graph_hyper`, `graph_evidence_read`, `race_replay` to the checker crate (28,663); the seven `*settle` and `step_safety` files to settle (7,990); `trace_engine`, `digital_state_graph`, `smt_query`, `hyper_smt_query` to the replay engine rank (1,773) |
| `protocol_analysis` | 27,495 | 7,368 | Engine: `fsl-engine-protocol` (22,145); adapter files to `fsl-analyze` (5,350). Replay side: `settle.rs` (98) to settle; `arena.rs` and the type modules it reads to base (D-2); the rest stays in the replay engine rank as ADR-039 maps it (D-5) |
| `exact_probabilistic` | 60,276 | 821 | Engine: `fsl-engine-probabilistic` (59,927). Both halves of the FR-203 map, `exact_probabilistic/settle.rs` (349) and `settle_exact_prob_build_issue`, go to settle; `ExactProbBuildIssue` and `ExactProbBuildRecord` stay in base |
| `statistical` | 11,190 | 3,082 | Engine: `fsl-engine-statistical` without `provider.rs`; that provider integration stays in `fsl-analyze`. Replay side: `settle.rs` (1,381) to settle; `claim` in base; the result types and the sampled-witness replay stay in the replay engine rank (FR-1051 puts `statistical/**` out of scope) |
| `contract_check` | 2,279 | 2,707 | Engine: `fsl-engine-arms`, its `settle` function to settle. Replay side: checker crate (FR-1051 checker code) |
| `value_check` | 804 | 1,358 | Engine: `fsl-engine-arms`, its `settle` function to settle. Replay side: stays in the replay engine rank (FR-1051 producer code; the one S6a evaluation of an assignment) |
| `monitor_plan` | 645 | 840 | Producer: `fsl-monitor`. Replay side: the monitor-plan contract types stay where ADR-039 maps them |

After the split no crate holds two roles under one name: the crate name
says the role, and the module name keeps the engine's name. No module is
renamed for its own sake.

### D-4 Amendment to ADR-039

`replay-split.toml` maps `model_check`, `refinement` and `contract_check` to
the engine rank. Their checker-code files (D-3, and `refinement.rs`,
`refinement/**`, 11,850 lines) move to the `certificate` rank, so each crate
holds one FR-1051 class. `protocol_analysis::settle`, `statistical::settle`
and the `settle_exact_prob_build_issue` item move to the `settle` rank. The
checker files name `crate::execute` 13 times and `crate::protocol_analysis`
twice (text search), which become upward references; FR-1051 B-11 already
classes the named `execute` items as replay service types, so they move down
to the spine or base rank. The replay lane applies this remap in its cut
series (QSL-4407); the ratchet is re-measured in the same change.

The move of `model_check/replay/**` depends on the package re-emission cut.
`fsl-replay/src/model_check/replay/identity.rs` emits and reads the package
itself: `emit_checked_for_analysis_with_cancel` (line 38),
`source_emission_operation(..)` with `emit_for_analysis` (line 41) and
`read_import_view` (line 244). `certificate/automaton/subject_context/reading.rs`
(lines 64 and 92) already does the same from the certificate rank. Under the
revised ADR-043, certified items carry the emitted package bytes, and the
checker crate depends only on the package base and reader crates. These
sites move with that cut (QSL-4442, agreed on QSL-4425). The D-4 remap of
these files lands after it, or in the same ADR-039 series change, so that
the certificate crate's `layering.toml` row never names the package writer.

### D-5 Sites that stay, with the reason

- `protocol_analysis/realize.rs` stays in `fsl-engine-protocol`. The PA-19
  closure walk (`Game::walk`, line 1084) is part of the realizability
  decision, protocol analysis has no FR-282 checker and settles
  `uncertified` (FR-1051 "These six paths"), and ADR-036 shares the arena
  reading (`fsl_replay::protocol_analysis::arena`) between the engine and
  its PA-20 replay arm on purpose; the arena moves to the replay base rank
  (D-2), where both can read it. `replay_counterexample` (line 886)
  already calls the replay arm. `replay_strategy` (line 844) has test
  callers only and becomes `test-support`.
- `zone_check/certificate.rs`, `live_certificate.rs`,
  `task_certificate.rs` and `model_check/hyper/certificate.rs` write
  certificates; writers are producer code and stay.
- The recorded shared-semantics rows of FR-1051 (S-1 to S-12) stay where
  they are; QSL-4067 removes them. This record moves none of them.

### D-6 Cuts before extraction

The extraction needs zero crossings. The measured crossings (text search,
lower bound) and how each is cut:

| From -> to | Count | Cut |
| --- | --- | --- |
| protocol -> analyze | 36 | `RecordingCompensationLimits` and the request types it reads move into the engine; document references move up with the adapter files |
| protocol -> monitor | 12 | allowed downward edge (A2 -> A1) |
| statistical -> analyze | 9 | `reference_output`, `claim_identity`, `on_each_has_instance` move to the kernel or the engine takes them as input |
| explicit -> analyze | 8 | `EngineBounds`, `accounting`, `checked_model_subject` move to the kernel |
| zone -> analyze | 7 | `is_replay_materialization_failure`, `copy_replay_documents` move to the kernel |
| probabilistic -> analyze | 6 | `reference_output` items move to the kernel |
| zone, probabilistic, statistical, protocol -> explicit | 11 | names re-exported from kernel files resolve to the kernel; `ModelCheckRefusal::Fault` and `protocol_certificate_request` move to the kernel |
| explicit -> probabilistic | 3 | `model_constraints` moves to the kernel |
| probabilistic -> zone, statistical -> probabilistic | 6 | the shared item moves to the kernel |
| explicit -> zone, explicit -> arms, zone -> arms | 3 | manifest constants and `select_contract` move to the kernel |
| arms -> analyze | 3 | the `analyze` items the arms read move to the kernel |
| monitor -> analyze | 4 | `refusal_document` moves to the kernel; `monitor_root` stays in A3 |
| kernel -> any | 8 | the referencing items stay in their engine |

The guard tool of D-7 replaces these text counts with resolved ones before
the first cut.

### D-7 Guards, one per boundary

The guard tool is the one tool every split record uses:
`arch-lint crate-split <plan file>`, generalised from today's
`replay-split` by QSL-4435. `replay-split.toml` is one of its plan files.
This record adds the plan file `spec/architecture/engine-homes.toml`. The
extra rules below are tables in that plan file, not separate subcommands.

| Boundary | Guard | When it lands |
| --- | --- | --- |
| kernel / families / adapter (A0 to A3) | `arch-lint crate-split spec/architecture/engine-homes.toml`: crate map, ranks and a `[ratchet]` that may only fall. After extraction, Cargo itself and one `layering.toml` row per crate (FR-059-AC-12 to AC-15) hold it | before the first cut |
| producer / checker | `arch-lint trusted-base` (FR-1051): it fails on a workspace crate in no class, so each new crate joins the producer row of `trusted_base/data.rs` in the PR that creates it. Engine-crate and kernel rows in `layering.toml` list neither `fsl-replay-certificate-check` nor `fsl-replay-settle`, nor the replay engine rank once the arena cut (D-2) lands | with each crate |
| engine / settlement | a settlement-vocabulary table in the plan file: shipped code of an `fsl-engine-*` crate names no item of FR-1051 settling code and none of `TerminalValue`, `ResultLabel`, `SettlementBasis` or `Certification`; zero from the start. The count in `fsl-analyze` (181 lines in 21 files today) is a ratchet | with QSL-4411 |
| mirrored names | an owner table in the plan file: each name of D-3 maps to its crate and role, and a module of that name in another crate fails | with the extraction |
| SCC kernels | QSL-4385's guard (no producer SCC routine outside the kernel), re-pointed to `fsl-engine-kernel`; QSL-4386 on the checker side | with those tickets |

### D-8 Order of pull requests

Across records: QSL-4377, QSL-4412, the fsl-semantics cuts (QSL-4438), then the fsl-eval kernel cuts (QSL-4439); the population typed-identifier PR lands after QSL-4438; ADR-039 stop rule applies to overlapping files.

For this record:

1. QSL-4435: `arch-lint crate-split`; this record adds only its plan file
   `engine-homes.toml` with the measured ratchet and the tables of D-7.
2. QSL-4385: one producer SCC kernel.
3. QSL-4411: settlement out of the engines (D-1, D-3) with the outcome types
   they read; the FR-650 checker per D-9.
4. QSL-4440: cut series to zero crossings, in-crate moves only (D-6).
5. QSL-4419: one extraction PR. Path-only moves, the manifests, the
   `layering.toml` and trusted-base rows, the facade with its surface file,
   the ADR-011 row (D-2a), and the tests: about 77,000 test lines name one
   family only and move with it; the rest stay with `fsl-analyze`.
6. Replay side, in the replay lane's ADR-039 series (QSL-4407): the D-4
   remap after the re-emission cut (QSL-4442), and the arena cut (D-2).
   Steps 5 and 6 are independent, except that the temporary arena edges
   stay in the plan file until the arena cut lands.

### D-9 The FR-650 plan certificate checker

`plan_search::certificate::check` goes to `fsl-replay-certificate-check`
with its own reading of goal, policy and objective over the checked package.
That is new checker code, not a move: it needs an FR-282 table row and
FR-1051 classes, and its verdicts must match today's on the existing tests.
Until it lands, `check` stays in `fsl-engine-plan`, its documentation
stops calling it a core checker, and the settle rule records it as the one
named exception with its ticket (QSL-4411).

### D-10 Facade and visibility

`fsl-analyze` keeps its whole root surface: the 21 `pub mod` paths and the
root items (`read_package_refinement`, `CATALOG_PAIRS`) of `fsl-analyze/src/lib.rs`.
They are `pub use` lines of the moved modules, the facade form ADR-039
allows, extended to `fsl-analyze`. No lower crate depends on `fsl-analyze` to
recover a path. Consumers of
`fsl_analyze` paths on main today:

| Consumer | Modules named |
| --- | --- |
| `fsl-command` | `analyze`, `model_check`, `monitor`, `monitor_session`, `plan`, `plan_search`, `plan_source`, `protocol_analysis`, `provider`, `value_check`, `read_package_refinement` |
| `fsl-inspect` | `model_check` |
| `fsl-conformance` | `analyze`, `exact_probabilistic`, `model_check`, `monitor`, `monitor_plan`, `monitor_root`, `provider` |
| `fsl-bench` | `analyze`, `model_check`, `provider`, `statistical`, `zone_check` |
| `xtask`, `tools/` | `analyze`, `exact_probabilistic`, `model_check`, `monitor_root`, `protocol_analysis`, `provider` |
| root `tests/` | `analyze`, `model_check`, `monitor_root`, `plan_search`, `protocol_analysis`, `provider`, `schedulability` |
| `filament-driver` | `analyze`, `monitor_root`, `provider` |
| `filament-contract-codegen` | `analyze`, `model_check`, `provider`, `value_check` |
| Contract IR test crate `tests/conformance_fsl_ir1384` | `monitor_root` |
| `filament-integration` | `monitor_root` |

The `fsl-bench` crate may name `fsl-engine-explicit` only through its optional
`engine-probe` feature. That feature reads the explicit engine's benchmark
counters; the ordinary benchmark build does not enable it. This dependency is
a benchmark probe path, not a runtime dependency of the product layers.

ADR-039 criterion 3 ("no visibility widens") is amended for this split. An
item that is `pub(crate)` today becomes `pub` only when the extraction puts
its definition and a user in different crates: for example
`component_groups`, `try_component_groups`, `false_extension_rejects`,
`apply_guarded` and `model_constraints` in the kernel, and `stop_cause` and
`undecided_cause` in the zone engine. The kernel files hold 125
`pub(crate)` or `pub(super)` items today (text search), and only those named
across a new crate boundary widen. The plan file lists each widened item,
and the extraction PR's review checks the list. The root surface of
`fsl-analyze` does not change.

For the engine-to-base boundary, `fsl-engine-probabilistic` may add one
whole-scenario test entry behind its existing `test-support` feature. That
feature is off by default and enabled by no production dependency, as the
feature guard must verify. The entry takes and returns only already-public
types, exposes no private type, helper or constructor, and changes no
existing visibility. Its private assertions stay inside the engine;
`fsl-analyze` hosts the named cases and supplies the real
`ProbabilityOperations` and encoder calls, without copying or including
source, adding a development back edge or adding a guard allowance. The
independent high-risk review checks the signature against these constraints.
This producer test entry grants no test surface or visibility widening to
`fsl-replay`, `fsl-replay-base` or `fsl-replay-spine`; checker evidence and
trusted-base construction authority remain unchanged. Unsplittable producer
algorithms retain their engine home.

The current workspace also defines `fsl-replay-spine`'s `test-support`
feature, which is off by default and enabled by no production dependency. Its
Cargo feature also forwards test-support features to the base and package
crates. Fixture operations run the real spine path and `Prepared` is opaque,
but the surface does not meet the no-spine-test-surface target: the feature's
implementation spans `spine.rs` (including the entry at line 1379),
`source_fixture.rs` and `timed_fixture.rs`, rather than one module. In
addition, `Prepared::check` accepts unchecked declarations and a caller
`CheckMode`; the feature enables 19 older visibility widenings, a gated probe
re-export and `CallableSelection::replace_fixture_key`; and
`run_spine_with_temporal_selections_and_execution_points<W>` also takes
caller-selected modes. These are implementation gaps, not a test-support
exception, a new cap or acceptance of caller-selected authority. This note
records only these evidenced gaps and does not claim a complete inventory of
the wider visibility table.

## Consequences

- Each engine family builds and tests alone; a change to EN-5 no longer
  rebuilds EN-1, and none rebuilds the core.
- The only crate that names several engines is the adapter crate.
- Settlement for every family lives beside the checkers in the core, as
  ADR-029 states, and the engine crates cannot reach it.
- Layering policy gains one row per new crate in the PR that creates it.
- Inline unit tests that load fixtures from `fsl-analyze/tests/it` through
  `#[path]` modules (`counter`, `units`, `timed_world`, `timed_hand_models`,
  `zone_search`) need those fixtures in a test-support crate before the
  extraction.

## Alternatives Considered

- One `fsl-engines` crate beside a thin `fsl-analyze`. Rejected: about
  190,000 lines in one crate, so no family builds or tests alone.
- Engines into `fsl-eval`. Rejected: engines are outside the qualified core
  (ADR-029 CB-2, CB-3), and the trusted base would grow by every engine.
- Each engine with its checker and settlement in one crate. Rejected:
  producer and checker would share a crate and its private code (CF-6,
  CE-7, FR-1051), and the checkers would leave the core (CB-2).
- Item adapters inside the engine crates. Rejected: `EngineReport` names
  every family's record, so it would form a cycle or need an enum above all
  families anyway.
- Shared machinery left in `fsl-engine-explicit`, with other families
  depending on it. Rejected: four families would rank above EN-1 for 11,000
  lines of shared code, and EN-1 changes would rebuild them all.
- Smaller crates inside EN-1 (hyper, liveness, refinement). Rejected for
  now: that splits by size, not by owner.
- Renaming the mirrored modules. Rejected: the crate name carries the role,
  and renames add churn with no change of ownership.
