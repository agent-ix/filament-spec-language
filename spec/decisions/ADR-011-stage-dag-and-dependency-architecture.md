---
id: ADR-011
title: "FSL stage DAG and crate/module dependency architecture (ARCH-10)"
type: ADR
relationships:
  - target: ix://agent-ix/filament-spec-language/ADR-010
    type: depends_on
  - target: ix://agent-ix/filament-specification/AD-016
    type: depends_on
  - target: ix://agent-ix/filament-integration/IT-010
    type: relates_to
  - target: ix://agent-ix/filament-spec-language/ADR-012
    type: relates_to
  - target: ix://agent-ix/filament-spec-language/ADR-013
    type: relates_to
  - target: ix://agent-ix/filament-spec-language/ADR-029
    type: relates_to
---
# ADR-011: FSL stage DAG and crate/module dependency architecture (ARCH-10)

## Implementation status at audit head eefc19b6

The design goals in this record remain in force. This status note records
where the retained layer description no longer matches the extracted crate
graph; it does not authorize new edges or change stage ownership.

- Sections 6.2, 7, 8, 9 and 10 were removed in 3dc0827953, while references
to them remain. Those references are historical links to missing text; the
associated DAG and bypass goals remain requirements, not verified facts.
- The layer-6 table does not enumerate the replay engine, clause, settle,
outcome or planner crates; the semantics member crates; package base/read/write;
eval-kernel; the arms and probabilistic engines; or export, qualification,
conformance and bench. ADR-039 through ADR-043 refine those placements. The
ADR-011 table itself remains incomplete for the current crate graph.
- The layer-6 prose still assigns clause execution and protocol settlement to
the facade, although those have member-crate owners. Treat that prose as a
stale implementation description; the facade boundary goal remains.
- The prohibition on layer-A dependencies on `fsl-command` conflicts with the
`fsl-analyze` dev-dependency used under `test-support`. This is an unresolved
policy/manifest discrepancy; it does not approve a production dependency.
- The root has no `fsl-hybrid-reference` or `fsl-jit` dependency, while
`xtask` has a normal `fsl-jit` dependency. The current edges differ from the
layer-H/X dependent lists and remain unresolved against this decision.
- The command row omits normal manifest edges to `fsl-export`,
`fsl-package-base`, `fsl-model-intake`, `fsl-analyze` and `fsl-replay`. The
row is incomplete; no new dependency direction is inferred here.

## Context

#209 asks for the legal compilation and execution stages of FSL V1, what each
stage edge preserves, the refusal and bypass rules, CLI orchestration, and the
target crate and module dependency graph with extraction criteria.

Inputs, used as given and not reopened:

- **ADR-010** (observed baseline). Its §2 and §3 are the current stages and
  dependencies. Its §9 routes 19 findings to #209: OBS-001, 002, 007, 008, 009,
  010, 011, 015, 016, 028, 029, 030, 031, 036, 037, 038, 039, 040 and 041. It
  also names #209 as a secondary owner of OBS-005, OBS-017 and OBS-034. This
  record cites ADR-010 items as `ADR-010 OBS-nnn` and lanes and stages as
  `ADR-010 A4`, `ADR-010 lane B` and so on.
- **FSpec AD-016** (accepted, `agent-ix/filament-specification`
  `spec/assurance/AD-016-semantic-family-extension-path.md`). Its seven arrows,
  crate graph, replay ownership, Shared-type strategy and six owner decisions
  are binding. This record places the FSL-internal stages
  and modules around those arrows. Where AD-016 marks a cell `OPEN — decided in
  WP<n>`, this record leaves it open unless the cell is an FSL-internal module
  placement, which #209 owns. AD-016 records four types named
  `CheckedPackage`, and its Owner decision 6 defers renaming them.
- **Sibling Layer 1 tickets.** #210 decides family extension contracts, dispatch
  and capability selection. #211 decides canonical types, identities,
  conversions and versions. #229 aligns FSL's `Capability` specification with
  the #134 vocabulary (agent-ix/filament-specification#134 widens FR-290). ADR-012
  (#210, FSL PR #234) is the family-contract record this one pairs with. #225
  decides lifecycle and CLI orchestration. This record names the question it
  hands to each one and decides none of them.
- **agent-ix/filament-contract-runtime#53.** On RT origin/main
  (2026-09-18) no Kani harness reaches RT `src/exact/`. The RT proof gate
  compiles 11,519 lines of it and discharges zero propositions over them: the
  code compiled under Kani and the obligation count did not move. This is the
  same instrument-honesty defect as ADR-010 OBS-028.
- **agent-ix/filament-contract-ir#140.** IR FR-031's Behavior sentence and
  FR-031-AC-3 name native `runtime::execute` as the replay executor, which
  AD-016 arrow 7 rules out. IR PR #138 rewrites FR-031's Status section only.
  agent-ix/filament-contract-ir#140 amends the Behavior sentence and AC-3 and
  removes `replay_with_native_runtime`.
- **Owner ruling, 2026-09-19: skeleton first.** A skeleton build runs in
  parallel with Layers 1 and 2. It carries one Boolean clause from contract to
  Contract IR, to a CG-emitted crate, to a `cargo kani` proof, to an injected
  violation, to a counterexample, and to native replay with the same verdict,
  green in CI. §1.1 places it.

Implementing tickets. This record names them as the changes that realize its
decisions. It does not design their content.

| Ticket | Realizes |
|---|---|
| #222 | Boundedness design: temporal, trace and unbounded-request architecture on the stage edges |
| #213 | Implementation of canonical identity, typestate, outcome, provenance, bound and `Capability` value types that the stage outputs carry |
| #185 | The only capability registry and router: the FSL `route` module (§6.1) |
| #231 | Typed proof-result, witness and replay envelopes on E8 and E9 |
| #214 | As a `Value` family implementation ticket, the widening of the layer-6 `replay` facade for that family (ADR-013 TK-01) |
| M-3a, M-3b | The S2 forms producer: the `forms` core (M-3a) and each family's parsed-form type (M-3b) |
| M-5 | The check/evaluate split for function application (M-5) |
| #215 | The backend direction and API-surface checks (T-12) |
| #216 | The single checked-package gate (Layer 2) |
| #217 | The function-application proof and native-replay exemplar: the first widening of the skeleton spine (§1.1) |
| #218 | Frames and scoped clauses through the proof spine |
| #219 | The executable proof, witness and native-replay gate. It verifies §2.3 on the spine. |
| #220, #221, #223 | Family placements: state, model and finite execution; sum and case; protocol, frame, refinement and abstraction relation |
| #225 | Lifecycle and CLI orchestration design (§5) |
| #29, #133 | CLI parse and dispatch; parsing `quire` fences (input I3) |
| #131, #132 | Domain-package and model intake (I1) on the checked path |
| #122 / #232 | Lifecycle and CLI implementation |
| #230 | Bounded lifecycle conformance slice |
| #226 | Architecture-drift gates for forbidden bypasses and dependency direction |
| agent-ix/filament-contract-runtime#53 | The RT `src/exact/` proof gate under §2.3, until X-1 moves the kernel |
| agent-ix/filament-contract-ir#140 | Replay executor wording in IR FR-031 and removal of `replay_with_native_runtime` |
| agent-ix/filament-contract-ir#109 | Frame clauses in the Contract IR (scenario 4 only) |

Changes this record needs that have no ticket yet are listed under Tickets to
open at #212.

Terms used below:

- **Stage**: a step with one owner, one admitted input type and one output
  type. Stages are `S0`…`S8` (§1).
- **Edge**: a legal handoff between two stages (`E1`…`E9`, §2).
- **Seam**: a module or dependency that exists today, maps to no target stage,
  and has a named retirement change.
- **Checked**: a value of an S3 or S4 output type: `CheckedGraph` (S3's own
  output, defined in layer-3 `check`) or `CheckedPackage` (S4's in-process
  output, defined in layer-4 `package`, §4; ADR-013 T-1). Two producers exist: the S3
  check stage and the E4 link step in `package`. A wire-admitted value never
  becomes checked typestate (ADR-013 R-10): the I2 reader yields
  `ImportView`, which is not checked. Nothing else
  constructs a value of a checked type.
- **Reference semantics**: the FSL evaluator whose result defines what a
  checked package means. #205 assigns reference semantics to FSL.

Amended by ADR-030 (FR-356): the walker toolkit `filament-walk`, layer
W, joins the shared `no_std` leaf class (its own repository, `agent-ix/filament-walk`).

## Decision

1. The stage DAG in §1 is the only legal compilation and execution flow for FSL
   V1. Every FSL module and every FSL cross-repository dependency maps to one
   stage, to a foundation or tooling layer, or to a seam with a named
   retirement change (§6).
2. Every edge carries the typed contract in §2: admitted types, owner, what it
   preserves, its limits, and whether partial output may escape.
3. The bypasses in §3 are forbidden. A test that exercises a forbidden bypass
   is evidence of a defect, not of a feature.
4. Checking precedes all executable lowering (§4). No public type is shared
   between an unchecked and a checked object.
5. CLI commands orchestrate stage APIs and return structured outcomes (§5).
6. The module DAG and crate DAG in this record are the target dependency
   architecture. Each §6.1 layer named in the crate map is its own
   workspace crate. The crate extractions this record approves are `filament-exact`, which
   AD-016 Owner decision 2 already accepted, the §6.1 layer crates
   (X-2 to X-10), the shared `no_std` leaf `filament-semantic-value` (X-11,
   layer SV), the shared `no_std` walker toolkit `filament-walk` (layer W,
   ADR-030 FR-356; its own repository, `agent-ix/filament-walk`, not a workspace crate).
7. The four observed lanes converge or retire under the ownership decisions
   recorded here. Every producer
   path other than the spine is deleted in the PR that lands its spine
   replacement; the checked-package producer lane goes before gate #216 (M-6).
8. A proof gate discharges at least one proposition over the modules it claims.
   The proof's expectation SHALL be derived independently of the function under
   proof. Where the expectation and the function under proof share a helper, a
   mutation of that helper moves both sides together and the proposition holds
   vacuously. Evidence: a mutation of each shared helper is run and shown to
   fail the proof. The floor on discharged checks counts SUCCESS checks only.
   UNREACHABLE checks, and every status other than SUCCESS, are not counted as
   discharged. Compiling the code under the prover is necessary, not sufficient
   (agent-ix/filament-contract-runtime#53). Each claimed module also has a mutation
   control that turns the gate red (§2.3).
9. Compatibility disposition for every change in this record is **none**. FSL
   is prerelease, and each replaced path is removed in the change that lands
   its successor.
10. The ADR-010 findings routed to #209 remain in scope for this record; their
    disposition is recorded with the applicable owner decision.
11. Other records cite this record's local ids as `ADR-011 S3`, `ADR-011 E5`,
    `ADR-011 FB-03`, `ADR-011 SEAM-1`, `ADR-011 X-1` or `ADR-011 M-4`.
12. The skeleton spine (§1.1) is the first end-to-end run of AD-016 arrows 3 to
    7. Gate #212 cites its result where one exists; that is evidence, not a
       ticket-order edge, and #212 does not wait on
       agent-ix/filament-contract-codegen#87. #217 widens it.

## 1. Stage DAG

```mermaid
flowchart LR
  I3[I3 extracted fence source] --> S0
  S0[S0 Source] -->|E1| S1[S1 Lossless CST]
  S1 -->|E2| S2[S2 Parsed semantic forms]
  S2 -->|E3| S3[S3 Checked semantic graph]
  I1[I1 Domain-package intake] --> S3
  I2[I2 Dependency package import view] --> S3
  S3 -->|E4| S4[S4 Linked checked package]
  S4 -->|E5 checked-package v2 wire| S5[S5 Contract IR]
  S4 -->|E6 in-process| S6A[S6a Reference execution]
  D[Provider manifests] -.->|registry value, built by the driver| R[route candidates]
  S4 -.->|capability report| R
  R -.->|candidate sets| S6B
  S5 -->|E7 negotiate generate prove| S6B[S6b Bounded proof]
  S6B -->|E8| S7[S7 Typed witness]
  S4 -->|E10 in-process| S6C[S6c Native model checking]
  S6C -->|E11 model counterexample| S7
  S7 -->|E9 reconstruct| S8[S8 Native replay]
  S0 -.->|replay module recompiles supplied source through S1 to S4| S8
  S6A -.->|executor| S8
  S1 -.->|tooling only| T[Formatter and editor]
```

| Stage | Output role | Owner repository and module | AD-016 arrow |
|---|---|---|---|
| S0 Source | Source bytes with `SourceIdentity` (authority and identity; FR-001) | FSL `source` | none |
| S1 Lossless CST | Exact, recovering concrete syntax tree | FSL `cst` (the `fsl-cst` crate: `fsl_cst::cst`, `fsl_cst::grammar`, and its private parser) | none |
| S2 Parsed semantic forms | Unchecked syntactic forms per family, each with a span. No semantic identity. | FSL `forms` (the `fsl-forms` crate) | arrow 1 input ("Source AST") |
| S3 Checked semantic graph | Checked nodes with minted node ids and declaration identities, resolved against admitted domain packages and dependency import views | FSL `check` (today `value::expression` check, `check::checked_dispatch`, `value::library`) over `model` | arrow 1 output |
| S4 Linked checked package | The checked graph linked with the checked packages of its dependencies, each compiled from its supplied source through S1 to S4, with package identity and source map. The closure carries checked dependency nodes, never wire-admitted ones. Two forms: in-process, and `filament.checked-package/v2` wire. | FSL `package` | arrow 2 producer |
| S5 Contract IR | Target-neutral IR nodes read from the v2 wire | IR `filament-contract-model` (`CheckedPackageV2::read`, `::lower`) | arrow 2 consumer |
| S6a Reference execution | `Evaluation` of a checked package: a `FamilyOutcome`, which is the kernel `Outcome` (completed, undefined, refused or incomplete) or a family-owned `FamilyResult` (refused or undefined) for an evaluation-time result the kernel does not own, beside the evaluation's location and loss records (ADR-013 O-16). A family that does not evaluate natively (`Relation`) is not an S6a input. Deterministic and free of side effects: the same package, arguments, object environment and meter budget give the same outcome. | FSL `value::expression` evaluate and `CheckedPackage::call` (the AD-016 arrow 7 path), over the `filament-exact` kernel | arrow 7 executor |
| S6b Bounded proof | Per-item negotiation disposition, then one outcome per supported item from its IR-lowered negotiated backend: an IR `KaniOutcome` for Kani. Amended by ADR-018 §7: the role covers any negotiated IR-lowered backend, including the SMT temporal checks (ADR-018 EN-2, EN-3) | CG (per-item negotiation, oracle, `kani_obligations`), RT ops, host ABI and `negotiate_*` predicates, IR `src/kani` outcome | arrows 3 to 6 |
| S6c Native model checking | One outcome per item routed to an FSL in-process engine: ADR-018's EN-1 model checker, ADR-024's EN-4 statistical engine, ADR-028's EN-5 exact probabilistic engine, ADR-026's zone search, and each engine later added to layer A. A proof, a completed search horizon, an undecided run or a stopped run settles the item's FSpec FR-331 terminal record at S6c; a proof settles only after its certificate checker in layer 6 accepts it, or settles `proved` labelled `uncertified` when the engine has no core checker. A refutation leaves over E11 as an S7 `WitnessEnvelope`, and its terminal record is settled only after its E9 replay at S8 (ADR-018 SM-7). Added by ADR-018 §7 and ADR-029 OP-2; for EN-1 the outcome is ADR-018's `ModelCheckOutcome` with its `ReplaySource::ModelTrace` refutation. Amended by ADR-020 §9: for a refinement record S6c also reads the abstract subject's checked package, the declaring package itself or a dependency's from the S4 closure (ADR-020 RM-1) | FSL layer A `fsl-analyze` engines (ADR-018 EN-1, LA-1), reached through the `analyze` operation and run in process by the orchestrating driver (T-13); their proof certificate checkers and the native-engine settlement in layer 6 `fsl-replay` (ADR-018 PC-1 to PC-5, LA-3; ADR-029 CB-2) | none |
| S7 Typed witness | FSL `WitnessEnvelope` with a `ReplaySource` | FSL `fsl-replay` types (`WitnessEnvelope`, `Witness`, `ReplaySource`), built by CG's backend adapter (ADR-013 OQ-H) | arrow 6 output |
| S8 Native replay | Parity verdict: the S6a result under the reconstructed input, compared with the S6b result | FSL layer-6 `replay` (S1 to S4 recompile, S6a as executor, and the parity settlement in each arm result's `settle`, FR-072), called by the orchestrating driver (T-13); CG replay adapter (request reconstruction, C-12) | arrow 7. Amended by ADR-018 §5: for a model counterexample the verdict compared is the S6c refutation, and the replayed value is the formula's evaluation over the trace re-executed through `ModelSystem` (ADR-018 CX-3) |

Side inputs:

| Input | Enters | Owner | Rule |
|---|---|---|---|
| I1 Domain-package intake | S3 | `fsl-model-intake` is the outer FCD adapter; `fsl-semantics::model::intake` owns neutral Value-based model interpretation and reading | The adapter parses and validates FCD-backed bytes, then passes neutral `serde_json::Value` package documents to the pure FSL reader. No core crate depends on the adapter or receives FCD types. FSL selection, normalization, and model-specific refusals remain in `fsl-semantics`. |
| I2 Dependency packages | S3 | FSL layer-3 `library` defines `ImportView` and its only constructor `ImportView::of(&LibraryPackage)` (ADR-013 T-1). The layer-4 `package` reader reads the v2 bytes into a `LibraryPackage` and calls `library`, a downward edge. | `ImportView` is not checked typestate (ADR-013 R-10). E3 uses it for name resolution only. It exposes the package's exported declarations as `(name, NodeKey)` data, and carries the model-correspondence rows the reader put in the `LibraryPackage` (FR-400-AC-14), which name resolution does not read; I2 re-checks no declaration. A package is identified by its `LibraryName` alone, and a reference into a view is the exported structural `NodeKey`, whose `package` component names the dependency (ADR-013 T-2, T-3). At E4 the dependency's checked package is compiled from source by the same compile that built the view (§4 dependency binding). The view's only constructor is in `library`, so no other module can build one. Orchestration passes the view into E3. No layer-3 module depends on layer 4. |
| I3 Extracted fence source | S0 | FSL `source` intake adapter over quire-rs extraction (feature `filament-extraction`) | Extraction yields S0 bytes plus a document `SourceMap`. It enters the same S1 parser as any other source. |

Package import graph rules (I2). One check admits a set of import views. The
set refuses, with no checked graph, when:

- an import names no supplied library;
- two views claim the same package with different identities;
- the import graph has a cycle, including a package that imports itself.

Stage order resolves ADR-010 OBS-009 as follows. Name and model binding (ADR-010
A4 "link", and lanes B2 to B4) is a phase inside S3, not a stage before it. S4
"linked" means closure over the *checked packages* of the dependencies,
identified by package identity, which happens after checking. No stage after S3
re-resolves a name, except the replay `QualifiedName` lookup at E9 (ADR-013
R-06), generalized by ADR-017 PF-3 to the layer-6 entry selection.

### 1.1 Skeleton spine

The skeleton (owner ruling, 2026-09-19) is the first end-to-end run of AD-016
arrows 3 to 7: one Boolean clause through E5, E7, E8 and E9 to a native replay
with the same verdict, green in CI. It is built in parallel with Layers 1 and
2.

- Gate #212 cites its result for scenario 6 (§10) where one exists. It is
  evidence, not a ticket-order edge: #212 does not wait on
  agent-ix/filament-contract-codegen#87.
- #217's function-application exemplar is the first widening of that spine,
  not the first proof. #218 widens it to frames and scoped clauses.
- It meets §2.3: its gate discharges at least one proposition over the code it
  claims, counting SUCCESS checks only; its expectation is derived
  independently of the function under proof, a run mutation of each helper
  shared between oracle and code under proof fails it, and its injected
  violation is the mutation control.
- It meets FB-07: replay runs through S6a. A stubbed executor or a
  predetermined verdict does not count.
- It counts as evidence for E1 to E4 only for the stages its input actually
  passes through.

## 2. Edge contracts

### 2.1 Admitted types and owners

Type names follow ADR-013 T-1: `LosslessCst` (S1), `ParsedSource` (S2),
`CheckedGraph` (S3), `CheckedPackage` (S4 in-process, defined in `package`),
`EmittedPackage` (S4 wire) and `ImportView` (I2). Each is a
distinct nominal type with private constructors in its stage module.

| Edge | From → to | Admitted input | Output | Edge owner |
|---|---|---|---|---|
| E1 | S0 → S1 | Source bytes, `SourceIdentity`, limits | Lossless CST | FSL `cst` |
| E2 | S1 → S2 | A CST with no error or recovery node | Parsed forms | FSL `forms`; family form builders (ADR-012 §2) |
| E3 | S2 → S3 | Parsed forms, the unit's source owner (ADR-013 O-04), admitted domain packages (I1), layer-3 `library` import views (I2) for name resolution only, each imported dependency's `CheckedGraph`, compiled from source, for typing imported declarations (ADR-015 D-5), and the package's selections (§2.4) | Checked semantic graph | FSL `check`; family `check` and `requirements` hooks (ADR-012 §2) |
| E4 | S3 → S4 | Checked semantic graph, and each dependency's checked package compiled from its source through S1 to S4 (ADR-015 D-1) (§4 dependency binding) | Linked checked package (in-process) whose closure carries the checked dependency nodes, and v2 bytes on request | FSL `package` |
| E5 | S4 → S5 | `filament.checked-package/v2` bytes only. IR's reader enforces condition 1 of the §4 verified binding (supported version) under FR-322 (IR TC-048) | IR `CheckedPackageV2`, then IR nodes | IR reader. The wire contract is FSpec's. |
| E6 | S4 → S6a | In-process linked checked package with its checked dependency closure (E4), typed arguments, object environment, `Meter` | `Evaluation` carrying a `FamilyOutcome` | FSL `value::expression`, behind the layer-E `filament-eval` interface that defines `Evaluation` (FR-401) |
| E7 | S5 → S6b | IR nodes; the per-item requirement records (keyed by occurrence key, ADR-012 §13.5; an operation-application record also holds its result bound and path condition, FR-062), which the driver passes from the in-process `CheckedPackage`, with each routed item's occurrence key and result bound (FR-075); bounds, and the `route` candidate sets, passed by the orchestrating driver (T-13) | `ObligationRecord` per requested item. For `supported` items: oracle, harness and one `KaniOutcome`. | CG, with RT ops and IR outcome (AD-016 arrows 3 to 6) |
| E8 | S6b → S7 | Kani run of a `supported` item | FSL `WitnessEnvelope{source: ReplaySource}`, where `ReplaySource` is `Witness(Witness)` or `Input(values)` (ADR-013 O-25; the AD-016 amendments are ADR-013 QC-20 and QC-29) | CG |
| E9 | S7 → S8 | The replay request: the packet plus the #231 envelope members (state environment, accounting limits, and the S1 to S4 stage limits copied from the proving run), and the source of the proved package and of its domain and dependency packages, keyed by source labels or package identity (QC-1 byte provision) | Parity verdict | The orchestrating driver (T-13) calls `fsl_replay::replay` with the request CG's replay adapter builds (ADR-013 C-12); CG reaches FSL through layer-6 `replay` only. `replay` settles parity in each arm result's `settle` (FR-072). `replay` recompiles the source through S1 to S4 into a `CheckedPackage` whose closure carries the checked dependency nodes (E4). It builds each dependency's view under the §4 dependency binding, selects the function by `QualifiedName`, then calls the S6a executor. No `CheckedPackage` is built from wire bytes.. Amended by ADR-018 §5: a model counterexample replays through the facade entry `fsl_replay::replay_model_trace`, beside `replay`, which recompiles as above, re-admits the subject and re-executes each step through `ModelSystem` in place of the function call (ADR-018 CX-3) |
| E10 | S4 → S6c | In-process linked checked package with its checked dependency closure (E4); the claim items by occurrence key; the subject binding (FR-120); each engine's settings and budgets. Added by ADR-029 OP-2; for EN-1, ADR-018 §7 adds the model subject (SM-2), the checked temporal clause and fairness set or the derived deadlock-freedom item (DL-3); amended by ADR-020 §9, for a refinement item, the checked refinement node, the abstract subject's checked package and its initial-state snapshots; amended by ADR-027 PS-1, the subject may be a protocol subject, which adds the checked protocol clause, its `over` and role bindings and the resolved memory model of each outermost `parallel` | One FR-331 terminal record per item; for a refutation, the engine's counterexample over the subject | FSL `analyze` |
| E11 | S6c → S7 | A refutation and its counterexample over the subject. Added by ADR-029 OP-2; for EN-1 the counterexample is ADR-018's `TemporalCounterexample` (CX-2) | FSL `WitnessEnvelope` with a `ReplaySource` for the subject's trace, binding the subject in its obligation identity | FSL layer A `fsl-analyze` |

E9 details:

- The replay request is the packet plus the #231 envelope members: the
  state environment, the accounting limits, and the S1 to S4 stage limits
  copied from the proving run (ADR-013 O-26, QC-8). CG does not construct
  them from anything else. FSpec fixes the outcome→verdict map per ADR-013
  O-16 category (FR-323, with QC-8), and the request carries the members
  above only. `Undefined` and `FamilyOutcome::FamilyEvaluated` never count
  as agreement. Remaining
  work: agent-ix/filament-specification#141.
- The recompile runs under the stage limits the request carries. A limit
  refusal at E9 carries its `LimitExceeded` cause and yields no parity
  verdict; ADR-013 C-09 gives the item's terminal value.
- `CheckedPackage::call` admits its arguments before S6a and returns
  `Result<Evaluation, CallFailure>`, with `CallFailure {
  Input(InputRefusal), Fault(InternalFault) }`. `replay` carries `Input` as a
  `StageFailure::Refused` cause (an ADR-013 O-26 refusal) and `Fault` as an
  internal fault. Neither yields a parity verdict; ADR-013 C-09 gives the item's terminal
  value.
- The packet's `source` is a `ReplaySource`: `Witness(Witness)` or
  `Input(values)`, never both (ADR-013 O-25, ADR-013 QC-20). A `Witness`-sourced
  replay derives its input from the transcript by `decode`. An `Input`-sourced
  replay runs from the stored input, settles AD-016 WP9 category
  `reproduced-without-witness`, and never counts as backend evidence.
- `replay` builds each dependency's view itself: it compiles that
  dependency's QC-1 source bytes through S1 to S4, emits its v2 bytes and
  verifies them under the §4 binding.
- The replay request carries a typed `QualifiedName` (owner ruling,
  2026-09-19). `replay` resolves it by name lookup in the recompiled package
  and passes the result to `CheckedPackage::call`. AD-016 arrow 7 is
  unchanged.
- Node ids in the packet are `WireNodeId`s. Each becomes a `NodeKey` only by
  lookup in the recompiled checked package. The packet carries the occurrence
  key (node id, role, ordinal; ADR-013 O-07) of the failing node (QC-8), and
  E9 resolves spans by that occurrence key. A dependency's `WireNodeId`
  resolves through the source map of the dependency package that `replay`
  recompiled, under the source labels the packet carries (ADR-013
  O-25).
- An S6a `Incomplete`, `Undefined`, `Refused` or
  `FamilyOutcome::FamilyEvaluated` result never counts as agreement. It
  settles `inconclusive` with a typed cause.

Capability routing (ADR-012 §6 and §7, #185). Each step has one owner. FSL
`route` (layer R, §6.1) computes each item's candidate set after S4 and
before E7. CG `negotiate_*` settles every item's disposition at E7 (AD-016
arrow 4) and writes its one terminal record. After E7, `route` reads the
FR-331 dispositions as wire and returns the `BackendId` of each item settled
`supported`, and nothing else. The orchestrating driver (T-13) passes that
`BackendId` to CG generation.

- `route` computes each item's candidate set from the per-item `Requirements`
  records made at E3 (§2.2) and a registry value. The registry value is
  built from provider manifests by the orchestrating driver (T-13) and passed
  in as an argument; it is never global state.
- The orchestrating driver (T-13) passes the checked package's v2 bytes and
  the candidate sets to CG, and after E7 passes each `BackendId` that `route`
  returns to CG generation. No FSL library module depends on or calls CG.
- The registry-to-CG path crosses as data (ADR-013 T-7): a backend's descriptor
  is its FR-331 provider manifest, which the driver reads and `route` converts
  into its `BackendDescriptor`; candidate sets cross on the candidate-set wire
  authored in agent-ix/filament-specification#134; a capability crosses in its #229
  wire spelling. No shared Rust crate holds these types. FSL and CG each convert
  from the wire, so there is no CG → FSL type edge and FB-05 holds.
- Capability kinds are the #134 vocabulary.

### 2.2 What each edge preserves

Columns:

- **Syntax** is trivia, layout and token text.
- **Provenance** is byte spans in the original source.
- **Identity** is semantic node and declaration identity.
- **Version** is edition, package identity and version, and wire or schema
  version.
- **Proof metadata** is bounds, extents, the capability report and
  obligation identity.

"Minted" means the edge creates the item. "Carried" means it passes the item
through unchanged and never re-derives it. "Dropped" means the edge discards it
by design, and no later stage may recover it.

| Edge | Syntax | Provenance | Identity | Version | Proof metadata |
|---|---|---|---|---|---|
| E1 | Minted, lossless | Minted: spans against `SourceIdentity` and revision; I3 adds the document `SourceMap` | none | Edition read from source | none |
| E2 | Dropped | Carried: each form holds the span of its CST node | none: forms carry position only | Edition and the unit's profile, import and model selections carried; each form's `using` alias carried as written | Declared bounds and extents carried as syntax |
| E3 | none | Carried: FSL, the only span minter, keys the source map by occurrence key (node id, role, ordinal; ADR-013 O-07) | **Minted**: checked node id (`filament.checked-semantic-node/v1`, FR-201). A node bound to a domain-package declaration carries that declaration's `DeclarationKey{package, node}`, which the domain package assigns and I1 intake admits; FSL never mints one (ADR-013 O-03, C-02). AD-016 arrow 1 is stale here. Remaining work: agent-ix/filament-specification#141. Node ids are content-addressed over the ADR-013 O-04 preimage. Structurally identical nodes share one id, and each source occurrence is keyed by (node id, role, ordinal) (ADR-013 O-07). The node-identity preimage names the node's owner: `SourceOwner` or `DefinitionOwner` (`{authority, identity}`) for a source- or definition-declared node, and the domain package identity and IR node, with no version, for a `ModelOwner` node (QC-18). Package scope comes only from that owner; a node's FR-322 `declaration` is package-local and contributes its qualified name to the content key (ADR-013 O-04). A declared record, tuple or function carries its owner, so only packages of one owner share its id, and declared nodes of distinct owners never share a `NodeKey`. Builtin and anonymous structural types (`scalar_type`, `bounded_domain` and anonymous composite types) carry no owner and share one id across packages (OQ-7 ruling). The package selections (§2.4) are admitted here, because the FR-322 application-node key includes each operation's law `DefinitionRef`s, each `{authority, identity}`. A reference into an I2 view is the exported structural `NodeKey`, whose `package` component names the dependency (ADR-013 T-3). | Package selections admitted (§2.4); dependency and domain-package identities resolved and recorded | Bounds and extents typed. Each checked item that has `Requirements` gets one requirement record, made without negotiation and keyed by its occurrence key, holding the item's one capability kind (the #134 vocabulary, FR-057), the declared extent and the authored bound. `request_index` is the bytewise order of those keys, so two identical claims stay distinct. The record holds kind, extent and bound only (ADR-012 §13.5). AD-016 arrow 1's `capability_report` wording is stale here: the v2 `capability_report` is FR-322's feature-level report (E4). |
| E4 | none | Carried: source map by occurrence key, in the package | Carried verbatim | **Minted**: package identity and version, v2 schema version | Carried as v2 `bounded_domain` and `model_population`. The per-item requirement records are carried in the in-process `CheckedPackage`, not in the v2 bytes. The v2 `capability_report` follows FR-322: one `{feature, disposition}` entry per `required_features` entry and per selected model capability. A function-only `Value` package has `required_features = ["filament.value.complete/v1"]` and one entry for it with disposition `available`. |
| E5 | none | Carried as `CheckedSourceMapEntry`, never re-minted | Carried read-only as `CheckedNodeId` and `CheckedDomainPackageRef` | Checked: an unsupported v2 contract version refuses | Carried; `requires-bound` derived once from the IR table |
| E6 | none | Carried: `Evaluation.location` from the node id | Carried | Package identity bound to the evaluation | none |
| E7 | none | CG tags from node ids | Obligation id = the ADR-013 O-09 structural identity: the preimage value itself, compared by equality and hashed by no function, of the subject's node id (a clause, an operation-application node or a function declaration, ADR-013 O-09), its occurrence key, the obligation kind and the ordered arguments (each a parameter node id, its position and its declared domain), the source span excluded (AD-016 arrow 5; QC-14, landed by agent-ix/filament-specification#140). The occurrence key keeps two occurrences of one clause apart. Remaining work: agent-ix/filament-specification#141. | none | **Minted**: disposition per `request_index`, obligation identity with its per-argument bound subset |
| E8 | none | none: resolved at E9 | Obligation id, harness symbol | none | Bound subset carried; `proved` qualifies only over it |
| E9 | none | Resolved: `WireNodeId` → `NodeKey` by lookup in the recompiled package, then the packet's occurrence key → nested span through the v2 source map of the package that holds the node | Obligation id, node id | Package identity of the replayed package equals the proved package | Same finite domain as the harness |

Consequence: S1 is the only stage that holds syntax. After E2, nothing reads
source text or CST to recover meaning (§3 FB-01).

### 2.3 Refusals, limits and partial output

Every stage returns a structured result: its output, or a refusal with typed
causes and catalog codes. Stages S1 to S4 and the I2 reader return
`Result<Staged<T>, StageFailure<C>>`, with `StageFailure` variants `Refused`,
`Limit(LimitExceeded)` and `Fault(InternalFault)` in F `diagnostic`. A family
`check` that reaches a limit returns `StageFailure::Limit(LimitExceeded)`.
`CheckedPackage::call` admits its arguments before S6a and returns
`Result<Evaluation, CallFailure>`, with `CallFailure { Input(InputRefusal),
Fault(InternalFault) }`, where `Evaluation` is `Evaluation<Value>`. S6a
itself returns `Result<Evaluation<T>, InternalFault>`. The layer-E
`Evaluation<T> { outcome: FamilyOutcome<T>,
location: Option<filament_semantic_value::location::ExpressionLocation>, losses: Vec<LocatedLoss> }` carries the
evaluation's one locus and its loss records beside the layer-E
`FamilyOutcome { Evaluated(kernel::Outcome), FamilyEvaluated(FamilyResult) }`,
which carries the kernel `Outcome<T>` unchanged in its `Evaluated` arm and a
family-owned evaluation-time refusal or undefined result in `FamilyEvaluated`
(ADR-013 T-4, O-16). S6a's input type admits no `Relation`, so no
family-dispatch refusal exists;
`Incomplete` is an S6a outcome only. The layer-6 `replay` facade and the
layer-R `route` module return `Result<Staged<T>, StageFailure<C>>`, each with
its own cause type. The
canonical outcome and refusal types are ADR-013's, and #213 implements them.
#222 designs boundedness on the edges. #231 implements the typed
proof-result, witness and replay envelopes on E8 and E9. They live in the
layer-6 `replay` module and are part of its public API; CG reaches them only
through that API (FB-05). The rules below decide only what may cross an
edge.

| Edge | On error | May partial output escape? |
|---|---|---|
| E1 | A CST with error or recovery nodes and its diagnostics | **Only to tooling.** The formatter and editor (`complete::editor`, `complete::edit`) may consume a recovering CST. E2 refuses a CST that has any error or recovery node. |
| E2 | Refusal with diagnostics | No. A form is built from a complete CST or not at all. |
| E3 | Refusal with every error diagnostic; warnings travel with a success | No. A package with an error diagnostic yields no checked graph (AD-016 arrow 1). |
| E4 | Refusal, including a conflicting dependency selection (`invalid_package`/`conflicting-definition`) | No. No package, and no v2 bytes. |
| E5 | IR `CheckedPackageRefusalCode` | No. A refused package yields no IR package (AD-016 arrow 2). |
| E6 | `Outcome::Refused`, `Undefined` or `Incomplete`; `FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(_))` or `FamilyResult::Undefined(_)` for a family-owned evaluation cause (`wrong_snapshot`, the model-query refusal, `precondition-false`, `absent-key`); `InternalFault`. Bad arguments are refused at admission, before S6a: `CheckedPackage::call` returns `CallFailure::Input(InputRefusal)` | `Incomplete` is a typed outcome that says a budget ran out. It is never read as `Completed`. |
| E7 | Per item: `requires-bound`, `unsupported` (warned) or `invalid-request` | **Per item only.** Each requested item settles exactly one terminal record (AD-016 terminal-disposition rule). An item not settled `supported` produces no oracle, harness or packet. Other items proceed. |
| E8 | `KaniOutcomeKind` other than `Counterexample` | No packet without a counterexample, and no placeholder witness |
| E9 | `Witness::parse` or `decode` refusal; `CallFailure::Input(InputRefusal)` from `CheckedPackage::call`, carried as a `StageFailure::Refused` cause (ADR-013 O-26), and `CallFailure::Fault`, carried as an internal fault; a recompile limit refusal with its `LimitExceeded` cause; internal fault: no verdict, distinct outcome kind (§5); disagreement → `inconclusive` with a typed cause | No verdict is synthesized for a refusal, a limit or a fault, and a disagreement is never repaired |

**Limits.** Every stage entry takes explicit resource limits: input bytes,
node count and work budget, as that stage needs them, each caller-configurable
with a published default. A stage that reaches a limit refuses with a limit
cause that names the limit, its value and its setting. It never truncates its
output, and a limit refusal is never read as success. Depth is never a limit:
stages walk nested input over explicit heap stacks, not the native stack, so
the resource limits bound them at any depth (ADR-030 D-1). #222 designs the bounds that belong to boundedness semantics,
and ADR-013 T-4 the limit cause type (`LimitExceeded`).

**Internal fault.** A violated internal invariant is not a refusal of the
input. It settles a distinct outcome kind, carried to the command outcome and
to its own exit code (§5). It is never reported as success or as a refusal.

**Proof-stage acceptance (S6b; agent-ix/filament-contract-runtime#53, ADR-010
OBS-028).** This rule applies to proof evidence that the #205 gates count: #212,
#217 and #219, and the skeleton spine (§1.1). A gate discharges at least one
proposition over the code it claims. Compiling the code under the prover is
necessary, not sufficient: RT `src/exact/` compiled under Kani and the
obligation count did not move (agent-ix/filament-contract-runtime#53).

The proof's expectation SHALL be derived independently of the function under
proof. Where the expectation and the function under proof share a helper, a
mutation of that helper moves both sides together and the proposition holds
vacuously: on the agent-ix/filament-contract-runtime#57 harness over `src/exact/`,
both sides went through `decode`, and a mutated `decode` left the proof
VERIFICATION SUCCESSFUL (#245).

An expectation that evaluates through a `filament-exact` operation shares that
operation with any function under proof that calls it (ADR-013 O-13). For a
proof of a `filament-exact` operation, or of an RT op that calls one, the
expectation comes from the FSpec operation vectors or from a checked-in
specification model that calls no `filament-exact` operation.

For each module a counted gate claims, the gate passes only if all of these
hold:

1. The prover transcript shows at least one discharged check location inside
   that module. A check counts as discharged only when the backend reports
   that obligation's check as proved or SUCCESS. UNREACHABLE checks, and
   every status other than SUCCESS, are not counted as discharged. A backend
   that reports no per-check status counts one check per obligation, and
   only when that obligation is proved.
2. At least one mutation control injected inside that module turns the gate
   red.
3. For each helper that the expectation shares with the function under
   proof, a mutation of that helper is run and shown to fail the proof.

A mutant that does not fail the proof fails the gate; no mutant is
allow-listed. #219 enforces these rules.

A helper is shared when the expectation and the function under proof both
call it, directly or transitively. The shared-helper set is computed from the
build as the functions reachable from both the expectation and the function
under proof.

A claimed module that the prover compiles but where it reaches no proposition
is reported as `unreached`, and the gate fails. #219 verifies this rule on the
spine. A stubbed
executor, a predetermined verdict or a build-only run is never proof evidence
(#205 Non-goals).

Proof evidence from other gates counts toward the #205 gates only when those
gates meet this rule. Kernel proof evidence today is the RT `src/exact/` gate,
which agent-ix/filament-contract-runtime#53 tracks; after X-1 it is the
`filament-exact` gate. Whether this rule also binds RT and CG repository process
outside the #205 gates is a cross-repository rule, proposed to FSpec as an NFR
(T-11). agent-ix/filament-contract-codegen#58, agent-ix/filament-contract-codegen#59,
agent-ix/filament-contract-codegen#60 and #73 are defects in CG's generated-harness
gate, not the gate itself.

### 2.4 Package selections

A package's selections are its edition, clause profile selections, model
selections, sources, required features and dependency selections. They are
admitted at E3, where node identity is minted, and not at E4. The inputs they
are derived from are the source bytes, the FSL build, and the domain and
dependency sources, because E9 recompiles from those alone (ADR-013 O-26).
The wire members that carry them are FSpec's FR-322 members. `package_id` composition is FSpec FR-322's.
The package holds no definition rows; a law's
`DefinitionRef` is the FSpec definition prose's `{authority, identity}` for
that role (FR-110's layer table).

| Member | Source |
|---|---|
| `edition` | The edition `agent-ix` / `ix:native`, named by its definition identity in FSpec's definition prose (agent-ix/filament-specification). The source header's `language "ix:native" edition "1-draft";` names it, and E3 matches it to the `edition` role. The edition in FSpec's v2 positive fixtures (`quire-edition`) is a placeholder, not an edition. |
| `profile_selections` | The clause profile rows FR-322 defines (`temporal_profile`, `protocol_profile`), one per header `profile` that selects a clause profile; the clause family owning that role resolves it in its catalog and writes the row (ADR-012 §2; `TemporalTrace`, `ProtocolClause`, #218). A header `profile` the `Value` family resolves selects the layer table's `root` row (`filament.value.complete/v1`) by identity alone, matching FSpec's `profile v = "<id>";` header grammar, or refuses, and writes no row (FR-110, amended 2026-09-26). |
| each law `DefinitionRef` | The `{authority, identity}` of the FSpec definition prose for that role, from FR-110's layer table: the definition the FSL build implements. |
| `model` declarations | The source header's `model` declarations, matched to the domain packages admitted at I1, and the model is recorded by its `model_root` node only, with no lock row and no version (FSpec #510). Spine `compile` (§5) runs I1 over the unit's `model` declarations (amended 2026-09-25). |
| `sources` | `RawSourceRef` (authority and identity) of the sources E1 read |
| `required_features` | §2.2 E4: `["filament.value.complete/v1"]` for a function-only `Value` package |
| `dependency_selections` | One `{identity, package_id}` entry per directly imported library identity: the identity each import names and the dependency's own `package_id`; a selection binds by identity and carries no version (FSpec FR-322-AC-35) |

**Amended (2026-09-24).** The emitter takes the edition and
each law's `DefinitionRef` from the layer table
(`fsl-semantics-value/src/value/definition.rs`), by definition identity. The
catalog names each definition the FSL build implements and holds no copy of
an FSpec document. The diagnostics catalog reference is
FSpec's `native-diagnostics.md` `DefinitionRef`, `{agent-ix,
filament.native.diagnostics/v1}`. FR-110 resolves a header
profile by identity alone (amended 2026-09-26).

A `dependency_selections` entry is an FSpec `DependencySelection`
`{identity, package_id}`: the library identity an
`import "L"` names, and the dependency's own
`filament.package.semantic/v2` `package_id` (FR-322, FSpec STD-105). The package holds one entry per directly imported library identity,
in strictly ascending UTF-8 byte order of `identity`. E4
(`CheckedPackage::link_with`) builds the closure from the direct imports and
each dependency's own closure, refusing two selections of one identity whose
`package_id`s differ (FR-307's diamond rule,
`invalid_package`/`conflicting-definition`). An import names its library by
identity alone, so E4 records each dependency's `package_id` as selected.
The emitter writes only direct selections.
The I2 reader derives the closure recursively from those
entries and each admitted dependency's own direct entries.

**Amended (2026-09-25).** The FSpec schema defect this section
recorded is fixed (FSpec STD-105; IR-287 types the entry as
`CheckedDependencySelection`). Spine `compile` takes a dependency input and
resolves each `import` against it, and `replay` builds that input from its
request (ADR-015, FR-099, FR-098).

**Amended (2026-09-26).** The header selections resolve at E3
against the layer table and I1
([FR-110](../functional/FR-110-resolve-header-profile-selections-at-e3.md)).
A header profile the `Value` family resolves selects the catalog's `root`
row by identity alone. Otherwise E3 refuses it `unknown_profile`
(`unsupported-selection` for an identity in no catalog,
`wrong-selection-role` for another row's identity, each retaining the
required role `root`). A clause-profile header resolves in its clause
family's catalog (ADR-012 §2, #218). A `model`
declaration resolves only through I1 (FR-056). This is the header-selection
successor of `complete::resolve_source_package`, and FR-087-AC-7 retires
that function once FR-110 is implemented. Its FSpec FR-131 capabilities
(the closure over a caller-supplied `DefinitionCatalog`, the complete-V1
bundle, `PackageLimits` and the resolved-graph identity) move to layer-3
`library::bundle`
([FR-111](../functional/FR-111-link-a-complete-v1-definition-bundle.md)),
which computes a bundle and builds no package. The layer table stays
as FR-110 defines it.

## 3. Forbidden bypasses

Until #226 lands, the #216 and #219 gate walks check this table, §6.1 and
ADR-013 R-09 (no new consumer of a lane-private type) by inspection, and #212
re-walks them against the scenarios.

| ID | Forbidden | Why | Observed today | Verified by |
|---|---|---|---|---|
| FB-01 | Any stage after S1 reads source text, CST, token text or display strings to recover semantics | S3 is the only semantic authority. Later stages carry its identities (§2.2). | none known | #216 "No public downstream consumer reconstructs meaning" evidence, then #226 |
| FB-02 | Any consumer branches on diagnostic message text, `Display` output or rendered codes instead of the typed cause | Diagnostics are output for people, not a channel between stages | CG decides Kani verdicts by string-matching rendered backend output (agent-ix/filament-contract-codegen#59); it retires with #231's typed proof-result envelope | #216 evidence, #231, then #226 |
| FB-03 | Wire-admitted data reaches an S6a evaluator, the S4 emitter or a backend as if it were checked, without the verified binding in §4 | A wire reader proves shape, not a source compile | `protocol_artifact::read` feeding `state` and `temporal` (ADR-010 OBS-015); checked-predicate and temporal-subject handoffs to IR (OBS-037) | #216 typestate evidence and "incompatible version fails without partial output", then #226 |
| FB-04 | Lowering, execution or proof from an S2 form or any unchecked object | Checking precedes all executable lowering (§4) | none on the spine | #216 typestate evidence, then #226 |
| FB-05 | A backend repository (IR, RT, CG) depends on FSL Rust types, except the CG replay adapter's normal dependency on the public API of the FSL layer-6 `replay` module, which includes the #231 envelopes, and CG's normal dependency on `fsl-package` for the types that layer owns, such as `ObligationIdentity` (QSL-1109, CF-IR-04; `fsl-replay` does not re-export it), and nothing else (AD-016 Owner decision 5; QSL-2166). `fsl-replay` already depends on `fsl-package`, so this edge adds no crate to CG's graph. The shared `no_std` leaf crates are outside FB-05. The class has five members: the kernel `filament-exact` (K), the semantic-value leaf `filament-semantic-value` (SV, whose dependencies are K, ADR-013 §2's one RFC 8785 encoder `filament-canonical`, `serde` and `thiserror`, and no FSL layer), the walker toolkit `filament-walk` (W, whose dependencies are `core` and `alloc` only; ADR-030 FR-356), the checked-term crate `filament-checked` (C, in the repository `agent-ix/filament-eval`, whose dependencies are SV, K, W, `filament-canonical`, `serde` and `thiserror`, and no FSL layer; FR-400), and the evaluation-core leaf `filament-eval` (E, in the same repository, whose dependencies are drawn from C, SV, K, W, `filament-canonical` (the shared RFC 8785 parser and encoder used for step-identity projection), and `thiserror`, and no FSL layer; FR-401). A backend may read a checked term from C but SHALL NOT enable C's `construct` feature, so it cannot build one (FB-14). Each is a leaf below every FSL layer it serves (§6.1), so an edge into it closes no cycle, and a backend may take a normal edge to it: RT → `filament-exact`, CG → `filament-exact`, RT → `filament-semantic-value`, CG → `filament-semantic-value`, IR → `filament-walk`, RT → `filament-walk` and CG → `filament-walk`, RT → `filament-checked` and CG → `filament-checked`, and RT → `filament-eval` and CG → `filament-eval` are permitted FB-05 edges. `filament-walk` is the crate IR depends on, from its own repository, `agent-ix/filament-walk`, so IR never depends on the FSL repository. A crate joins the class only by an amendment of this row | IR reads the v2 wire only (AD-016 Decisions) | none from IR: neither IR manifest (the root crate or `filament-contract-model`) declares an FSL dependency (OBS-029) | a direction check over each backend's `cargo tree`, plus the API-surface check, whose part (a) fails any CG call outside the `replay` facade, owner to be named (T-12, a proposed #215 scope amendment) |
| FB-06 | S3 calls a backend crate to decide a semantic question such as definedness | The backend would become a second language authority | FSL checking, composed proofs and lowering call IR `DeclarationEnvironment::check_expression` (OBS-010) | module-DAG check (§6.1) |
| FB-07 | Replay through any executor other than S6a, or replay evidence from an injected stub executor | AD-016 arrow 7 | IR `replay_with_native_runtime` → `runtime::execute` (removed by agent-ix/filament-contract-ir#140); stubbed CG and IR replay executors (OBS-028) | #217, #219 |
| FB-08 | A witness typed by any means other than FSL `fsl-replay` `Witness::parse` and `decode` | AD-016 arrow 7: `decode` is the only typing step | IT-010 splits Kani stdout into an `i64` (OBS-002) | #217, #219 |
| FB-09 | A CLI command makes a semantic decision, or reads diagnostic text | §5 | none known | #230, then #226 |
| FB-10 | A proof gate claims a module over which it discharges no SUCCESS check, or shares a helper between its expectation and the code under proof without a run mutation of that helper that fails the proof | §2.3 | RT `src/exact/` (agent-ix/filament-contract-runtime#53); the agent-ix/filament-contract-runtime#57 harness's shared `decode` (#245) | §2.3 gate owners, #219 |
| FB-11 | A dependency or test-time edge that closes a cycle between FSL, IR, RT and CG | FB-05's permitted-edge rule | FSL ⇄ CG and FSL ⇄ RT test-time cycles (OBS-040) | the same direction check over normal and dev edges (T-12) |
| FB-12 | Capability negotiation in S3 | AD-016: FSL admission negotiates nothing. #210 owns the capability-selection contract, #213 the `Capability` value type, and #185 is the only registry and router. | composed `requests::report` (ADR-010 OBS-003, a #210 item) | #216 "#185 alone owns registry/routing" evidence |
| FB-13 | A module other than FSL `check` calls the kernel `NodeKey` constructor | §6.1 "Kernel identity constructors have one caller each" (ADR-013 O-04); the T-12 API-surface check enforces it | none in `value::enumeration` or `value::unit` since #213 S-1b: they compute structural keys in `value::semantic_node`, compare a retained key with the computed key, and resolve a preimage's node ids (`WireNodeId`) by lookup among the admitted keys; no shipped code mints their keys (SR-508: no `src/` module constructs an `EnumDeclaration` or a `UnitGraph`) | `arch-lint api-surface` T12-B; its debt list (FR-060, "T12-B and T12-C: shipped code and debt lists") only shrinks, and a new mint outside `check` fails |
| FB-14 | Code other than the admitting FSL modules constructs a checked term, or the S6a evaluator reaches the checker to evaluate one: a call into `filament-checked`'s construction module from outside `check` (and, for `AdmittedIntegerDivision` only, `value::definition`), a dependency outside `fsl-semantics` that enables `filament-checked`'s `construct` feature, or a shipped `fsl-eval` module that names an item defined in `fsl_semantics::check`, by any path, other than the family marker types `ValueFunctionFamily` and `ProtocolClauseFamily` and the package-admission items that FR-060 T12-H allows | §6.1 "C holds the checked terms" (FR-400): checking authority stays with the checker once its output types leave its crate | T12-H enforces FB-14 on the item's defining module: it follows `fsl-semantics`' `pub use` chains, and also fails a signature outside `check` that names a `check` type, a glob re-export of `check`, and a shipped `fsl-eval` module that names `SourceCheckedGraph` or calls `checker_record()` (FR-060). `fsl-semantics` keeps no second checked type, so `fsl-eval` reads the checked graph from `filament-checked`. The package-admission functions, with their input and refusal types, are the one allowlist class; each entry has an owner (QSL-4417) and an expiry. The test `fsl-semantics/tests/it/one_checked_type.rs` fails on a same-named copy of a `filament-checked` type, on a non-private `use` that exports such a name or a glob of `filament_checked`, and on an `evaluator_view`. Its allowlist holds, with no expiry, FSL items confirmed to be another concept under the same name and the `fsl-replay` facade's provider names (FB-05); it has no `evaluator_view` allowance. Production code only: test code and dev-dependencies do not count (arch ruling 2026-12-04, which stands) | `arch-lint api-surface` T12-G and T12-H (FR-060), the import-direction check and the feature check over FSL's and each backend's resolved graph (FR-400-AC-1 to AC-3) |

## 4. Checking precedes lowering

- S5, S6a, S6b and S6c (added by ADR-029, amended by ADR-018 §7) admit only S4 outputs, and S4 admits only S3 outputs. There
  is no path from S2 to S5, S6a or S6b.
- Each stage's output is a distinct public type. The constructors of S3 and S4
  output types are private to their stage modules, so no other module can
  build a checked value. Verification: `compile_fail` tests show that code
  outside the stage module cannot construct them, as #216 "Checked typestate
  prevents unchecked values" evidence.
- **Import view (I2).** A package read from the v2 wire becomes an
  `ImportView` (not checked typestate, ADR-013 R-10) through
  `ImportView::of(&LibraryPackage)`, its only constructor. A package is
  identified by its `LibraryName` alone. `of` validates the package's
  identity preimage structurally and refuses with a named cause when it is
  malformed or an export names no declaration; it yields nothing then. The
  source never substitutes.
  `ImportView` is defined in layer-3 `library`. The layer-4 `package` reader
  reads the bytes into a `LibraryPackage` and calls `library` (ADR-013 T-1).
  The reader has one consumer, the S4 source resolution (ADR-015 D-1 step
  6). Spine `compile`, and `replay` when it compiles a dependency (source 2
  of the dependency binding below), reads each library's emitted v2 bytes
  through `fsl_package::read_import_view` into the `ImportView` E3 resolves
  against. No other path reads a checked package from its wire: a library
  import, CG and `replay` each compile from source, and the bytes read are
  only the ones that compile just emitted. The reader keeps no refusal-record
  mapping, multi-entry request or export listing that this consumer
  does not call.
- **Dependency binding (E4, E9).** Each dependency in the S4 closure is
  compiled from source through S1 to S4. E4 records the dependency's `LibraryName` as its selection. The dependency source bytes, and the
  verified view E3 resolves against, come from:
  1. an ordinary compile: the S4 source resolution (ADR-015 D-1), which
     compiles each supplied library's source and builds the verified view
     from that same compile;
  2. `replay`: the QC-1 byte provision in the replay request.
     `replay` compiles each dependency's bytes through S1 to S4 and verifies
     the emitted v2 bytes to build its view.
- Exactly one FSL type carries each FSL stage output. Two FSL public types
  named `CheckedPackage` with different meanings (ADR-010 OBS-017, DA-04)
  break this rule. The rule is met by deleting the native-v1 type with SEAM-1
  (M-6). No type is renamed (AD-016 Owner decision 6). The RT and IR types of
  that name stay in their repositories as AD-016 records them.
- The S4 in-process type is defined in layer-4 `package`, the crate
  `fsl-package` (X-7). `package` keeps its fields and its constructor
  private and exposes read-only accessors. A `compile_fail` test shows that
  code outside `fsl-package` cannot construct it. The AD-016 arrow 7
  executor is `CheckedPackage::call`, over the one type
  `fsl_package::CheckedPackage`. **Amended (X-7).** This bullet
  used to have `value::expression` name the type through one `pub use`, so
  that `value::CheckedPackage::call` was the path. Once `CheckedPackage` is
  in `fsl-package`, that line is a root-crate re-export of a moved item,
  which X-7's acceptance criteria forbid. Callers name the type
  at `fsl_package::CheckedPackage`; `CheckedPackage::call` still resolves
  through `CheckedPackageEvaluation`, which is the contract the path stood
  for. X-6 resolved FR-068-AC-10 the same way (ruling R3).
- `CheckedPackage`'s layer-5 operations, `call` and `evaluate`, are the
  methods of the extension trait
  `CheckedPackageEvaluation`. Layer-5 `value::expression` defines the trait
  and implements it for `CheckedPackage` over `package`'s accessors. The
  operations are trait methods because Rust accepts an inherent `impl` only
  in the crate that defines the type (E0116), and under X-7 that crate is
  `fsl-package`. The trait keeps the method names, so `pkg.call(..)` and
  `CheckedPackage::call(&pkg, ..)` both resolve, as AD-016 Owner decision 6
  requires. A caller brings `CheckedPackageEvaluation` into scope to call
  them, at `fsl_eval::value::CheckedPackageEvaluation`: layer 5 is the crate
  `fsl-eval` (X-8), whose `value` module re-exports it.
- A value that fails a stage keeps the previous stage's type. It is never
  wrapped as the next stage's type in a failed state.

## 5. CLI and library orchestration

#225 owns the lifecycle and CLI orchestration design. #122 and its bounded
child #232 implement it, and #230 is the conformance slice. The rules below are
constraints that design must meet. The field list and the exit-code values are
#225's. The orchestrating driver crate is T-13, implemented by FSL #248 in
its own repository, agent-ix/filament-driver.

- `command` calls stage APIs in DAG order and makes no semantic decision. It
  contains no parsing, name resolution, typing, definedness, capability or
  evaluation logic.
- Each command returns a structured command outcome. It identifies the last
  stage reached, the terminal outcome kind, the diagnostics with typed causes,
  and the identities of the artifacts produced.
- Outcome kinds map to exit codes through one total function with no `_` arm.
  Refusal, limit refusal and internal fault (§2.3) map to distinct codes.
  Verification: the function denies `clippy::wildcard_enum_match_arm`, and
  #230 tests every kind.
- Text and JSON rendering is a separate step over the structured outcome, and
  no command logic depends on it.
- A library caller gets the same stage APIs and the same outcome. No behavior
  is reachable only through the CLI.
- FR-027 and FR-100's request-file handling belongs to the non-core
  `fsl-command` crate. Its `command` and `formal_source` modules replace
  the existing root modules, with every consumer repointed and no root
  compatibility module or re-export. The driver CLI calls this crate for
  bounded file intake and typed preparation, then uses the existing driver
  execution and provider pipeline. No filesystem access moves into the
  qualified core (FR-284).
- Lifecycle surfaces (providers, plugins, AOT and JIT) call the
  same stage APIs and never bypass §3.
- #29 (CLI parse and dispatch) and #133 (parsing `quire` fences, input I3)
  land inside these rules.
- Spine `compile` takes complete-V1 source. CLI `compile` reaches it through
  a native-compile/1 request whose program source declares `1-draft`, with
  no clause bindings and only `semantic-ir/2.0.0` domain package models
  (FR-027), and returns the `filament.checked-package/v2` bytes as its library
  artifact. The driver writes the machine outcome document (FR-286), not
  those native artifact bytes. The
  the package selections come from the source header and the definition
  catalog (§2.4). E3 resolves the header
  profiles against that catalog after I1 and the S4 source resolution,
  before the FR-091 assembler (FR-110). It takes FR-056's package input
  (domain package documents by identity and version) and runs I1 over the
  unit's `model` declarations between S2 and E3 (amended 2026-09-25).
  It takes the dependency input, the supplied libraries, and runs
  the S4 source resolution over the unit's imports between S2 and E3
  (ADR-015 D-1). No `native-rule-model/1` model has a spine equivalent.
- Spine `run` calls a named checked function: a `QualifiedName` resolved by
  name lookup in the compiled package, then `CheckedPackage::call` (E6, and
  the same shape E9 uses). Its entry is `fsl_replay::spine::run`. CLI `run`
  reaches it through a native-run/1 request whose program source declares
  `1-draft`, routed by edition as compile is, carrying a `call` member
  (function name, name-keyed canonical integer arguments) and writing a
  `spine-run-result/1` outcome ([FR-100](../functional/FR-100-run-a-named-function-through-the-spine.md),
  amended 2026-09-26). Native-run/1 clause execution over snapshots and
  invocations (FR-023, FR-026, FR-028, FR-031, FR-032) has no spine
  equivalent until the change that lands FR-100's clause runner (FR-312's reader plus `run_clause`), which deletes it in M-6c (ADR-031 R-1).

## 6. Module DAG

### 6.1 Target layers

The authoritative crate dependency allow-lists, layer assignments and
qualified-core membership are in [layering.toml](../architecture/layering.toml),
checked by `make arch-lint-layering` (FR-059-AC-12 to AC-15). This section
records module ownership, order and rationale. Crate edges are changed in the
policy, including exact tables and dev-only exceptions; an unclassified workspace
package fails the check. Module ordering within a crate remains as stated here.
The third-party dependencies outside an exact table are outside the layer graph.

| Layer | Modules, in order | Stage | Workspace crate rules |
|---|---|---|---|
| K | `filament-exact` crate: the AD-016 Shared-type row as amended by QC-15, QC-21 and QC-22 (TK-10; ADR-013 §8) (`Value`, `ValueType`, `Outcome`, `Refusal`, `Undefined`, `BoundViolation`, `CardinalityBound`, `BoundedInteger`, `NodeKey`, `EffectiveId`, `UniverseId`, `ObjectId`, `UnitId`, `VariantId`, `MemberId`, `PopulationId`, `Origin`/`Location`, `ChargePoint`, `Meter`, `Incomplete`) and the scalar and collection operations over them | foundation | External contract (see below) |
| SV | `filament-semantic-value` crate: the shared `no_std` semantic-value leaf. It holds `semantic_node` (the `invalid_semantic_graph` refusal vocabulary, the `check_terms` term check, the node-id preimage member `CanonicalNodeId` and the shared `IDENTITY_LIMITS`), `stop` (the `Stop` early-exit carrier), `quantity` (FR-142 quantities, the `UnitTable`/`UnitScope` over kernel `UnitId`s and the quantity operations) and `unit`'s runtime half (`Dimension`, `Unit`, `UnitEdge`, the checked `DimensionNode`/`UnitNode`, `UnitGraph`'s topology and lookups, `CompoundUnit` and its `compound_unit_id`, `InvalidCompoundUnit`), `enumeration`'s runtime half (the structural `EnumDeclaration`, `EnumValue`, `EnumMemberIndex`, `compare_enum`), `definition` (the `SelectionRefusalCode` and the `invalid_package` `PackageRefusal` vocabulary), `declaration` (the FR-143 registry `TypeEnvironment`/`ObjectTypeDeclaration`, record and tuple construction, and the FR-149 checked equality), `containment` (the FR-143 `ValueGraph`), `checking` (`CheckMode`, `CheckingLimits` and the `DEFAULT_CHECKING_*` defaults), `location` (the expression `ExpressionOwner` and `ExpressionLocation`, FR-273), `call` (the argument-admission `InputRefusal`, with its catalog code string and cause tag, and the `wrong_snapshot` cause `WrongSnapshotCause` that checking and evaluation both raise, X-15), `loss` (`ValueLoss`, `LocatedLoss`), `catalog` (the ADR-013 O-16/O-17 catalog vocabulary every stage's cause maps into: `Category`, `CatalogCode`, `CatalogCoded`, `UndefinedCoded`, `UndefinedRecord`, `UndefinedReason` and `InternalFault`, X-14) and `supplied_stop` (the FR-277 supplied-value stop records `CallFailure` carries, X-14) | runtime semantic values and the call-surface vocabulary that S3 checking, S6a evaluation and a backend share | External contract (see below) |
| W | `filament-walk` crate (external, `agent-ix/filament-walk`): the shared `no_std` walker toolkit (ADR-030 FR-356): an explicit heap stack of typed frames with enter and exit callbacks, Kani-verified, with no features | walk traversal for every stage | External contract (see below) |
| C | `filament-checked` crate (external, in `agent-ix/filament-eval`): the shared checked-term leaf (FR-400). It holds the checked terms S3 produces and S6a reads: the expression-term arena (`Node`, `NodeId`, `NodeKind`, `CheckedBody`, `CheckedNode` and their operator and literal types), the checked `DispatchTable`, `CheckedExpression`, the evaluation-visible `CheckedGraph` with its scope view (type environment, enum member index, operation table, dispatch operations, imported graphs by exported callee), clause records stripped of spans and forms, `Operator` and the semantic-graph projection, model correspondence and occurrence map, `PackageId`, `AdmittedIntegerDivision`, `Capability`, `DeclarationKey`, `OperationKey` and `DomainPackageRef` as values, and the admitted-operation data. Its `construct` module is the only way to build a checked term (T12-G) | S3 output and S6a input | External contract (see below) |
| E | `filament-eval` crate (external, in `agent-ix/filament-eval`): the shared evaluation-core leaf (FR-262, FR-401). It holds the FR-262 interface (the host-body registry and its admission result, the admitted signature, the session, its step and the body contract) and the evaluation result vocabulary: `Evaluation`, `CallFailure` and the S6a result types `FamilyOutcome`, `FamilyResult` and `EvalOutcome`. It reads a checked closure only through the contract it defines, which `fsl-eval`'s std reference adapter implements. It joins FB-05's shared-leaf class; RT → `filament-eval` and CG → `filament-eval` are permitted FB-05 edges. | the interface S6a, RT and CG call to evaluate checked code | External contract (see below) |
| EC | `filament-eval-corpus` crate (external, in `agent-ix/filament-eval`): the FR-402 evaluator corpus. It holds the `filament.evaluator-case/v1` case record, the bundle loader and its refusals, the case-admission contract an implementation supplies, and the compared record built from an E `Evaluation` or `CallFailure` and a K meter. It is a `std` crate, not a `no_std` leaf; it evaluates nothing. It is in its own repository, so FR-059 classifies an edge into it as no ecosystem repository; the root crate's evaluator differential integration harness and CG may each take a dev edge to it. | the evaluator differential corpus | External contract (see below) |
| F | `absence` < `json_number` < `serde_object` < `wire_format` < `source` (with `source_map`) < `selection` < `diagnostic` | foundation | [Policy](../architecture/layering.toml) |
| 1 | `token` < `lexer` < `cst` < `format` (moved from the tool layer by ADR-029 OP-1: the `format` library operation) | S1 | [Policy](../architecture/layering.toml) |
| 2 | `fsl-forms` crate: `forms` core < family form builders | S2 | [Policy](../architecture/layering.toml) |
| I3 | `fsl-source` crate root < `preflight` | S0 intake adapter | [Policy](../architecture/layering.toml) |
| 3 | `semantic_value` < `model` (with `model::intake`, and with `model::reward`, the FR-185 `RewardEvaluator` port that layer 5's S6a evaluator implements and S3's caller supplies) < `library` (with `ImportView`) < `check` core (`CheckContext`, family checker trait, the checker-side record that holds a C checked graph with its source-region table; the shared checked types are in C) < family checker modules (amended by ADR-025 §12: the protocol checker classifies accesses in a weak `parallel` and raises its refusals) (amended by ADR-020 §9: the `Relation` checker holds the refinement checker and `CheckedRefinement`) (amended by QSL-4180 and QSL-4414: `fsl-semantics` names `filament-contract-model` outside `check/` for the public v2 wire types it consumes and carries, in `model::intake`, `model::state`, `model::carried`, `library` and `value::member`. `check/` names only the accounting vocabulary it shares with the producer (`NativeJoinBudget`, `NativeJoinChargeKind`, `NativeJoinDeniedCharge`, `NativeJoinLocus`, `NativeJoinLocusSource`), which is not a wire form, and `CheckedUseLocationSlot`, the consuming-slot vocabulary [FR-531](../functional/FR-531-evaluate-from-a-checked-package-read-from-its-bytes-alone.md) has the producer retain; FR-060-AC-13 checks this) | S3, I1, I2 binding and view | [Policy](../architecture/layering.toml) |
| 4 | `package` | S4, I2 byte reader (verification calls `library`) | [Policy](../architecture/layering.toml) |
| 5 | `value::expression` core (S6a) < family evaluators under `value::expression`, including the state and temporal evaluators < `simulation` (amended by ADR-018 LA-2: with FR-120's `ModelSystem`, the model subject and the property-automaton translation) | S6a | [Policy](../architecture/layering.toml) |
| R | `route` (#185 registry and router) | candidate sets over S4 before E7; after E7, the `BackendId` of each item settled `supported`, read from the FR-331 dispositions as wire. The backend is chosen only by the `BackendId` argument. | [Policy](../architecture/layering.toml) |
| tool | `complete::editor`, `complete::edit` | tooling over S1 | [Policy](../architecture/layering.toml) |
| 6 | `fsl-replay-base` | Internal replay envelopes, wire readers, limits and shared data. The replay facade exposes the supported operations and owns higher settlement. The base has no dependency on the facade, including in tests. | [ADR-039](../architecture/replay-base-split.toml) |
| 6 | `fsl-replay-spine` | Internal source compilation, request admission, call sites and the checked unit lifecycle. Uses base vocabulary. The facade owns clause execution, protocol settlement and their reports. | [ADR-039](../architecture/replay-spine-split.toml) |
| 6 | `fsl-replay-certificate-check` | Independent certificate validation, request decoding, replay subject construction and B-11 recompilation. Uses base and spine. Settlement and engine execution remain above it. | [ADR-039](../architecture/replay-certificate-check-split.toml) |
| 6 | `replay` | the CG-facing replay facade: S1 to S4 recompile, then S6a. Its public API includes the #231 envelopes. Amended by ADR-018 LA-3: also the model-check verdict types, the `replay_model_trace` arm, the proof certificate checkers and the model-check settlement map. It may also read layer R's item-obligation and reduction vocabulary (`fsl_route::deadlock`, `fsl_route::reductions`) and `fsl_route::Registry` in `build_inventory`; R imports nothing of layer 4 or 6 | [Policy](../architecture/layering.toml) |
| H | `fsl-hybrid-reference` crate: the first-party reference hybrid solver (FR-1019), an implementation of the `HybridProvider` trait that layer 6's `hybrid` module defines. Added by FR-1019, above the qualified core: its proofs are trusted only through the layer-6 certificate checker (FR-751), so the solver itself needs no qualification. Its dependents are layer A, which registers it through `Engine::hybrid` in `Engines::fsl_with_reference_hybrid()`, and the root crate; nothing in layers K to 6, R, tool or `fsl-command` depends on it. It sits below A because A builds the engine set that holds it, and the trait it implements lives in layer 6 for the same reason, so no edge points from H up into A | S6c by the reference hybrid provider | [Policy](../architecture/layering.toml) |
| A | `fsl-engine-kernel` < `fsl-monitor` (runtime monitor library) < engine families including `fsl-engine-explicit`, `fsl-engine-zone`, `fsl-engine-statistical`, and `fsl-engine-protocol` < `fsl-analyze`: `analyze` (dispatch and item adapters) < `plan` (the FR-753 verification-plan coordinator) < `monitor_root` (offline monitor entry). ADR-040 A2 `fsl-engine-zone` owns EN-6/EN-7, `fsl-engine-statistical` owns EN-4, `fsl-engine-protocol` owns protocol analysis, and `fsl-engine-plan` owns FR-650 plan search and source planning; `fsl-analyze` retains their facade paths. Added by ADR-029 CB-3, above the qualified core. Its dependents are the root crate, `fsl-command` (which serves `native-analyze/1` and the run request's `verification_plan` member through it, FR-621, FR-1038) and the orchestrating driver; nothing in layers K to 6, R or tool depends on it. Layer A may name `filament-contract-model` for the v2 wire read result and its read-budget and refusal types, as layer 6 does (the checked graph is outside this edge). It may name `fsl-cst`'s `ParserContext` as a caller-owned handle (NFR-141-AC-10); it calls no S1 stage function. `fsl-forms` is a dev dependency only, for tests | S6c; offline `monitor_root` | [Policy](../architecture/layering.toml) |
| P | `fsl-inspect` crate: `inspect` < `render`. Added by ADR-029 §9, above the qualified core. Its dependents are the root crate, the orchestrating driver and `fsl-command`; nothing in layers K to 6, R, tool or A depends on it. `fsl-command` names it only as the source-renderer adapter (`render_sources`, which the driver calls) and for the diagnostic pair catalog (`fsl_inspect::CATALOG_PAIRS`, FR-286); it calls no inspect view. P itself names `filament-contract-model` for `CheckedNodeId` and `CheckedCapability` (ratified, QSL-4180) | typed views and their rendering | [Policy](../architecture/layering.toml) |
| X | `fsl-jit` crate: the JIT execution backend behind layer 5's `ExecutionBackend` seam. Added by ADR-029 EB-7, above the qualified core. Its dependents are the root crate and the orchestrating driver, which pass it to `execute`; nothing in layers K to 6, R, tool, A, P or `fsl-command` depends on it | S6a by a non-reference backend | [Policy](../architecture/layering.toml) |
| command (outside core) | `fsl-command` crate: `formal_source` < `command`, including its one request decoder, bounded filesystem intake and native result projection. It calls the stage APIs in DAG order and makes no semantic decision of its own. Its ratified edges (QSL-4180) are: `fsl-eval` (S6a and S6c orchestration, T-13); `fsl-package` (the S4 artifact it passes between stages); `fsl-route` (S5); `fsl-forms` (the S2 parse entry and form types); `filament-checked` (`DeclarationKey`, which `fsl-eval`'s model input requires); `filament-eval` (`FamilyOutcome` and `CallFailure`, matched on S6a results, a direct leaf edge under X-14); `fsl-inspect` (the source-renderer adapter and the diagnostic pair catalog, see layer P); and `fsl-source`, optional under the default feature `filament-extraction`, for request-file extraction (see X-4). `filament-observation` is a dev-dependency only; `filament-specification-qualification` is dev-only for published fixture bytes and private composition assertions in `composition_authoring_tests`. | FR-027 and FR-100 request-file preparation and orchestration | [Policy](../architecture/layering.toml) |
| driver | the orchestrating driver crate that calls both FSL and CG, from S1 through the FR-331 terminal record (T-13, implemented by #248; #225 accepts its design). It is the crate `filament-driver` in its own repository, agent-ix/filament-driver, downstream of FSL and CG. Nothing depends on it, so the FSL and CG gates never build it. | orchestration across repositories | External contract (see below) |

The policy's `packages` entries map every workspace package to its layer;
`external` names the shared and ecosystem packages that an allow-list may name.
The crate graph in §7 illustrates the design; the policy is authoritative for
allowed crate edges. Source-level construction and facade boundaries remain
under FR-060, and qualified-core ambient-input checks remain under FR-284.

Layer A remains below the command layer: no layer-A crate, including
`fsl-monitor`, may depend on `fsl-command`. Offline `monitor_root` belongs to
`fsl-analyze`; callers reach it through the higher-level analysis facade.
`fsl-command` may depend on `fsl-analyze`, but the runtime monitor library
does not depend upward on the command adapter.

The root crate, `filament-spec-language`, keeps editor tooling and the remaining
seam modules recorded in this decision, and builds no user binary (FR-287). Its dev-only
`agent-ix-extraction-frontend` edge serves the root integration fixtures that
exercise lift-to-replay routes; no shipped root module uses it. The evaluator
differential integration harness uses the EC corpus through a dev-only
`filament-eval-corpus` edge. `command` and
`formal_source` live in `fsl-command`; the root defines and re-exports
neither module. Other seam modules stay in the root crate until their
owning change deletes them there. No core crate depends on `fsl-command`;
the existing FR-284 direction and ambient-input rules remain unchanged.

Rules that close the ADR-010 OBS-016 cycles:

- **`diagnostic` is foundation.** It holds codes, typed causes and a
  foundation-level locus. It does not embed `linking`, `runtime` or IR types.
  `source` returns typed source errors and never constructs a `Diagnostic`. A
  stage converts its own location into the foundation locus when it emits a
  diagnostic. This breaks the SCC S1 two-cycles diagnostic↔linking,
  diagnostic↔runtime and diagnostic↔source. The other S1 two-cycles,
  checking↔linking and linking↔native_model, lie inside SEAM-1 and are removed
  with it (M-6). The locus is ADR-013 T-5's `Locus` (`Region`, `Occurrence`,
  `Artifact`), which uses the kernel `Location` (DA-13). The catalog
  vocabulary a cause maps into (`Category`, `CatalogCode`, `CatalogCoded`,
  `UndefinedCoded`, `UndefinedRecord`, `UndefinedReason`, `InternalFault`)
  is in SV's `catalog` module (X-14), so E names it without F; `Code`,
  `RefusalRecord`, `Locus` and the record builders stay in F.
- **K is a leaf.** `filament-exact` depends on no FSL module and no ecosystem
  crate, so K → `model` → K cannot exist. It is `#![no_std]` and uses only
  `core` and `alloc`, so a no_std consumer depends on it directly. Each kernel
  `Value` and `ValueType` payload is a kernel shape (ADR-013 T-6, against the
  AD-016 Shared-type row as amended by QC-15, QC-21 and QC-22):
  `Value::Quantity` carries the kernel `Quantity` (a magnitude and a
  `UnitId`), `Value::Enum` carries an `EnumMember` (a `VariantId` and its
  rank), `Value::Reference` carries an `ObjectReference`, and
  `Value::Population` carries the opaque `PopulationId` structural-key newtype
  (QC-21). `ValueType::Population` carries its count only. The
  `PopulationBinding` a `PopulationId` names is FSL `model`'s. The kernel
  `Refusal` carries the kernel's own typed causes; F `diagnostic`, which
  maps each one to an SV `CatalogCode` (ADR-013 T-6, O-17).
  Semantic values that are not kernel types live above K. The
  `invalid_semantic_graph` refusal vocabulary, the `Stop` carrier,
  quantities, the unit graph's runtime half, the structural enum declaration
  and the runtime enum values, the definition refusal vocabulary and the
  FR-143 registry (`TypeEnvironment`, `ObjectTypeDeclaration`) with its
  FR-149 checked equality are in SV (`filament-semantic-value`), and so is
  the call surface a backend names when it calls checked code: the checking
  mode and limits, the expression location, the argument-admission refusal
  and the loss records.
- **W is a shared leaf.** `filament-walk`, in its own repository `agent-ix/filament-walk`, depends on no crate: it is
  `#![no_std]`, uses only `core` and `alloc`, and has no features, so no
  feature unification can bring `std` or `stacker` into it. SV, F and every FSL layer
  may depend on it, and so may IR, RT and CG (FB-05's shared-leaf class),
  each as a git dependency at `branch = "main"`. K stays a leaf with no dependency and keeps its
  hand-written iterative traits (ADR-030 D-4.7).
