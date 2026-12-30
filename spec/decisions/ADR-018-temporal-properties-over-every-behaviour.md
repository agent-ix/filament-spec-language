---
id: ADR-018
title: "Temporal properties over every behaviour of a model"
type: ADR
relationships:
  - target: ix://agent-ix/tl-mltl/FR-043
    type: depends_on
  - target: ix://agent-ix/filament-mltl/FR-007
    type: depends_on
  - target: ix://agent-ix/filament-mltl/TC-001
    type: relates_to
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-012
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-013
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-014
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-016
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-017
    type: relates_to
  - target: ix://agent-ix/filament-spec-language/FR-057
    type: relates_to
  - target: ix://agent-ix/filament-spec-language/FR-069
    type: relates_to
  - target: ix://agent-ix/filament-spec-language/FR-070
    type: relates_to
  - target: ix://agent-ix/filament-spec-language/FR-072
    type: relates_to
  - target: ix://agent-ix/filament-spec-language/FR-075
    type: relates_to
  - target: ix://agent-ix/filament-spec-language/FR-097
    type: relates_to
  - target: ix://agent-ix/filament-spec-language/FR-098
    type: relates_to
  - target: ix://agent-ix/filament-spec-language/FR-101
    type: relates_to
  - target: ix://agent-ix/filament-spec-language/FR-120
    type: relates_to
  - target: ix://agent-ix/filament-specification/FR-090
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-839
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-488
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-161
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-181
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-243
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-250
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-290
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-331
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-360
    type: depends_on
---
# ADR-018: Temporal properties over every behaviour of a model

## Context

FSL has three ways to look at the behaviour of a model today, and none of
them gives a verdict over every behaviour for a temporal property.

- **Finite exploration.** FR-101 implements FSpec FR-181: canonical
  breadth-first exploration over any `TransitionSystem`, with state keys,
  frontiers, `Limits{max_states, max_transitions}`, the `max_depth` horizon
  and `Outcome{Exhaustive, BoundReached, Bounded, Cancelled, Stopped}`. FR-120's `ModelSystem` supplies
  the successor relation of a checked state model: an operation applied to an
  argument vector from finite parameter domains, enabled when its effective
  precondition holds, times every post-state in its frame that satisfies its
  postcondition. Exploration checks state invariants only, as findings.
  ADR-016 §6 keeps every exploration result out of proof accounting.
- **Trace evaluation.** ADR-014 A-4 evaluates a temporal clause over one
  given trace: bounded profiles over a finite trace, the infinite-trace
  profile three-valued over a finite prefix and exactly over a fair lasso.
  This is replay and monitoring of a supplied trace.
- **Negotiated proof.** ADR-014 A-5 sends proof of an infinite-trace claim
  through negotiation only, and FSpec FR-161-AC-7 settles it `unsupported`
  with a warning while no liveness backend is registered. No liveness backend
  exists. The SMT backend is planned in the contract IR lane and is not
  built; FSL contains no SMT code.

FSpec supplies the semantics this record builds on. FSpec FR-161 defines
infinite-trace meaning for `always`, `eventually`, `until`, `release` and the
past operators, states that fairness filters traces before evaluation, that a
counterexample is a finite prefix plus a loop, and that finite prefixes or
absence of a counterexample never prove infinite satisfaction. FSpec FR-090
fixes four profiles; three are bounded (interval on every operator) and
`filament.temporal.infinite-trace/v1` admits no interval today, which §11 and
QS-13 change. FSpec FR-360 maps `proved`, `refuted`, `inconclusive`, `unsupported` and
`failed` onto the FSpec FR-241 execution, FR-242 truth and FR-243 settlement
basis axes. FSpec FR-243's bases are `closed-scope`, `decisive-witness`,
`decisive-counterexample`, `unsettled` and `unavailable`.

FSL's result vocabulary is ADR-013 O-16's ten categories and
`fsl_replay::TerminalValue` (`Proved{basis, certification}`, `Tested`, `Refuted`,
`Declined`, `Unsupported`, `Incomplete`, `Failed`, and the `Inconclusive`
variant ADR-013 C-09 adds), with `InconclusiveCause`
(`KaniVacuousProof`, `ReplayParity`, `ReplayRefused`) and `IncompleteCause`
(`TimedOut`, `Cancelled`, `ResourceExhausted`).

"FSpec FR-nnn" names a filament-specification requirement; a bare FR id is an FSL
requirement. FSpec FR-360 is the infinite-trace result disposition
vocabulary. Item ids `TP-`, `V-`, `SM-`, `EN-`, `FA-`, `CX-`, `DS-`,
`QS-`, `RU-`, `DL-`, `IV-` and `UE-` are local to this record. Other artifacts cite
them as `ADR-018 SM-2`.

## Decision

### 1. Property forms with an every-behaviour verdict

A temporal claim over a **model subject** (§2) gets an every-behaviour
verdict in four forms. The form is computed by the S3 TemporalTrace `check`
from the checked formula and recorded beside the claim's requirement record.

| ID | Form | Profile | Shape | Engines that settle it (§3) |
| --- | --- | --- | --- | --- |
| TP-1 | Reachable-state invariant | infinite-trace | `always holds(I)` where `I` is a state predicate, including an `invariant` clause named by the request | explicit-state (exhaustive); SMT k-induction (inductive); SMT unrolling (refutation, bounded-to-k); Kani bounded model checking (refutation, bounded-to-k; EN-8) |
| TP-2 | Bounded MLTL | event-position false-extension | any bounded-profile clause. With activation `on origin` its truth on a behaviour depends only on the first `h + 1` positions, `h` its ADR-014 TR-4 horizon. With activation `on each` it holds at every activating position, which makes it an unbounded safety property | `on origin`: explicit-state (exhaustive) and SMT unrolling to `h` (bounded-complete), and Kani bounded model checking (refutation, bounded-to-k, never bounded-complete; EN-8). `on each`: as TP-3 |
| TP-3 | LTL safety | infinite-trace | a formula in ADR-014 A-4's safety fragment, which admits interval operators (IV-4) | explicit-state (exhaustive); SMT k-induction (inductive); SMT unrolling (refutation, bounded-to-k); Kani bounded model checking (refutation, bounded-to-k; EN-8) |
| TP-4 | LTL liveness | infinite-trace | any other admitted infinite-trace formula, including one with interval operators nested under unbounded ones (IV-1), with its fairness constraints (§4) | explicit-state (exhaustive); SMT lasso unrolling (refutation, bounded-to-k); Kani lasso bounded model checking under the fairness constraints (refutation, bounded-to-k; EN-8) |
| TP-5 | Refinement | infinite-trace | a refinement declaration between two model subjects (ADR-020), with a safety half (the initial-state and step rules) and, when the abstract fairness set is non-empty, a liveness half. Amended by ADR-020 | explicit-state (both halves, exhaustive); SMT per-step simulation (safety half, inductive, ADR-020 RE-2); SMT unrolling (refutation, bounded-to-k, ADR-020 RE-3) |

The model subject admits two profiles: event-position false-extension and
infinite-trace. Both read one admitted semantic-event position per step, and
a model's behaviour is a sequence of steps. Amended by ADR-026: a model with a
`time` member also admits the timed profile through a `model-time` clock
binding, whose intervals count time units of the model's time source
(ADR-026 CB-1 to CB-5); a claim with no `clock` clause binds its selected
profile's default, `model-time` under the timed profile and `model-steps`
under every other (ADR-026 CB-5; FSL FR-942), and its claims take the forms TT-1 to
TT-4 and the verdicts of this section (ADR-026 DF-4, TV-1). The fixed-sample and
timestamped-event profiles need a clock that a model behaviour carries no
value for, so a claim under either over a model subject settles
`unsupported`, `unsupported-requested-capability`, at negotiation.

Each model subject also gets one derived **deadlock-freedom** item, a TP-1
invariant, unless its state model opts out (§10, DL-3). Amended by ADR-025
§14: a subject whose resolved memory model is weak and that has a
non-atomic shared access also gets one derived race-freedom item, a TP-1
invariant with no opt-out (ADR-025 DR-4).

**Verdict kinds.** Each verdict is one FSpec FR-360 label
with one FSpec FR-243 basis, carried by an existing `TerminalValue` variant.
The strength of a proof is the basis plus a `ProofBasis` member that this
record adds to `TerminalValue::Proved`. No new result axis, category or label
is added.

The default-mode obligations below describe the coordinated QSL-5104
migration. Until it lands, FR-127 still governs native settlement,
including existing counterexample replay and closure/component checks.

| ID | Verdict kind | Meaning | FSpec FR-360 label | FSpec FR-243 basis | `TerminalValue` | O-16 category |
| --- | --- | --- | --- | --- | --- | --- |
| V-1 | Exhaustive | Every admitted behaviour of the subject was examined | `proved` | `closed-scope` | `Proved{basis: Exhaustive, certification}`. `Uncertified` if EN-1's result was not independently checked. `Certified` when the requested PC-3 or PC-4 check accepts | success |
| V-2 | Bounded-complete to `k` | Unrolled to depth `k` at or past the formula's horizon (TP-2 `on origin` only), so every behaviour is decided | `proved` | `closed-scope` | `Proved{basis: BoundedComplete{depth: k}, certification}`: `Certified` once PC-6's check verifies the solver's certificate, `Uncertified` when the certificate is absent or unverifiable (PC-1, PC-6) | success |
| V-3 | Proved by induction at `k` | The property is `k`-inductive: it holds in the first `k` steps of every behaviour, and any `k` consecutive states of the declared types that satisfy it have only satisfying successors | `proved` | `decisive-witness` | `Proved{basis: Inductive{depth: k}, certification}`: `Certified` once PC-6's check verifies the solver's certificate, `Uncertified` when the certificate is absent or unverifiable (PC-1, PC-6) | success |
| V-4 | Refuted | A violation on an admitted behaviour, including a claim that evaluates undefined (UE-1). A requested replay independently checks the submitted counterexample (§5) | `refuted` | `decisive-counterexample` | `Refuted` | violation |
| V-5 | Bounded-to-`k` | The engine completed its analysis to depth `k` and found no counterexample of length at most `k` | `inconclusive` | `unsettled` | `Inconclusive(BoundReached{depth: k})` | inconclusive |
| V-6 | Inconclusive, other cause | `InductionNotClosed{depth: k}`: the induction is not closed at `k`, whether the step case has a counterexample-to-induction or the solver did not decide a base, step or EN-2 query at `k`. A solver stop settles by the first of these that applies, so no stop has two causes: a tripped cancellation handle is V-7 `Cancelled{source}`; the backend's own wall-clock limit is V-7 `Incomplete(TimedOut)` (FSpec FR-331 `timed-out`); a stop under a request limit that bounds the SMT run is V-7 `LimitReached` (FR-182 names which limits do); only the solver's own undecided answer (`unknown`), including an internal resource stop that no request limit names, settles here. A solver crash or unparseable solver output is no stop: it settles `Failed`. The cause means only that the induction is not closed at `k`, and FSpec's `induction-not-closed` (FR-363, FR-399) carries the same meaning. `UndecidedSuccessor`: a contract conjunction was refused during expansion, with no clause false and none undefined, so the successor relation is not exactly known (FR-120 `ContractUndetermined` with a `Refused` evaluation); an undefined one refutes (UE-6). `CertificateRejected{rule, at}`: the core checker rejected EN-1's proof certificate (PC-2). `NoInitialState`: the subject has no initial state (ADR-016 EX-10). `ReplayParity` and `ReplayRefused`: as ADR-013 C-09. `MappingUndetermined`: a refinement mapping row, step-row argument or history update was refused or incomplete, or a history update left its declared type, at a reachable state (amended by ADR-020 RE-4). Amended by ADR-027 AE-4: `InstanceBoundReached{bound, states}`, a run over an `on each` protocol that completed with no counterexample and reached `max_live_instances` (default 3). Amended by ADR-025 MV-1: `MemoryBoundReached{bound, states}`, a run over a weak `parallel` that completed with no counterexample and reached `max_store_buffer` or `max_messages` (ADR-025 MB-4). Amended by FR-125 and FR-127: `NoInstance`, an item with zero instances, reported before any state is explored (wire cause `no-instance`, FSpec FR-331). | `inconclusive` | `unsettled` | `Inconclusive(cause)` | inconclusive |
| V-7 | Limit reached | A finite owner-specific run bound stopped the analysis before it completed its method: `max_states`, `max_transitions`, `max_automaton_states` (IV-6), `max_candidates`, and the SMT engines' own bounded encoding and solver settings (EN-2, EN-3; FR-315 and FR-182). Each engine applies published search and value-size bounds. A terminal stop identifies the applicable bound. A diagnostic step counter may report visited work. The `max_depth` horizon is not a resource limit: a run that completes it settles V-5 and the record states `k`. Every engine also receives a finite deadline and a direct cancellation handle. A reached bound settles `incomplete` with `LimitReached{limit, value, setting}` (FSpec FR-331 `limit-reached`); deadline expiry or requested cancellation settles `incomplete` with `Cancelled{source}` (`deadline` or `requested`; ADR-029 FR-276). Each stop is recorded only through its typed common cause. | `failed`, execution `resource-incomplete` | `unavailable` | `Incomplete(LimitReached{limit, value, setting})` or `Incomplete(Cancelled{source})` | incomplete |
| V-8 | Unsupported | No candidate settles the form; or a profile the model subject does not admit. Amended by ADR-019 AM-4: no candidate advertises a fairness kind the clause uses (ADR-019 SV-1); or a clause with a fairness constraint is evaluated over a supplied trace, cause `MissingFairnessPremise{constraint}` (ADR-019 SV-2) | `unsupported` | `unavailable` | `Unsupported(cause)` | unsupported. Amended by ADR-025 MV-1: no candidate advertises the subject's resolved memory model. |

`ProofBasis` is `Checks{success_checks}` for a positive-check Kani proof
(wire basis `bounded-proof`, `Uncertified`), `Exhaustive`,
`BoundedComplete{depth}` and `Inductive{depth}`. Zero-check,
cover-unsatisfied and vacuous Kani outcomes are
`Inconclusive(KaniVacuousProof)` with no `ProofBasis` or certification.
Amended by ADR-022 GV-1: `ProofBasis` also has
`Witness{sources}`, the basis of a state-graph `possible` claim proved by replayed
witness paths with how each was found, and ADR-022 adds the verdict kinds V-9 (witnessed) and V-10
(refuted by trap) for state-graph claims. `TerminalValue::category` maps
positive-check `Checks` and every other `ProofBasis` to success; Kani
zero-check, cover-unsatisfied and vacuous results use the separate
`Inconclusive(KaniVacuousProof)` value. Amended by ADR-024 SV-1: a statistical result is not a `ProofBasis`
member; it settles as `TerminalValue::Measured`, which is never `Proved`. `InconclusiveCause` gains `BoundReached{depth}`,
`InductionNotClosed{depth}`, `UndecidedSuccessor`, `NoInitialState` and
`CertificateRejected{rule, at}`; amended by ADR-022 RU-5, it also gains
`WellDefinednessUnchecked{sources}`, witnesses found on a run that did not
check well-definedness everywhere. Amended by FR-125 and FR-127: `InconclusiveCause` also gains `NoInstance`, written `no-instance` on the wire (FSpec FR-331). `IncompleteCause` gains `LimitReached{limit, value,
setting}`, FSpec FR-331's `limit-reached`, and `Cancelled{source}`, written
`cancelled{source}` (V-7). `TerminalValue::Proved` carries
`certification: Certification`, `Certification::{Certified,
Uncertified, Trusted}`, beside its basis; every `Proved` carries exactly
one value. A positive-check Kani `Checks` proof is `Uncertified` with wire
basis `bounded-proof`; zero-check, cover-unsatisfied and vacuous Kani
outcomes are `Inconclusive(KaniVacuousProof)`, with no proof basis or
certification (PC-1). Amended by ADR-028 XV-1, XV-4: `ProofBasis` gains `ExactValue{value,
reductions}` and `ValueBounds{lower, upper, method, reductions}` for exact
probabilistic results. A requested independent check can establish
`Certified`. `IncompleteCause` gains `PrecisionBudget{lower, upper}`.
A rejected EN-5 certificate settles `CertificateRejected` by PC-2.
Amended by ADR-019 AM-4: `TerminalValue::Unsupported` gains the cause
`MissingFairnessPremise{constraint}`; EN-1's provider manifest advertises the
fairness kinds it decides, `weak` and `strong`; and a refuted TP-4 item's
terminal record may carry the `fairness.strong-would-exclude` diagnostic
(ADR-019 SV-6), which changes no verdict. Amended by ADR-026: `ProofBasis` also has `ZoneCertified` (a zone-engine
proof whose certificate the checker accepted), `ClosedForm{analysis}` (a
schedulability analysis whose evidence was recomputed) and
`BoundedSolver{method, horizon, jumps, exhaustive}` (a sound hybrid solver result within
its bounds) and `InductiveSolver{method}` (a sound inductive hybrid
enclosure), each mapped to success, the first two `Certified` and the hybrid
two `Uncertified`, from a solver with no core checker (PC-1); a
rejected zone certificate or closed-form evidence settles
`CertificateRejected` or `ReplayParity`; `InconclusiveCause` also has
`NoAdmittedBehaviour`, `LassoNotConcretized`, `SufficientTestFailed`,
`SolverInconclusive` and `InsufficientHorizon` (ADR-026 TD-6, EZ-8, CF-4,
RT-6, HY-2).

**Proof certificates.** QSL-5104 owns the coordinated default-mode change.
Until it lands, keep the current FR-127 checked and replayed outcomes.
After the migration, the default computes and returns the ordinary result
without building, writing, retaining, or building and discarding evidence
and without independent rechecking. Explicit evidence and check requests
retain their acceptance and failure rules. A qualified-core checker
recompiles the package, re-admits the subject and rebuilds the proof with
its own code. Independent acceptance establishes `Certified` (LA-3).

| ID | Rule |
| --- | --- |
| PC-1 | **Certification label.** Every `proved` carries exactly one `Certification`, which says who stands behind the proof. `Certified`: the qualified core independently establishes the proof, either by recomputing the proof result or by a core checker accepting its certificate (PC-3, PC-4, PC-6, and the checkers of ADR-020, ADR-022, ADR-023, ADR-026 and ADR-028). `Uncertified`: a first-party engine or solver proved it and no core checker re-checked it, including a positive-check Kani `Checks` proof (ADR-029 CB-2), with wire basis `bounded-proof`; also a native engine or method with no core certificate checker, a symmetry- or partial-order-reduced proof (ADR-021 RV-1), a proof under a state constraint (ADR-021, FR-160), a hybrid `BoundedSolver` proof (ADR-026 HY-2), or an SMT `BoundedComplete` or `Inductive` proof (EN-2, EN-3) whose certificate is absent or that PC-6's checker cannot verify. A zero-check, cover-unsatisfied or vacuous Kani outcome is `Inconclusive(KaniVacuousProof)` with no proof basis or certification. `Trusted`: a third-party plugin proved it, and the core runs no check of it (ADR-029 RU-4). A proof with one of these three labels settles `proved` with its basis and O-16 category success; a zero-check or cover-unsatisfied Kani result and a rejected certificate settle `inconclusive` (PC-2), including rejection by the hybrid certificate checker (FR-751). Amended by FR-1052: under a request that requires certified proofs, an `Uncertified` or `Trusted` proof settles `inconclusive`. That policy is off by default. The label is the `certification` member of the FSpec FR-331 `proved` result (QS-6), and a renderer shows it beside the verdict. FSL's settlement map sets it for EN-1 and SMT `Proved` outcomes (FR-127, DS-2). In independent-check mode it calls the corresponding checker, including PC-6 for SMT. CG's C-09 map settles Kani outcomes as stated in ADR-013 C-09. |
| PC-2 | **Rejected certificate.** A certificate the checker rejects settles the item `inconclusive`, basis `unsettled`, `Inconclusive(CertificateRejected{rule, at})`, naming the check rule that failed and the product state it failed at. It never settles `proved`. |
| PC-3 | **Closure certificate (safety).** For a TP-1, TP-2 or TP-3 item and the deadlock-freedom item, requested evidence includes `ClosureCertificate{states}`: the product states it explored, each as its model state's `filament.simulation.state-key/v1` key (the canonical RFC 8785 byte string of the state, used directly) and its automaton state's canonical key (the translation's canonical encoding of the automaton state, independent of the order states were materialized). The check: (a) every initial product state is in `states`; (b) from the initial product states, the checker expands each reached state through `ModelSystem`, the property automaton and the terminal rules (SM-4), and every successor product state is in `states`, so the reached set is closed under the transitions and contains every reachable product state; (c) no reached state is bad: its monitor state rejects (a TP-2 closure at a terminal state included), it is deadlocked (DL-2) and the item is the deadlock-freedom item (a deadlock changes no authored claim, DL-6), its letter is undefined (UE-1), or its expansion evaluates a contract conjunction undefined (UE-6) or refused (V-6). The checker expands only states in the certificate, so its work is bounded by the certificate's size. Specified by FR-338. |
| PC-4 | **Component certificate (liveness).** For a TP-4 item, requested evidence includes `ComponentCertificate{closure, components}`: a PC-3 closure and a partition of its states into components listed in topological order, each with a witness: `Trivial` (one state with no edge to itself), `MissingAcceptance{set}` (no state of the component lies in that acceptance set of the generalized Büchi automaton), or `UnfairWeak{constraint}` (a weak constraint of the clause's fairness set enabled at every state of the component and taken by no edge with both ends in it). The check: (a) PC-3 (a) and (b), and PC-3 (c) without the monitor rule; (b) the components partition the reached states; (c) every edge the checker computes goes from a component to itself or to a later one; (d) every component's witness holds. By (c) every cycle lies inside one component, so no fair accepting cycle exists. Amended by ADR-019 AM-7: a fourth witness, `UnfairStrong{constraints, sub}`: every strong constraint the component fails, each taken by no edge with both ends in it, and `sub`, the component's states at which none of them is enabled, partitioned in topological order with a witness each; the check applies (b) to (d) to `sub` within the component. EN-1 builds the certificate from its second-phase SCC decomposition, listing each SCC with the first witness that holds for it. Specified by FR-339. Amended by ADR-025 MF-2: a fifth witness, `UnfairVisibility{constraints, sub}`: every listed visibility pair has an edge with both ends in the component on which the thread loads the location and no edge of the component on which it loads the location from its mo-last message, and `sub` partitions the component's states over the subgraph without those edges; the check applies (b) to (d) to `sub` over that subgraph, and an edge so removed is exempt from (c) and from every witness below it. The visibility fairness member resolves to one resolved constraint per (thread, location) pair, in ascending order of the thread's identity bytes and then the location's identity bytes, after the clause's other resolved constraints; `constraints` indexes them. |
| PC-5 | **Where the checkers run.** The checkers are layer-6 entries in `fsl-replay` beside `replay_model_trace`, inside the qualified core (LA-3), and the requested independent check dispatches to `check_closure` and `check_components` for EN-1 or `check_smt_proof` for an SMT result (FR-127). They reuse the approved `ModelSystem` and value/key types. The checker reconstructs the property from the original checked input with its own `fsl-replay-certificate-check/src/certificate/automaton/translate.rs` implementation. Producer translation, TL programs, guards, marks and reached state cannot supply checker authority (LA-2 and LA-5). |
| PC-6 | **SMT proof certificate.** An SMT `BoundedComplete{depth}` or `Inductive{depth}` result may carry the solver's proof certificate: the SMT-LIB query it refuted and its proof in a named format, cvc5's Alethe first. An `Inductive` certificate carries two queries and proofs, base and step, and both must be refuted. The core checker encodes each query with FR-315 from the recompiled package and subject at that depth, requires each carried query to equal it byte for byte, and checks each proof as a step-by-step refutation using only a named set of checked Alethe rules; a proof that uses `hole`, `lia_generic` or any other unchecked rule, and is not shown wrong, cannot be verified and stays `Uncertified`, as a proof with no certificate does. Accepted: `proved`, `Certified`. Shown wrong (`QueryMismatch`, `ProofStepInvalid`, `NotRefutation`, `ShapeMismatch`): `inconclusive`, `CertificateRejected{rule, at}`. Absent: `proved`, `Uncertified`. Specified by FR-314. |

**Undefined evaluation.** A claim that evaluates undefined on an admitted
behaviour is refuted. This is the well-definedness reading of Dafny and
TLA+: a claim that is not defined on some behaviour does not hold for the
subject.

| ID | Rule |
| --- | --- |
| UE-1 | **Rule.** At each position a claim reads, it reads a *letter*: the value of every atom of the claim there, a `holds` atom through the one clause evaluator (ADR-016 FE-3), and for the deadlock-freedom item DL-1's `P` at a terminal state. A TP-2 `on origin` claim reads positions 0 to `h`; every other form reads every position of the behaviour. A position that a bounded profile's closed-boundary rule supplies past a terminal state is read by that rule and evaluates no atom. When an atom evaluates `Undefined` (the kernel `Outcome::Undefined`, or a family's `FamilyResult::Undefined`) at a position the claim reads on an admitted behaviour, the claim evaluates undefined there, and the item settles `refuted`, basis `decisive-counterexample`, `TerminalValue::Refuted` (V-4), with cause `UndefinedEvaluation{where, cause}`. A finite recorded timed trace is not a behaviour of a subject and is read by FR-642's cursor instead: the first deciding position stands, and nothing after it is read. |
| UE-2 | **Cause.** `where` is FSpec FR-363's site of the undefined evaluation; FSL records it as FR-363 states and keeps no field list of its own. Its position is the counterexample's `trace_position` (ADR-014 TR-2). `cause` is the evaluator's undefined cause as its `UndefinedRecord` (ADR-013 O-16), taken from the first atom in clause-node order that evaluated undefined at `where`. `UndefinedEvaluation{where, cause}` is a `TemporalCounterexample` `kind` (DL-4), so the refuted record carries it with its counterexample. No label, basis, `TerminalValue` variant or O-16 category is added: ADR-013 O-16 and FSpec FR-360 are unchanged. |
| UE-3 | **Counterexample.** The counterexample is a finite prefix from an initial state to the position `where` (CX-1), for every form, safety and liveness alike. Weak fairness is machine-closed (§4), so the prefix extends to a fair behaviour, and the claim is undefined on an admitted behaviour. |
| UE-4 | **First refuting evidence.** An engine reports the first refuting evidence in its canonical order, whether that is an undefined evaluation or a violation. EN-1 reads a position's letter when it creates the product state for that position, since the automaton steps on the letter. Its first phase ends at the first product state, in FSpec FR-181 canonical breadth-first order, whose letter is undefined or whose monitor state rejects: an undefined position ranks like any other violation, the shortest prefix first and canonical transition order after that. Depth and canonical order rank findings within one `over` binding only: across bindings an item reports the first refuted binding in canonical instance order, whatever the depth of another binding's finding (FR-126 "Bindings and ranking", FR-315 rule 4d). A TP-4 item's second phase runs only when the first phase found no undefined evaluation. With `max_depth = k`, EN-1 creates product states up to depth `k`, so V-5 still means no counterexample of length at most `k`. EN-2 and EN-3 conjoin the definedness of every atom the claim reads to the property they encode, so an undefined evaluation is a violation to them as well. |
| UE-5 | **Replay.** CX-3 replays the prefix unchanged, then evaluates the letters of the replayed positions in order. When the first position whose letter is undefined is `where`, with an undefined cause equal to the payload's `cause`, replay settles `reproduced-with-evaluated-witness` and the item `refuted`: reproducing the undefined value at `where` is what reproducing this counterexample means. A defined letter at `where`, an undefined letter before it, a `where` past the replayed positions, or a different cause is a disagreement and settles `inconclusive`, `ReplayParity`. No fairness check applies (UE-3). |
| UE-6 | **Model-side expressions.** An undefined model-side expression at a reachable state refutes the item as an undefined claim does: a contract conjunction that evaluates undefined during expansion (FR-120 `ContractUndetermined` with an `Undefined` evaluation, an undefined precondition guard included) and DL-1's `terminal when P` that evaluates undefined at a terminal state settle `refuted`, cause `UndefinedEvaluation{where, cause}`, with a prefix to that state; it is never read as a disabled step. Replay re-executes the prefix and reproduces it when it evaluates the same expression undefined at `where` with an equal cause. A contract conjunction that is refused, with no clause false and none undefined, leaves the successor relation unknown and settles V-6 `UndecidedSuccessor`. Every engine that settles a claim over a model subject, a tuple of behaviours or a sample applies UE-1 to UE-5 with its own site, which its record names. UE-6 does not cover the abstract protocol side, which FR-148-AC-12 carves out. |

**Length.** The length of a counterexample is its number of transitions,
prefix and loop together. "No counterexample of length at most `k`" is the
one definition of V-5 for every engine.

**Depth is a method parameter.** The unrolling or exploration depth `k` is
the search horizon of a bounded search, not a nesting depth or a modelling
limit; EN-1 takes it as `max_depth`, and every verdict that depends on it
states the `k` it used. It travels with EN-1's run limits, which are B-5
budgets of FSL's own provider with published defaults (IV-6). A run that completes every depth up to `k` has
execution `completed` and truth `pending`, so it settles V-5. A run that
reaches a budget before completing `k` settles V-7.

**Scope.** A verdict holds for exactly its subject (§2): the checked package,
the initial states, the universes and any substituted `ProofBound`s. The
subject is part of the obligation identity (ADR-013 O-09), so a verdict over
one universe is joined only to its own request (ADR-014 §8). Amended by
ADR-025 MM-5: over a protocol subject with a `parallel`, the obligation
identity also binds the resolved memory model of each outermost `parallel`,
whether the source default or the request's selection.

### 2. One semantics for traces and models

| ID | Rule |
| --- | --- |
| SM-1 | **The trace evaluator is the semantics.** The truth of a formula on one trace is the value the layer-5 TemporalTrace evaluator returns (ADR-014 A-4): the bounded profile's own evaluation over a finite trace, exact evaluation over a lasso under infinite-trace (and, under a bounded profile, over a protocol lasso whose loop has no counted step, FR-329), three-valued evaluation over a finite prefix under infinite-trace. Replay, monitors and every model-checking engine use this one definition. |
| SM-2 | **Model subject.** A model subject is a checked package with a state model, a non-empty list of initial states (FR-106 snapshots, admitted as FR-120 states them), the universes of its populations, and any `ProofBound`s. Its successor relation is FR-120's. Amended by ADR-027 PS-1: a protocol subject is a model subject with one checked protocol clause, its `over` and role bindings and its memory model; its successor relation is ADR-027's `ProtocolSystem`, whose steps are the only steps. Amended by ADR-024 PM-8: a probabilistic claim's subject adds the workload the claim names; a random parameter ranges over its support for every claim of this record (ADR-024 PM-6). |
| SM-3 | **Positions.** A behaviour is a maximal path of the successor relation from an initial state. Position 0 is the initial state, observed with an `initialization` anchor. Position `i > 0` is the post-state of the behaviour's `i`-th transition, observed with that transition's operation anchor. This is FR-120's synthesized state observation (ADR-016 ID-10), anchored by the transition the behaviour took. A `holds` atom evaluates through the one clause evaluator (ADR-016 FE-3) over the observation at its position. The step sequence is the event-position sequence authority of both admitted profiles. Amended by ADR-027 PB-1 and PB-2: over a protocol subject, a behaviour is a maximal path of the protocol system, an `attempt` step is observed with its operation's anchor, and every other step with a `protocol` anchor naming its kind and node. Amended by ADR-025 MS-2: over a subject with a weak `parallel`, a memory step (a TSO flush) is a position observed with a `memory` anchor, and an atom reads each shared location's memory value. Amended by ADR-026: over a timed subject each position also carries its time stamp and clock valuation, and the step sequence is the timed profile's admitted order (ADR-026 TS-3). |
| SM-4 | **Terminal states.** A state with no enabled successor is terminal. Every terminal state reads by this rule, whether the model intends it or it is a deadlock (§10, DL-6). Under a bounded profile, a behaviour that reaches a terminal state is a closed finite execution, read with that profile's closed-boundary rule, as replay reads a closed trace. Under infinite-trace, it is extended by a terminal stutter step that repeats the terminal state forever. The stutter step has its own transition identity, enables no operation and is outside every fairness constraint. Amended by ADR-027 PB-4: a protocol state with no enabled protocol step is terminal, and a finished protocol is terminal. Amended by ADR-026: a timed subject reads terminal states over time and extends a behaviour that ends at a quiescent state by this stutter step after positive delays (ADR-026 TS-5, TD-4). |
| SM-5 | **Model verdict.** A formula holds for a subject exactly when SM-1 returns true on every admitted behaviour: every behaviour under a bounded profile; every fair behaviour (§4) under infinite-trace. A refutation is one admitted behaviour on which SM-1 returns false, or on which the claim evaluates undefined (UE-1). |
| SM-6 | **Bounded and unbounded share the definition, not the representation.** ADR-014 TR-3 keeps bounded-profile and infinite-trace operators in distinct representations, and this record keeps that. An interval operator inside an infinite-trace formula is an infinite-trace operator (IV-1), and the translation tracks it by IV-3. Every form reaches the engines through one interface, a property automaton over positions (§3), built by one translation per form. A bounded formula (TP-2) gets a deterministic finite monitor. An infinite-trace safety formula (TP-1, TP-3) and the deadlock-freedom item get a deterministic bad-prefix monitor: the automaton of the formula itself, trimmed to the states from which some infinite run is accepting, then determinized by subset construction, so its one rejecting state, the empty subset, is reached exactly when the prefix read so far is a bad prefix (ADR-014 A-4). A liveness formula (TP-4) gets a generalized Büchi automaton for its negation. Past operators are tracked as automaton state (each past subformula's truth, or its open window, at the previous position), so the automaton stays finite and the product needs no unrolling. |
| SM-7 | **Engine encodings answer to the evaluator.** An explicitly requested independent replay uses SM-1 to check the supplied counterexample (§5). A checked disagreement settles `inconclusive`, `ReplayParity`. Every translation is tested against SM-1 on the FSpec conformance lassos (§8). Code-bound candidate admission follows the original checked program and ADR-013 C-09. The QSL-5104 target default omits independent replay. Existing FR-127 replay remains in force until that migration lands. |
| SM-8 | **Lasso evaluation with past operators.** A lasso has a prefix of `n` positions and a loop of `L` positions, so position `p >= n + L` holds the same model state as position `p - L`. State reads (atoms, the observation and its anchor) wrap: position `p >= n` reads the state of position `n + ((p - n) mod L)`. A subformula's truth wraps only after its past reach is used up. The past reach `R(ψ)` is 0 for an atom; the largest reach of the operands for a Boolean or future operator; `R(ψ) + 1` for a previous-position operator; `R(ψ) + b` for a past interval operator with upper bound `b`, taking the larger operand reach for `since[a,b]` and `triggered[a,b]`; the largest operand reach plus `L` for an unbounded `once`, `historically`, `since` or `triggered`; and the largest operand reach plus `a + L` for a past `[a,*]` operator, which looks back past offset `a` without bound. Every subformula `ψ` is periodic from `n + R(ψ)`: its truth at `p + L` equals its truth at `p` for every `p >= n + R(ψ)`. The evaluator unrolls the loop `m = ceil(R(φ) / L) + 1` times. It evaluates every subformula over the `n + m × L` unrolled positions, with past operators reading back to position 0 and atomic predicates false before it, and reads a subformula at a position past the unrolled positions at the position of the last unrolled loop copy that is congruent to it modulo `L`. Example: on §6's loop (`n = 0`, `L = 3`), `always eventually (holds(a.versionNumber = 0) and once[1,1] holds(a.versionNumber = 2))` has `R = 1` and `m = 2`. The conjunction is false at position 0, which has no position before it, and true at position 3, whose previous position holds version 2; read past position 5 by congruence, it is true at positions 3 and 6 and every third position after, so the formula is true. EN-1 needs no unrolling, because its automaton state carries the past subformulas (SM-6); SM-8 is how the evaluator, and so replay, read a lasso. |

### 3. Engines

| ID | Engine | Where it lives | Forms and verdicts |
| --- | --- | --- | --- |
| EN-1 | **Explicit-state product.** The product of the subject's state graph with the property automaton, explored breadth-first by EN-1's own graph exploration in `fsl-analyze`, in FR-101's canonical successor order and with FR-101's state keys. The product is itself a `TransitionSystem`: its state is (model state, automaton state), its key is (model state key, automaton state index). The engine retains every product edge it explores. Initial states are generated and admitted in order under `max_states`. Admission stops at the first distinct key over the limit. A construction refusal seen before then retains its type and location. Later states are never constructed (FR-126-AC-26). A second phase decomposes the retained graph into strongly connected components and finds a fair accepting cycle (§4). A safety form (TP-1, TP-2, TP-3, the deadlock-freedom item) needs only the first phase: reaching the monitor's rejecting state is a violation (SM-6). At a terminal model state a TP-2 monitor is closed by the profile's closed-boundary rule: it reads the remaining positions of its horizon with every atomic predicate false and every constant unchanged (FSpec FR-091), and the item is violated when that closure reaches the rejecting state. Under infinite-trace a terminal model state continues along its stutter edge (SM-4). | FSL layer A, crate `fsl-analyze`, module `model_check` (LA-1) | TP-1 to TP-4. V-1, V-4, V-5 (with `max_depth`), V-6, V-7 |
| EN-2 | **SMT unrolling.** The transition relation encoded over `k` steps, for bounded violations and for lasso-shaped violations with a loop back-edge inside `k`; fairness constraints are constraints on the loop segment. | the SMT backend in the contract IR lane, reached by negotiation | TP-1 to TP-4 refutation (V-4); V-2 for TP-2 `on origin` at `k >= h`; V-5 otherwise |
| EN-3 | **`k`-induction.** Base case: no violation in the first `k` steps. Step case: `k` consecutive states that satisfy the property, with pairwise distinct states, have no violating successor. | the same SMT backend | TP-1, TP-3 and TP-2 `on each`, through the safety monitor product. V-3, V-6 `InductionNotClosed` |
| EN-8 | **Kani bounded model checking.** One FR-839 transition product searches checked prefixes through `k`. It uses the profile's closing rule at established terminal states. A liveness violation requires ADR-019 BE-6's checked lasso. SM-6 supplies the monitor. Code confirmation follows the shared replay rule below. | The selected Codegen Kani provider on the existing negotiation and replay path | TP-1 to TP-4 refutation only. Reproduced violation gives V-4 `Refuted`. Completion without a decisive violation gives V-5 `Inconclusive(BoundReached{depth: k})`, including TP-2 `on origin` at `k >= h`. Stops give V-7 and replay disagreement gives V-6 `ReplayParity` (SM-7). |

**One code-bound bounded transition product.** FSpec ADR-005 §7 and FR-839
use the original prepared members and shared shape meanings. Start from every
authorized initial state and check every prefix, including the initial point.
Each lane chooses operation, receiver, arguments, schedule and outcome
independently. Check each demanded guard before excluding an ineligible
choice. Execute the bound production operation once per lane and advance the
state, image, history, environment, event cursor and monitor from the observed
tuple. Retain the observed transition, edge identity and closure evidence for
replay. Check terminal status over all alternatives, including at `k`, and
retain a prefix violation before discarding a suffix that cannot extend.
An open frontier at `k` alone establishes no terminal state.

The caller supplies one positive finite `k`; a missing required bound
settles `requires-bound`. Preparation, all lanes and steps, and replay share
the proof budget of 300 seconds and 16,000,000,000 bytes, reduced by the caller
or remaining parent allowance. Each checked rule supplies its own goal or
monitor to this product. SM-6's `fsl-eval::automaton` supplies temporal
monitors and SM-1's `TemporalTrace` remains the semantic authority.

CX-3/4 describe model replay and its evidence. For a code claim the shared
typed confirmation in FSpec FR-839-AC-4 and FR-197/841 reconstructs the
candidate from the original proof artifact, using the retained, resolved Rust
source snapshot. Replay executes the owed production calls and checks the
same rule and failing position on the resulting Runtime trace. Only a
reproduced violation of the original item can refute it. A model-subject
witness cannot authenticate a code claim.

Record the §2 property class, TP-1 reachable invariant, TP-2 bounded MLTL,
TP-3 LTL safety or TP-4 liveness, independently of the FR-839 observation
profile, event-position false-extension, fixed-sample, timestamped-event or
infinite-trace. Check the pairing against the admitted semantics. The selected
profile governs clocks, intervals, activation, and closure. Keep pending,
undefined and unavailable observations distinct. The model-subject table
and the existing model engines retain their meanings.

Temporal, fairness and graph searches settle only a replayed `Falsified`
or `BoundReached` on completed Kani search. An open monitor, loop or frontier
at `k` gives `BoundReached` in the absence of a decisive violation.
Admission refusal, unavailable tool, resource or cancellation stop and
replay disagreement keep their existing typed results. An exact finite
one-transition-per-execution operation-contract, including ADR-023 XC-2,
retains its identity, scope, evidence and positive `Checks` result when
exhaustively discharged, even when represented at `k = 1` (FSpec FR-838-AC-11).
FR-252 fixed finite timing agreement retains its stated extent. FR-488
transfers a separately proved model theorem only from its required receipts;
EN-8 supplies no model theorem, universal code guarantee or transfer verdict.

**Qualification (Planned, IR-1462).** Check a replayed prefix violation, an
exact one-step positive control and admitted property/profile pairings.
Mutate an alternative at the bound, an observation and a profile pairing.
An omitted alternative cannot establish closure, changed evidence must fail
replay, and an invalid pairing must refuse before search.

**Acceptance-cycle detection is SCC-based.** EN-1 uses one algorithm:
decompose the retained product graph into SCCs, then test each non-trivial
SCC that holds a state of every acceptance set of the generalized Büchi
automaton against the fairness filter (§4). This handles generalized Büchi
acceptance and weak fairness in one pass over each SCC, and it is the seam
where a new fairness kind adds SCC refinement (FA-5).

**Determinism.** EN-1's verdict is a function of the subject, the clause and
the limits. Its counterexample is canonical: the stem is the first path in
FSpec FR-181 canonical breadth-first order to the first accepting SCC that passes
the fairness filter, and the loop is the greedy walk of CX-5 inside that
SCC. SCCs are ordered by their least vertex index, the order the
exploration discovered the vertices in, independent of the traversal that
found them, and never by hash-map iteration (ADR-016 ND-4).

**EN-1 pre-check.** Before any expansion, EN-1 classifies every root of the
subject (FR-120 `domains()` under the request's universes). An unbounded root
returns `requires-bound`, which the caller answers with a universe for a
population root or a `bounded_domain` in the model for a parameter, result or
field root, as ADR-016 §2 states for simulation. A `ProofBound` in the
subject (SM-2) makes no root finite here: it qualifies the item through its
obligation identity (ADR-014 B-4) and is read only by a bounded-mode backend
reached by negotiation. A universe is never converted into a `ProofBound`
and never changes the item's requirement record, which ADR-014 §4 computes
from checked types alone (FR-336).

**Explicit-state limits.** EN-1 runs under FR-101's `Limits`
(`max_states`, `max_transitions`) and takes `max_depth`, its horizon, as a
request member beside them, never a member of `Limits`. With
`max_depth = k`, EN-1 expands every product state at depth below `k` and
retains its edges. When it reaches depth `k` with no first-phase violation, a
TP-4 item runs the second phase over the retained graph: a passing SCC there
gives its lasso (V-4), and only when none passes does the run settle V-5 with
`k = max_depth`. Every state of a lasso of length at most `k`, except the
re-entered loop state, sits at a position below `k` and so at a depth below
`k`, so its edges are retained and V-5 means no counterexample of length at
most `k`. Reaching `max_states` or `max_transitions`, the automaton-state limit
`max_automaton_states` (IV-6) or an owner-specific finite discrete visit
bound settles V-7. Every EN-1 clause evaluation shares the run's finite
deadline and cancellation handle; the engine records the typed stop cause.
This map is the settlement map's (LA-3). Simulation reads `max_depth` the same
way: `explore::Outcome::BoundReached` is a completed horizon, inconclusive,
and only `max_states` and `max_transitions` stop it as `Bounded` (FR-101,
ADR-014 §7).

**Placement in negotiation.** Both engines are backends. FSL publishes a
provider manifest for EN-1 advertising (`temporal-satisfaction`, `bounded`)
and (`temporal-satisfaction`, `unbounded`); the SMT backend's manifest is its
lane's. CG `negotiate_*` settles each item, with an arm per backend that
reads the recorded property form (§1) and the subject classification. The
driver runs an item routed to EN-1 in process, through `fsl-analyze`, and an item
routed to the SMT backend through S5 and E7 as for Kani. A `proved` reaches
an item only through this path (ADR-014 A-5).

### 4. Fairness

| ID | Rule |
| --- | --- |
| FA-1 | A fairness constraint is part of an infinite-trace clause (FSpec FR-161 "fairness assumptions"). It names one operation of the model and a granularity: **whole**, one constraint over every transition of the operation; or **each**, one constraint per transition identity (operation, receiver and argument vector). The clause's fairness set enters its obligation identity and every counterexample (FSpec FR-161-AC-5). The empty set is a valid premise: every behaviour is admitted. Amended by ADR-027 PA-1 and PA-3: over a protocol subject a constraint may also name an attempt node, a branch or a compensation template, with the same granularities; every infinite-trace clause over a protocol subject also carries the derived scheduler constraints, one weak `whole` per branch, root and template, with a `scheduler` origin, unless the protocol declares `scheduling adversarial`. Amended by ADR-025 MF-1, MF-2: over a subject with a weak `parallel`, the fairness set also holds the memory model's own constraints (flush fairness under `tso`, visibility fairness under `ra`), unauthored, with a `memory` origin, in the counterexample, in CX-5's walk and in replay. |
| FA-2 | **Enabled.** A transition identity is enabled at a state when the operation's effective precondition holds for that receiver and argument vector and at least one post-state satisfies its postcondition (FR-120's successor rule). A whole-operation constraint is enabled when any of its transition identities is. Amended by ADR-019 AM-2: enabledness at a product state is read from its model state's enabled set (ADR-019 FS-1), never from product edges, so a constraint stays enabled where the automaton has no move for one of its transitions. Amended by ADR-027 PA-2: over a protocol subject, a constraint's class is enabled when one of its protocol steps (ADR-027 ST-1 to ST-9) is enabled. |
| FA-3 | **Weak fairness.** A behaviour satisfies weak fairness for a constraint when, from no position onward, the constraint stays enabled at every position while none of its transitions is taken. On a lasso this reduces to the loop: the constraint is taken somewhere in the loop or disabled somewhere in the loop. |
| FA-4 | **Fairness filter.** An accepting SCC passes the filter when, for every constraint, the SCC contains an edge of that constraint or a state where it is disabled. A passing SCC contains a fair accepting cycle, and EN-1 builds the loop from it (§3). Amended by ADR-019 AM-2: "disabled" reads the model state's enabled set (FA-2). |
| FA-5 | **Strong fairness seam.** The constraint type is `FairnessConstraint{kind: FairnessKind, operation, granularity}` with `FairnessKind::Weak`. The filter is one function over an SCC and the constraint set. A new kind adds a variant and its filter rule, which may refine an SCC into smaller ones and re-test them; the product, the SCC decomposition, the counterexample shape and the verdict vocabulary stay as they are. Amended by ADR-019 AM-1: `FairnessKind::Strong` is added, and the filter is ADR-019 FS-2, which refines an SCC recursively when a strong constraint fails. Amended by ADR-027 PA-1, PA-3: over a protocol subject the constraint's target is an operation, an attempt node, a branch or the root, or a compensation template, in place of `operation` alone, and each constraint carries its origin: `authored`, `scheduler` for the derived scheduler constraints, or `memory` for a weak memory model's. Amended by ADR-025 MF-1, MF-2: a weak memory model's derived constraints name a memory target, `flush(b)` for each thread `b` under `tso` or one visibility pair (thread, location) under `ra`, and carry the `memory` origin. |
| FA-6 | **Unmarked granularity.** A constraint written without a granularity is `whole`: `fair weak Op` means `fair weak whole Op`, TLA+'s `WF` over the action that is the existential over the operation's receivers and argument vectors. `each` is always written. |

Weak fairness of operations is machine-closed: every finite prefix of a
behaviour extends to a fair behaviour. Two consequences follow. A finite
subject always has a fair behaviour, so fairness never makes a proof vacuous.
A bounded verdict (TP-2 `on origin`) depends only on a finite prefix, so
fairness cannot change it, and a fairness constraint is admitted on an
infinite-trace clause only.

Amended by ADR-019 AM-3: strong fairness of operations is machine-closed as
well (ADR-019 SF-7), so both consequences hold for any finite set of weak and
strong constraints.

### 5. Counterexamples as FSL traces

| ID | Rule |
| --- | --- |
| CX-1 | **Shapes.** A safety refutation (TP-1, TP-2, TP-3) is a finite prefix. Under a bounded profile the prefix covers the formula's horizon from every activation it reports, or ends at a terminal state, so the evaluator decides it exactly; the one bounded refutation that is a lasso is a protocol lasso whose loop has no counted step (ADR-027 PB-3, FR-329, FR-338). Under infinite-trace it is a bad prefix in ADR-014 A-4's sense. A liveness refutation (TP-4) is a lasso: a prefix, possibly empty, and a non-empty loop that re-enters at its first position. A behaviour that ends at a terminal state is the lasso whose loop is the one terminal stutter step (SM-4). A deadlock refutation is a finite prefix ending at the deadlocked state (DL-4). An undefined-evaluation refutation, of any form, is a finite prefix ending at the position where the claim evaluated undefined (UE-3). |
| CX-2 | **Content.** A counterexample over a model subject is FSpec FR-364's counterexample: its members `trace`, `kind`, `initial_state`, `prefix`, `loop`, `over_binding`, `fairness`, `interval` and `trace_position`, with the `terminal-stutter` step and the undefined-evaluation envelope's `where{position, state_key, locus, transition}`, as FR-364 states them. The `"model"` arm replays through `replay_model_trace` (CX-3); the `"observed"` arm, over a supplied trace, is refused by `replay_model_trace` and replays through the observed-trace replay entry that the infinite-trace profile requirements specify (References: Linear QSL-384). Replay checks `interval` against the recompiled clause and compares `where.locus` for an undefined evaluation. A refinement counterexample also carries the `refinement_failure` member, whose seven kinds are FSpec FR-379's (amended by ADR-020 RC-1). FSL's `TemporalCounterexample` (`fsl-replay`) reads and writes exactly that wire and keeps no member list of its own. The clause node and occurrence key travel in the FR-070 envelope, `WitnessEnvelope<TemporalCounterexample>`, with a new `ReplaySource::ModelTrace` source arm; the envelope's obligation identity binds the subject. Amended by ADR-027 PX-1: over a protocol subject each step is its protocol transition identity, and a deadlock counterexample carries the blocked threads. Amended by ADR-025 MK-1: over a subject with a weak `parallel`, a step may be a memory step, a load or store names its message or slot, each step carries its post-state's memory component, and the counterexample names the resolved memory models. |
| CX-3 | **Replay.** E9 replay of a model counterexample goes through the layer-6 facade entry `fsl_replay::replay_model_trace`, beside `replay`, as `replay_state_clause` and `replay_frame` do for their families; its envelope's source is `ReplaySource::ModelTrace` and its result is that arm's. It recompiles the package (FR-098). A sampled-witness counterexample replays through `replay_sampled_witness` instead (FR-193), which takes the checked subject of a package that S4 does not emit and recompiles nothing (ADR-024 SV-7, SV-8). Both re-admit the subject's initial state and universes from the byte provision, and re-execute each step through `ModelSystem` with FR-101 `replay`. A step's post-state key selects which successor of its transition identity the step took, since one identity can have several post-states (FR-120). Replay refuses `invalid_runtime_input`/`invalid-value` when the loop's last post-state is not its entry state or a transition is not enabled. It then checks the lasso against the fairness set (an unfair lasso refuses, ADR-014 A-4) and evaluates the formula over it with SM-1, reading the lasso by SM-8. For `replay_model_trace`, agreement settles `reproduced-with-evaluated-witness` and the item `refuted`; disagreement settles `inconclusive`, `ReplayParity`. For `replay_sampled_witness`, agreement returns `Reproduced` and settles the derived TP-2 claim `refuted` (the item's `measured` value is unchanged, FR-193), and disagreement returns `Inconclusive(ReplayParity)`. Amended by ADR-019 SV-4: an EN-1 counterexample that replay refuses as an unfair lasso settles `inconclusive`, `ReplayParity`, since EN-1 builds only fair lassos. A deadlock counterexample replays by DL-5 in place of the formula evaluation, and an undefined-evaluation counterexample by UE-5. Amended by ADR-027 PX-2: a counterexample over a protocol subject re-executes through `ProtocolSystem`. |
| CX-4 | **Engine independence.** Both engines produce the same counterexample type. EN-2 reads the transition identity of each step from selector variables in its encoding and names the initial state by index, so its counterexample replays through CX-3 with no solver present. Amended by ADR-028 WS-5, CE-5: an EN-5 refutation travels as a `ProbabilisticCounterexample` with `ReplaySource::ProbabilisticWitness`, and a requested EN-5 certificate uses `check_probability_certificate` for independent verification. Both evidence forms can be checked with no engine present. |
| CX-5 | **Canonical loop: a greedy walk.** Given the passing SCC `C` and its entry state `e` (the stem's last state), EN-1 builds the loop by a deterministic walk whose cost is polynomial in the size of `C`. The obligations of `C` are: one state of each acceptance set of the generalized Büchi automaton; and each fairness obligation of the component, weak or strong. A weak constraint's obligation is discharged by an edge of `C` that takes it or by a state of `C` where it is disabled. A constraint whose kind requires it to be taken whenever it is enabled in the component (strong fairness) and that is enabled at some state of `C` has an obligation discharged only by an edge of `C` that takes it; one enabled nowhere in `C` has none. Starting at `e` with the obligations `e` itself discharges removed, the walk repeats: breadth-first search inside `C` from the current state for the nearest state or edge that discharges an open obligation, nearest by edge count, ties broken by canonical transition order and then by obligation order; append that path, ending with the discharging edge when the obligation is an edge; remove every obligation the appended path discharges. When none is open, it appends the shortest path inside `C` back to `e`, ties broken by canonical transition order; when that leaves the loop empty, it appends the shortest cycle through `e`. The walk runs at most one search per obligation plus one, each linear in the edges of `C`. The loop discharges every obligation, so the lasso is fair under every constraint by construction. |

**What exists and what is new.** `fsl_replay::replay`, `WitnessEnvelope`,
`TracePosition`, `ProfileSelection`, the FR-072 settlement and FR-101
`replay` exist. ADR-014 names `TemporalCounterexample` and its replay
refusals, which the temporal spine work is to build. New in this
record: the model-subject step content (CX-2), the facade entry
`replay_model_trace`, `ReplaySource::ModelTrace` and its `ReplayResult` arm, subject inputs in the replay request (initial-state
snapshots in the byte provision, universes), the loop-closure and
enabledness refusals, and the terminal stutter step. A model counterexample is
a backend result and enters E9; a simulation finding stays FR-101 replay
only (ADR-016 §6).

### 6. Worked example: liveness under fairness on ConfigVersion

The subject uses the ConfigVersion domain package from
`examples/config-version` (FR-108): object type `ConfigVersion` with
`versionNumber: Int[0, 1000]` and optional `parent`, population
`config_history`, and operation `attemptUpdate` with no parameters and a
Boolean result.

**Frame.** The shipped package frames `attemptUpdate` as `modifies
[versionNumber]`, which FR-120 reads as the field of every object of the
population. With two objects over `Int[0, 1000]` each application would
then enumerate 1001 x 1001 candidates, so an expansion considers about two
million candidates against the subject's `max_candidates` (FR-120). The
example, and the shipped unit as this section uses it, frame
`attemptUpdate` as `modifies self.versionNumber` (FR-154's receiver scope)
instead: an update writes the receiver's `versionNumber` and leaves the
other object as it is, so a state has one successor per receiver.

**Candidate limit.** Even so, an application enumerates the receiver's 1001
values with their result pairs. The example's request sets the subject's
`max_candidates` to 1,000,000, and its rows assume it; a setting below about
6,000, such as TC-472's 1,000, stops the run with `Stopped{ResourceExhausted,
{MaxCandidates, value}}` at the first expansion.

The shipped unit's post clause `VersionAdvances`,
`(result implies convert<Integer>(self.versionNumber) = pre(self.versionNumber) + 1)
and (not result implies self.versionNumber = pre(self.versionNumber))`, makes
the result say what an update did: a `true` result advances the receiver's
version by one and a `false` result keeps it. It narrows the frame's
permission to that one change, so a transition the frame admits and the post
clause accepts is either a self-loop with result `false` or a one-step
advance with result `true`, and at version 1000 only the self-loop remains.
The first equality compares at `Integer`: unconverted,
`self.versionNumber = pre(self.versionNumber) + 1` gives the sum the field's
type `Int[0, 1000]` with a range obligation (FSpec FR-149, FR-104), and the
sum of 1000 and one leaves that range, so the checker refuses it
`undefined_expression`/`unproved-range`. The example unit keeps the two
invariants and replaces that post clause with one that advances the version
modulo 3, so its rows stay small: 9 reachable states instead of the shipped
unit's 1,002,001. The post clause spells
the wrap out, because `(pre(self.versionNumber) + 1) mod 3` is an unbounded
`Int`, and `mod` gets no expected type from the bounded field, so the
equality does not type-check against it; the guard `pre(self.versionNumber) < 2`
proves the range of the sum it writes instead. The fairness clause spelling is illustrative; FSpec's shared grammar
owns it (QS-4).

```text
profile v   = "filament.value.complete/v1" …;
profile inf = "filament.temporal.infinite-trace/v1" …;
model Config = "example/config-version" …;

invariant ParentOrder using v on Config::ConfigVersion at current { … }   // unchanged
invariant NoCycle     using v on Config::ConfigVersion at current { … }   // unchanged
post Cycles using v on Config::ConfigVersion::attemptUpdate {
  (pre(self.versionNumber) < 2 and self.versionNumber = pre(self.versionNumber) + 1)
  or (pre(self.versionNumber) = 2 and self.versionNumber = 0)
}

temporal ReachesTwo using inf over (c: Config::ConfigVersion) clock "model-steps" on origin {
  fair weak each Config::ConfigVersion::attemptUpdate;      // illustrative spelling
  always eventually holds(c.versionNumber = 2)
}
```

**Subject.** Universe `config_history = {a, b}`. One initial snapshot: `a`
and `b` both at version 0 with `parent` absent. Write a state as
`(va, vb)` and the transition `attemptUpdate` with receiver `a` as `upd(a)`.
The result value is not in the state key, so the choice of result does not
change the successor. The model has 9 reachable states, each with two successors,
`upd(a)` and `upd(b)`, both always enabled. The two instances are symmetric.
The reported counterexample is that of the first refuted instance in
canonical instance order (FR-125), here `a`, whatever the length of another
instance's counterexample; the same order decides which undefined letter is
reported first. The rule is first refuted instance and not shortest
counterexample because it makes the report a function of the instance order
alone: a shortest rule would need every instance searched to completion to
compare lengths, and a bounded engine that stops at `k` could not tell
whether a shorter counterexample exists. The two instances are
symmetric, so the rows below bind `c` to `a`, whose loop updates `b`; with
the names exchanged they describe the other binding.

**Product.** The form is TP-4. For `c = a`, the negation is `eventually
always (a.versionNumber != 2)`, a two-state Büchi automaton: `q0` loops on
any state and moves to accepting `q1` on a state with `va != 2`; `q1` loops
on such states. The reachable product has 15 states: 9 with `q0` and 6 with
`q1` (`va` in `{0, 1}`). It has two accepting SCCs, `{(0, *, q1)}` and
`{(1, *, q1)}`, three states each, whose internal edges are all `upd(b)`.

**Verdict under `fair weak each`.** `upd(a)` is enabled at every state of
both SCCs and taken in neither, so FA-4 rejects both. No fair accepting cycle
exists for `c = a`; `c = b` is symmetric. The request binds both instances
and explores the 15-state product of each, 30 product states in all. The item settles `proved`, basis
`closed-scope`, `TerminalValue::Proved{basis: Exhaustive, certification: Certified}` (V-1), over this
subject.

**Verdict under `fair weak whole`.** The constraint is `attemptUpdate` as a
whole, and `upd(b)` inside the SCC satisfies it. The unmarked spelling
`fair weak Config::ConfigVersion::attemptUpdate` is this variant (FA-6); the
clause above writes `each` because its verdict relies on it. The first
accepting SCC in canonical order contains the initial product state
`(0, 0, q1)`, so the stem is empty. The item settles `refuted` (V-4) with this lasso, bound to `a` (a tie of length 3 between the bindings, decided by canonical binding order):

| Position | State | Step into the next position |
| --- | --- | --- |
| 0 (loop entry) | `(0, 0)` | `upd(b)` |
| 1 | `(0, 1)` | `upd(b)` |
| 2 | `(0, 2)` | `upd(b)`, back to position 0 |

Replay (CX-3) re-executes the three `upd(b)` steps from the initial snapshot,
checks the last post-state key equals position 0's, checks the loop takes
`attemptUpdate` (fair under `whole`), and evaluates `always eventually holds(
a.versionNumber = 2)` over the lasso: `va` is 0 at every position, so the
formula is false at position 0, `trace_position` `0`. Under `each` the same
lasso is unfair (`upd(a)` is enabled throughout and never taken) and replay
refuses it.

**The shipped unit.** With `VersionAdvances` and the receiver-scoped frame
every `(va, vb)` in `[0, 1000] x [0, 1000]` is reachable, 1,002,001 states,
and each state has, for each receiver, a result-`false` self-loop and, below
version 1000, a result-`true` advance. Under `fair weak each` the item settles
`refuted` with the lasso whose loop is
`(0, 0) -upd(a)-> (0, 0) -upd(b)-> (0, 0)`, each step returning `false`:
fairness makes every operation instance run, and an update that reports
`false` satisfies the post clause without making progress, so the lasso
stays in the initial product state's accepting SCC.

**Deadlock freedom.** The unit declares no `terminal` declaration, so the request
adds the subject's deadlock-freedom item (DL-3). Each of the 9 reachable
states has two successors, so EN-1 settles it `proved`, V-1. In the shipped
unit every state keeps its two result-`false` self-loops, so no state is a
deadlock. The explored graph has 1,002,001 states and 4,006,002 transitions,
within the default `max_states` and `max_transitions`. EN-1 settles `proved`, V-1.

**A bounded variant.** `eventually[0,5] holds(c.versionNumber = 2)` under
event-position false-extension, `on origin`, is TP-2 with `h = 5`. It settles
`refuted` under EN-1 with a six-position finite prefix for `c = a` (both bindings give five steps, and the tie goes to `a`), such as
`(0,0) (0,1) (0,2) (0,0) (0,1) (0,2)` reached by five `upd(b)` steps, on
which `va` is never 2. EN-2 unrolled to 5 finds a counterexample of the same
length; with no counterexample at depth 5 it would settle V-2. Fairness is not admitted on it (§4).

### 7. Downstream impact and sequencing

**Stage DAG (ADR-011 §1).** A new stage **S6c Temporal model check** reads
the in-process S4 package and the subject over a new edge **E10 S4 → S6c**,
and outputs one `ModelCheckOutcome` per routed item. A proof, a completed
search horizon, an undecided run or a stopped run settles the item's FSpec FR-331 terminal
record there. S6c emits requested refutation evidence as a typed witness over
**E11 S6c → S7**. Explicit independent replay reaches S8 through E9 and
checks it under SM-7. SMT temporal checks run on the existing S5 → E7 → S6b
path; S6b's role widens from Kani to any IR-lowered negotiated backend.
ADR-011 §6.1 gains layer A, crate `fsl-analyze`, above the qualified core;
layer 6 `replay` gains the facade entry `replay_model_trace`, the certificate
checkers and the settlement map, and already depends on layer 5.

**Crate layout.**

| ID | Crate | Holds |
| --- | --- | --- |
| LA-1 | `fsl-analyze`, layer A, above the qualified core; it depends on layers 6, 5, 4, 3, F, SV and K, and nothing in layers 1 to 6 depends on it | the engines: EN-1's `model_check`, with its product, phases, canonical counterexample and certificate emission |
| LA-2 | `fsl-eval`, layer 5, in the core | FR-120's `ModelSystem` and the model's other transition systems and memory models, the model subject, FR-101's exploration engine and sampler, the trace evaluator, and the legacy producer property-automaton translation. FR-315 specifies the proof queries (V-2's unrolling and EN-3's base and step cases). PC-5 and PC-6 govern independent reconstruction from the original checked input. EN-2's counterexample searches stay the backend's (DS-3) |
| LA-3 | `fsl-replay`, layer 6, in the core | the verdict types (`ModelCheckOutcome`, `TerminalValue`, `ProofBasis`, `Certification`, `InconclusiveCause`, `TemporalCounterexample`, the certificate types), the `replay_model_trace` arm, the certificate checkers (PC-3, PC-4, PC-6), the `encode_smt_query` facade entry (FR-315) and the settlement map for FSL's native engine, EN-1, and for the SMT certificate check (FR-127). CG keeps the Kani C-09 map (ADR-013 C-09, ADR-011 T-13) and the SMT backend's map (DS-2); this record does not move them |
| LA-4 | CG's reads | every type CG reads is in `fsl-replay`, `filament-semantic-value` or `filament-exact`; CG reads no `fsl-analyze` type |
| LA-5 | Type placement | a type the compiler or `fsl-eval` produces and CG reads lives in `filament-semantic-value`: `FairnessConstraint`, `ModelTransition`, `PropertyForm` and `StepObligation` among them. Approved common types and model operations such as `ModelSystem` remain shared. The legacy `fsl-eval` producer translation does not define the checker path. S6a reconstructs with checker-owned translation and acceptance logic under PC-5 and ADR-029. Engine outcome and limit types (`ModelCheckOutcome`, `ModelCheckLimits`, `ModelCheckLimit`) live in `fsl-replay` (LA-3) |

**Consequences for each repository.**

| ID | Repository | Change |
| --- | --- | --- |
| DS-1 | FSL | `fsl-analyze` `model_check` (LA-1): the product `TransitionSystem`, its edge-retaining exploration (EN-1), the bounded monitor and Büchi translations with interval unrolling (IV-3), the automaton-state limit (IV-6), SCC decomposition and the fairness filter, deadlock detection (DL-7), the canonical counterexample. S3: property form classification, the fairness constraint check with its unmarked granularity (FA-6), interval operators under infinite-trace (IV-1), and the `terminal` declaration (DL-1). The request writer: the deadlock-freedom item (DL-3). Layer-5 evaluator: interval operators over a lasso (IV-2). `fsl-replay`: `ProofBasis`, the new `InconclusiveCause` variants, `TemporalCounterexample` over a model subject with its `kind` (DL-4, UE-2), `ReplaySource::ModelTrace` and its result arm with the deadlock check (DL-5), the certificate checkers (PC-3, PC-4) and the map from EN-1's outcome into `TerminalValue` (FR-127). The EN-1 provider manifest. |
| DS-2 | CG | A `negotiate_*` arm for EN-1 and one for the SMT temporal arm, each reading the property form and the subject classification; the deadlock-freedom item goes through the TP-1 path of each. The map from the SMT backend's outcome into `TerminalValue`, extending C-09 for `ProofBasis`. Obligation identity binds the subject. What FSL needs from this overlap: the SMT backend builds its proof queries with FSL's FR-315 encoding through the `fsl-replay` facade, and hands each SMT `BoundedComplete` or `Inductive` result over with the solver's proof certificate (each refuted query and its proof in a format PC-6 names), so that FR-314 can settle it `Certified`. |
| DS-3 | IR | Admission of `state` nodes (ADR-016 PI-5), a transition-relation form for operations with frames and contracts, temporal intake for bounded and infinite-trace forms (ADR-014 §13 item 1) with interval operators inside infinite-trace forms (IV-1), and EN-2's counterexample searches, including the lasso queries with a loop back-edge and fairness on the loop and the `deadlocked` predicate (DL-7). The proof queries, V-2's unrolling and EN-3's base and step cases, are FSL's FR-315 encoding, which the SMT backend calls (LA-2). |
| DS-4 | Driver | Runs an item routed to EN-1 in process and writes its terminal record. An explicit replay request runs E9 for its counterexample. |
| DS-5 | FSpec | §8. |

**Sequencing in FSL.** The explicit-state path depends only on FSL work.

1. **Specification.** This record and the FSL compiler requirements
   (FR-123 to FR-128, and FR-337 for the v2 temporal clause node).
2. **Prerequisites already planned in FSL.** FR-101 findings and stopped
   expansions (ADR-016 G-1); FR-120 `ModelSystem` (ADR-016 G-4); the temporal
   spine migration with infinite-trace admission, the layer-5 evaluator and
   lasso evaluation (ADR-014 §11); temporal atoms over state types. With this
   record these are on the critical path for model checking, and the temporal
   spine migration gains an evaluator interface the product can drive.
3. **Core certificate checkers.** FR-338's `check_closure`, then FR-339's
   `check_components`. A checker reads only a certificate and the
   recompiled subject, so each is built and tested on authored
   certificates before EN-1 exists.
4. **EN-1.** `model_check`, the EN-1 provider, the model-trace replay entry,
   and the worked example as its first conformance vector. EN-1 writes a
   certificate on request. With independent checking requested, the core
   checks safety through `check_closure` and liveness through
   `check_components`. An accepted certificate establishes `Certified`.

### 8. What FSpec must specify

| ID | Item | Where |
| --- | --- | --- |
| QS-1 | The model subject of a temporal claim (SM-2, SM-3): initial states, universes, behaviours as maximal paths, position 0 as the initialization observation, position `i` as the post-state of step `i` with its operation anchor | an amendment to FSpec FR-161's "transition/model subject" and a new temporal FR |
| QS-2 | Terminal states (SM-4): closed finite execution under bounded profiles, terminal stutter extension under infinite-trace, the stutter step's identity and its exclusion from fairness; intended terminal states and deadlocks are QS-12 | the same FR; FSpec FR-181 |
| QS-3 | Profiles admitted over a model subject: event-position false-extension and infinite-trace; the model step sequence as their sequence authority and its clock binding | FSpec FR-090, FR-250 |
| QS-4 | Fairness: surface syntax in the shared grammar, `whole` and `each` granularity with `whole` unmarked (FA-6), enabledness (FA-2), weak fairness (FA-3), an extensible fairness kind (amended by ADR-019 AM-5: the `strong` kind of ADR-019 QS-1), admission on infinite-trace clauses only; and what FSpec FR-161 and FR-360 mean by a "missing fairness premise" | shared grammar; FSpec FR-161 |
| QS-5 | Binding of a temporal clause's `over` parameter to a model population: one instance per admitted key (FR-125 Instancing), and the reading at positions where the object does not exist | FSpec FR-161 or the new FR |
| QS-6 | Verdict strength: the V-1 to V-8 table onto FSpec FR-360 and FR-243, the method and depth in the FSpec FR-331 terminal record, the certification label `certified`/`uncertified`/`trusted` that every `proved` result carries (PC-1), the new inconclusive causes including `certificate-rejected` (PC-2), the definition of counterexample length and of V-5 | FSpec FR-161, FR-360, FSpec FR-331 |
| QS-7 | Bounded MLTL over a model (TP-2): `on origin` truth depends only on the first `h + 1` positions; `on each` holds at every activating position | FSpec FR-091, FR-092 or the new FR |
| QS-8 | Counterexample wire and its replay rules (CX-2, CX-3, UE-5) | FSpec FR-364 |
| QS-9 | The FSpec FR-331 request's subject members (initial-state snapshot references, universes) and the subject's place in the obligation identity; what an advertisement of (`temporal-satisfaction`, `unbounded`) commits to, given that V-5 is a valid result; reconciling FSpec FR-161-AC-7's "liveness backend" wording with the FR-290 mode table | FSpec FR-290, FSpec FR-331, FR-161 |
| QS-10 | Conformance vectors, each with expected verdict kind and, for a refutation, a counterexample that must replay (validity is checked; the exact counterexample is not, since engines may return different valid ones): (a) the FSpec TC-200 operator lassos with fair and unfair variants; (b) the §6 worked example, its three verdicts and the bounded variant; (c) one model with an intended terminal state (DL-1) read under event-position false-extension and under infinite-trace, with different verdicts; (d) a bound-reached case (V-5) and an undecided-successor case (V-6); (e) replay refusals: a loop that does not close, an unfair lasso, a transition not enabled; (f) deadlocks: a model whose deadlock-freedom item settles `refuted` with a prefix that replays, the same model with `terminal when` covering that state, settling `proved`, and with `terminal any`, which adds no item; (g) interval operators under infinite-trace: the recovery-stability formula of §11 over lassos that satisfy and violate it, `always (req implies eventually[0,5] ack)` classified TP-3, and a case that reaches `max_automaton_states` and settles V-7 | FSpec TC-200 and new TCs |
| QS-11 | v2 temporal operation identities for bounded and infinite-trace forms; FSL emits the clause node by FR-337 | FSpec FR-370 |
| QS-12 | Deadlocks (§10): the `terminal` declaration's syntax and meaning (DL-1), the deadlock definition (DL-2), the deadlock-freedom item, its identity and its addition to every request with a model subject unless the model opts out (DL-3), the counterexample `kind` member (DL-4) and its replay (DL-5) | FSpec FR-181, FSpec FR-331, the new temporal FR, the shared grammar |
| QS-13 | Interval operators under infinite-trace (§11): closed intervals on every interval-capable operator under the profile (IV-1), their meaning over an infinite trace (IV-2), the safety fragment with interval operators (IV-4), and the automaton-state limit with its V-7 settlement (IV-6). This replaces the rule that the profile admits no interval bound | FSpec FR-090, FR-250-AC-6, FR-255, FR-091 and FR-092 (their infinite-trace paragraphs), FR-161, the shared grammar note on `[a,*]` |

### 9. Rulings on the draft's questions

The owner ruled on the four questions the draft left open, and on undefined
evaluation (RU-5), on 2026-10-01.

| ID | Question | Ruling | Rationale | Where it lands |
| --- | --- | --- | --- | --- |
| RU-1 | Which engine comes first | **Explicit-state first.** | EN-1 depends only on FSL work already planned. FSL has no SMT code; the planned SMT backend is in the contract IR lane, and its temporal use also needs IR to admit state nodes. EN-1 alone gives `proved` and `refuted` for safety and liveness over a finite subject; EN-2 and EN-3 add V-2, V-3 and faster refutation and change no EN-1 verdict | §3; §7 sequencing step 3 |
| RU-2 | The unmarked fairness granularity | **`whole`.** `each` is always written | `whole` is the weaker premise: it excludes fewer behaviours, so an unmarked constraint assumes the least, and a claim proved under it also holds under `each`. It is TLA+'s `WF` over the existentially quantified action, the reading TLA+ authors expect. A clause that relies on per-identity fairness says so in its text, its obligation identity and its counterexample | FA-6; §6 writes `each` on the variant it proves with `each` |
| RU-3 | Whether EN-1 reports reachable terminal states | **Deadlocks are reported by default, as TLC does, with a per-model opt-out.** | A successor-free state that the author did not intend is usually a missing operation or a precondition that is too strong. Stutter extension alone absorbs it silently: every safety claim holds on the stuck tail, and only a claim about progress notices. Reporting it once per subject, as its own item, leaves every claim's verdict equal to its SM-1 truth. A model that halts on purpose in some states and can get stuck in others marks its intended terminal states, so the report survives for the others | §10, DL-1 to DL-7 |
| RU-4 | Whether interval operators may appear inside infinite-trace formulas | **Mixed formulas are admitted**, for example `always (fail implies eventually always[0,10] healthy)`, and so is an `[a,*]` interval under infinite-trace (IV-1) | That formula states recovery stability: after every failure the system eventually stays healthy for ten consecutive steps. A bounded `on each` clause states a bounded response at each activation and cannot put a bounded operator under an unbounded `eventually`; its false-extension also reads a terminal state differently from stutter extension. Mixed formulas cost automaton size that grows with interval length, which §11 states and limits | §11, IV-1 to IV-7; ADR-014 TR-3, A-2 and A-4, amended with this record |
| RU-5 | How an engine settles a claim that evaluates undefined in some state | **Refuted**, cause `UndefinedEvaluation{where, cause}`, in every proof engine. Replay reproduces the undefined value at `where`. No new result kind | The Dafny and TLA+ well-definedness reading: an undefined claim does not hold. The refutation is decisive and replays without the engine, and the existing vocabulary carries it, so ADR-013 O-16 and FSpec FR-360 stay as they are | §1 UE-1 to UE-6; SM-5, CX-1, CX-3, DL-4 |
| RU-6 | How a proof settles when its engine has no core certificate checker | **`proved`, labelled `uncertified` for a first-party engine or solver, including a positive-check Kani result with wire basis `bounded-proof`; `trusted` for a third-party plugin; `certified` only when the qualified core checks the proof. Zero-check, cover-unsatisfied and vacuous Kani outcomes are `inconclusive`, `KaniVacuousProof`, with no basis or certification.** An `Uncertified` or `Trusted` proof can settle `inconclusive` under a request that requires certified proofs (FR-1052), which is off by default. An unconstrained EN-1 `Exhaustive` proof is `uncertified` with independent checking off and `certified` after the core accepts a requested closure or component check; a symmetry- or partial-order-reduced proof (ADR-021 RV-1), a proof under a state constraint (ADR-021, FR-160) and a refinement proof resting on a half with no checker, its liveness half (ADR-020 CT-4), are `uncertified`; a copy-swap-reduced hyper proof, which the core's product-closure checker checks (ADR-023 HX-7), is `certified` | The certificate makes the engine's soundness irrelevant where a checker exists; where none exists the proof still stands, and the label says so | PC-1 to PC-5, LA-3 |
| RU-7 | How an undefined guard or `terminal when` settles | **Refuted**, cause `UndefinedEvaluation{where, cause}`, never a disabled step | A model whose own expressions are undefined on a reachable state does not satisfy the claim, as RU-5 reads an undefined claim | UE-6, DL-5, DL-7 |

### 10. Deadlocks

| ID | Rule |
| --- | --- |
| DL-1 | **Intended terminal states.** A package declares the intended terminal states of a state model with at most one `terminal` declaration per model alias, which names the model's alias, in one of two forms. `terminal when P`, where `P` is a state predicate evaluated through the one clause evaluator (ADR-016 FE-3) over the state's observation: a terminal state (SM-4) that satisfies `P` is intended. `terminal any`: every terminal state is intended; this is the per-model opt-out. A model with no `terminal` declaration intends no terminal state. `P` classifies terminal states only; a state that satisfies it and has a successor is not terminal. The spelling is illustrative; FSpec's shared grammar owns it (QS-12). The declaration is part of the checked package, so it is part of the subject and its obligation identity (§1 Scope). Amended by ADR-027 PD-1: for a protocol subject the intended terminal states are its finished states and those the protocol clause's own `terminal when P` marks, with `terminal any` the per-protocol opt-out; the model's `terminal` declaration is not read. |
| DL-2 | **Deadlock.** A deadlock is a reachable state of the subject that is terminal (SM-4) and not intended (DL-1). Enabledness is FA-2's, so a state is terminal exactly when no transition identity is enabled at it. The definition reads the state graph alone; fairness plays no part in it. Amended by ADR-027 PD-2 and PD-3: a deadlock of a protocol subject is a reachable terminal state that is not intended, and every protocol subject gets the deadlock-freedom item unless its protocol declares `terminal any`. Amended by ADR-025 MB-3: a state whose only enabled steps are stores limited by a memory bound is a boundary state, never terminal and never a deadlock. |
| DL-3 | **Reported by default.** For each distinct model subject among a request's temporal items (amended by ADR-022 GM-8: and its state-graph items), the request writer (ADR-013 O-20) adds one **deadlock-freedom item**, unless the package declares `terminal any` for the subject's state model. The item is a TP-1 invariant `always holds(not deadlocked)`, where `deadlocked` is DL-2's predicate, derived and not authored. Its obligation identity is the subject and the fixed item kind `deadlock-freedom` (ADR-013 O-09). It is recorded, negotiated and settled as a TP-1 item, with the verdict kinds of §1: V-1 when exploration completes with no deadlock, V-3 by EN-3, V-4 with a deadlock counterexample, and V-5, V-6 and V-7 as for any TP-1 item. |
| DL-4 | **Verdict and counterexample.** A reachable deadlock settles the deadlock-freedom item `refuted`, basis `decisive-counterexample`, `TerminalValue::Refuted` (V-4). Its counterexample is a CX-1 finite prefix from an initial state to the deadlocked state. `TemporalCounterexample` carries a `kind` member, `Formula` for every counterexample of §5, `Deadlock` for this one, and `UndefinedEvaluation{where, cause}` for UE-2's. The item kind and the counterexample kind state the cause; no label, basis or `TerminalValue` variant is added. EN-1's canonical deadlock counterexample is the canonical path to the first deadlocked state in FSpec FR-181 canonical breadth-first order. |
| DL-5 | **Replay.** CX-3 replays the prefix unchanged. At its last state it then enumerates the transition identities through `ModelSystem` and evaluates `P` when the package declares `terminal when P` for the model. No enabled identity and `P` false settles `reproduced-with-evaluated-witness` and the item `refuted`. `P` undefined settles the item `refuted` with cause `UndefinedEvaluation{where, cause}` (UE-6). An enabled identity, or `P` true, is a disagreement with the engine and settles `inconclusive`, `ReplayParity`. |
| DL-6 | **Claims read every terminal state the same way.** A deadlock changes no authored claim's verdict: every terminal state, intended or not, reads by SM-4, closed under a bounded profile and stutter-extended under infinite-trace. Under infinite-trace, a behaviour that deadlocks before `p` refutes `eventually holds(p)` with the stutter lasso (CX-1), and the deadlock-freedom item reports the same state as a deadlock; in a model that opts out, only the claim reports it. `terminal when P` changes only the deadlock-freedom item. |
| DL-7 | **Engines.** EN-1 decides the deadlock-freedom item in its first phase: a model state whose FR-120 expansion yields no successor and whose observation does not satisfy `P` is a deadlock. An expansion with an undefined contract conjunction, or a terminal state whose `P` evaluates undefined, refutes the item (UE-6); one with a refused contract conjunction settles V-6 `UndecidedSuccessor`, as for any item. EN-2 and EN-3 encode `deadlocked` as the negation of FA-2 enabledness over every transition identity, conjoined with the negation of `P`. |

### 11. Interval operators under infinite-trace

| ID | Rule |
| --- | --- |
| IV-1 | **Admission.** Under `filament.temporal.infinite-trace/v1`, every temporal operator that carries an interval under a bounded profile (`eventually`, `always`, `until`, `release`, `once`, `historically`, `since`, `triggered`) admits a closed interval `[a,b]` with `a <= b`, an interval `[a,*]` with an open upper bound, or none; the owner's ruling admitting mixed formulas (RU-4) admits `[a,*]` here, and bounded profiles refuse it. With an interval it is an **interval operator**; without one it is an unbounded operator. The two nest in any order, so `always (fail implies eventually always[0,10] healthy)` is admitted. `a > b` refuses as ADR-014 TR-3 states. The checked operator holds `Some(TemporalInterval)`, its upper bound `Finite(b)` or `Open`, for an interval operator and `None` for an unbounded one. The interval's key carries the infinite-trace profile identity (FSpec FR-255), so it never equals a bounded-profile interval. |
| IV-2 | **Meaning.** An interval operator has FSpec FR-091's offset meaning (future operators) or FR-092's (past operators), read over the infinite trace. Every future position exists, so no closed-boundary rule applies. Position 0 is the behaviour's authoritative origin (SM-3), so a past interval that reaches before position 0 reads atomic predicates there as false, FR-092's complete-history rule. Over a lasso, SM-8 states how positions past the represented trace read, past operators included. Each engine bounds its discrete evaluator visits with its own finite stage limit. An `[a,*]` operator is the limit of the closed interval `[a,b]` as `b` grows, so it keeps the closed form's left-operand range `[a,d)`: `eventually[a,*] p` and `always[a,*] p` read `eventually p` and `always p` from `a` positions on, `p until[a,*] q` holds when `q` holds at some position `j >= i+a` and `p` holds at every position `k` with `i+a <= k < j`, `p since[a,*] q` holds when `q` holds at some position `j <= i-a` and `p` holds at every position `k` with `j < k <= i-a`, and `release[a,*]` and `triggered[a,*]` are their duals as the closed duals are. Amended by ADR-027 PB-3: over a protocol subject an interval measures distance in counted steps (operations, events, sends and receives); fork, join, finish and the other control and memory steps are positions that do not move the distance. |
| IV-3 | **Translation.** An interval operator's meaning is its expansion into nested next-position steps, with `X` the next-position step and `X^d` `d` of them: `eventually[a,b] p` is `X^a (p or X p or … or X^(b-a) p)`; `always[a,b] p` is `X^a (p and X p and … and X^(b-a) p)`; `p until[a,b] q` is `X^a` applied to the disjunction over `d` in `[0, b-a]` of `X^d q` conjoined with `X^e p` for every `e < d`, which is FR-091's lower-bound convention; `release[a,b]` is its dual; a past interval operator expands into previous-position steps. `X` exists only in this definition; the authored grammar has no next-position operator. The automaton construction (SM-6) does not keep one state per pending `X^d` obligation. It is a **counter construction**: for each occurrence of an interval operator it keeps that occurrence's open obligations and merges each into one that subsumes it. For lower bound 0 over an operand with no interval operator, the earliest open deadline subsumes the later ones for `eventually` and `until`, and the furthest required position subsumes the nearer ones for `always` and `release`, so the occurrence keeps one counter with `b + 1` values. A past interval operator with lower bound 0 keeps one counter of positions since its operand last held, saturating past `b`: its values are the ages `0..=b` and one saturated value, `b + 2` values. For a nonzero lower bound, or an operand that holds another interval operator, the occurrence keeps its open obligations as a set of offsets in `[0, b]`. The translation answers to SM-1 (SM-7). An `[a,*]` occurrence keeps a shift counter with `a + 1` values, then the unbounded operator's automaton states. |
| IV-4 | **Safety fragment.** ADR-014 A-4's safety fragment admits every closed interval operator, in negation normal form: the truth of an interval operator at a position is decided within `b` positions of it. With an open upper bound it admits `always[a,*]`, `release[a,*]` and the past operators, as it admits their unbounded forms; `eventually[a,*]` and `until[a,*]` are outside it, as `eventually` and `until` are. A formula in the fragment is TP-3, so `always (req implies eventually[0,5] ack)` is TP-3. A formula with an interval operator under an unbounded `eventually` or `until` is TP-4, so the recovery-stability formula is TP-4. |
| IV-5 | **Cost.** *Size.* An interval operator with upper bound `b` unrolls to `b + 1` positions: an `a`-step shift and `b - a + 1` copies of its operand. Nested interval operators multiply, so a chain with upper bounds `b1 … bn` unrolls to `O(n × (b1 + 1) × … × (bn + 1))` for a formula of `n` nodes. *States, under IV-3's counter construction.* An occurrence with lower bound 0 whose operand has no interval operator keeps one counter, factor `f = b + 1`, linear in the bound. An occurrence that keeps a set of offsets has factor at most `f = 2^(b+1)`; that is also the bound for a construction that keeps each pending `X^d` obligation separately, which IV-3 does not use. Nested interval operators multiply their factors. The automaton has at most `c × f1 × … × fn` states, with `c` the size the unbounded operators alone give, and the EN-1 product has at most the reachable model states times that. EN-1 explores reachable product pairs only and materializes automaton states as it reaches them, so the cost paid is the reachable part. *Example.* The negation of the recovery-stability formula is `eventually (fail and always eventually[0,10] not healthy)`. Under the counter construction its automaton has 12 states: one before the failure and a counter of positions since the last unhealthy state, 0 to 10. With bound `b` it has `b + 2`. EN-2 encodes an interval operator over its `b + 1` positions at each unrolled step, so its encoding grows linearly in `b` per operator. |
| IV-6 | **Limit.** No syntactic cap on interval length applies beyond TR-3's `u64` bounds. EN-1's limits are FR-101's `Limits` plus `max_automaton_states`, an ADR-014 B-5 budget of FSL's own provider, like the rest of `ModelCheckLimits`, with a published default of 2^20 (1,048,576) automaton states, which a request raises like the other limits. `max_states` and `max_transitions` take FR-101's `Limits::default()` values, 10,000,000 and 100,000,000 (FR-126), with no second set, and every terminal record states the values used and whether one was reached. EN-1 counts distinct automaton states as the translation materializes them during product exploration, with checked arithmetic. Reaching the limit stops the run and settles V-7: `incomplete`, `Incomplete(LimitReached{limit, value, setting})` naming `max_automaton_states`, and the caller raises the limit or narrows the interval and reruns. |
| IV-7 | **Position counting.** An interval operator counts positions, so a formula that has one is not stutter-invariant: inserting a step that repeats a state can change its truth. The state-space reduction record (References) specifies how reductions treat such a formula. A transfer of a claim through a refinement mapping is ADR-020 CO-3 and CO-4: it holds only for formulas with no interval or previous operator (amended by ADR-020). |

### 12. Canonical translation state identity

PC-3, SM-6, LA-2 and IV-3 are amended by the following explicit new
representation choice. The owning translation SHALL construct
[FR-338](../functional/FR-338-check-an-en-1-closure-certificate.md)'s
closed structural state algebra and SHALL expose its complete RFC 8785
UTF-8 `AutomatonStateKey` octets. The form records bounded origin/each
activation, live signed occurrence obligations, canonical safety subsets,
Büchi membership, past memory and IV-3 counters/offset sets. Checked
operand paths keep repeated occurrences distinct; no enumeration index
is the automaton state identity.

EN-1's automaton state index remains a graph-local storage number. It
converts to the canonical structural key when producing PC-3/PC-4
certificates; the qualified checker recomputes that same structure through
LA-2. The key's encoding discriminator is not a new key domain. Import
requires canonical octets and context-resolved admissible facts, rather
than accepting arbitrary bytes supplied by the provider.

FR-338 reads open-upper until and its release dual by IV-2's shift: the
left operand is read only from the lower distance on, as the finite IV-3
lower-bound convention reads it. Under ADR-027 PB-3 it reads every protocol position while
advancing interval distance only on counted steps, closing a finite
upper-distance region after its zero-distance positions. Past truth
updates at every letter; ages and bucket distances advance only when
distance advances. Finite Boolean bucket transforms preserve chronological
truth without an unbounded list of zero-distance positions.

EN-1, PC-3, SM-6 and the finite-prefix-only consequence of §4 are further
amended for protocol future intervals: counted distance can cease on an
admitted infinite run, so a syntactic finite bound does not guarantee a
finite bad prefix. FR-338 defines a checker-owned negated-activation
acceptance construction and zero-counted cycle search, retaining the
original bounded/safety certificate keys and source classification.
A Closure certificate is sufficient only when that acceptance check also
completes with no admitted violation. It uses the actual resolved fairness
premise, never a new counted-progress assumption. Finite F/U occurrences
have least-fixed-point acceptance on protocol zero-distance runs, including
pre-lower shifts; the G/R dual retains greatest-fixed-point behavior.
Counterexamples use the existing replayed lasso shape and CX-5 ordering.
A counted exit does not make a zero-counted cycle harmless. This also
amends PC-4's protocol acceptance membership for finite F/U carries.
The core recomputes the auxiliary product lazily under explicit request
budgets; neither a stopped check nor a finite depth can erase a remaining
non-progress obligation. The closure/component checker boundary is
FR-338's closed TemporalCertificateCheck: Accepted, Rejected with the
existing certificate defect, or Stopped with the existing complete
IncompleteCause resource/cancellation payload. FR-127 maps the third
case directly to V-7, retaining the actual settings and source; no
CertificateRejected or WitnessFails substitute is permitted.

IV-3's earliest-deadline/furthest-extent subsumption and general offset
sets are represented by FR-338's closed window alternatives. Exact
arithmetic represents b+1 saturation even for u64::MAX b. Canonicalization
sorts only the current state's fact sets and never constructs the whole
automaton, searches shortest words or permutes graph vertices. IV-5's
reachable construction and IV-6's explicit materialization limits remain
the cost and stopping model. SM-7 parity remains required; authoring this
representation does not qualify an implementation.

### 13. Binding and qualifying the shared property machine

[MLTL FR-007](ix://agent-ix/filament-mltl/FR-007) binds the original
prepared property to the optional AGPL automata feature and exposes initial
states, ordered successors, property acceptance and structural views. Each
separately admitted FSL use retains
the original checked subject, clause occurrence, profile, role, ordered
binding and source captures and takes the original request's limits and
cancellation. An incompatible profile, in-process substitution of a
machine or view from a foreign owner, or absent checked fact yields the
original typed refusal at its original locus. Matching letters or local
identifiers do not authorize a different binding. FSL supplies the
letters and owns product search, evidence and settlement. FSL lends the
original positional or counted distance mode. For the bounded protocol
zero-count exception, only FR-329 admission supplies eligibility for the
exact lasso and binding. Pass that eligibility and the original edge count
bits, including the closing edge, to the TL program.

Generated Rust, symbolic and device routes consume the TL program or its
executable lowering. Their specializations preserve ordered reads, clocks,
obligations, property marks and unknown propagation. QSL-5066 owns
production adoption and the provenance and consumed-program receipt for
each adopted route. Those receipts are qualification evidence collected in
explicit runs outside the default performance clock. [ADR-029](./ADR-029-lifecycle-cli-provider-plugin-cache-codegen-boundaries.md)
governs independent S6a reconstruction from original checked inputs.
Certificate checking, counterexample reconstruction and the EN-4 audit
use that independent path. S6a rebuilds from original checked inputs with
checker-owned semantics. Producer TL programs, translated guards, marks
and reached state supply no checker authority. Existing FR-127 checking
and replay remain in force until the coordinated QSL-5104 mode migration.
The target default performs no evidence construction, writing, retention
or build-and-discard, and runs no independent recheck. Explicit evidence
and check modes retain current checked outcomes and failure rules.

The repository-wide discrete producer inventory is owned by
[QSL-5066](https://linear.app/agent-ix/issue/QSL-5066). It covers all
Round 3 producer families. The consumer mapping here describes property
bindings and does not define the inventory's scope.

| Consumer and requirements | Eligible machine use and ordered letters | Results and opt-in evidence or independent reconstruction |
|---|---|---|
| Model, FR-126 and FR-128 | Bind the selected clause to the admitted model and each original parameter instance. Read position 0 and real successors, including terminal stutter, in the original product traversal, keeping each captured activation separate. Use the viable-state safety subset for TP-1, TP-3 and deadlock monitoring, the bounded finite monitor for TP-2, and the negated generalized Büchi machine for TP-4. The model still classifies deadlock. | Preserve the original binding and deadlock classification. When requested, the prefix or lasso evidence gives the admitted trace. Replay rebuilds enabled steps, terminal status, captures and letters from the model. FR-338/339 reconstruct ordered successors and acceptance against the §12 keys. |
| Counted protocol, FR-213, FR-329 and FR-338/339 | Keep the admitted protocol, scheduler, read set, captures and position anchors. Read every actual position, including uncounted control and memory steps, advancing distance only on FR-213's counted steps, including terminal stutter. Use the model class mapping and the protocol non-progress acceptance check for finite future obligations. | Replay original steps, check closure with the applicable FR-205 cycle identity before fairness, and reconstruct the first failing activation. The bounded-profile lasso exception requires an original protocol model lasso with no counted step anywhere in the loop, including its closing edge. In explicit evidence mode preserve the trace and requested closure/component artifacts, including the identity required when a delivery index is read. |
| Hyperproperty, FR-175–183 | FR-176 binds the negated temporal body to the original quantifier lanes and universe keys. FSL checks `μ_U` on the incoming tuple of labels before feeding the post-state letter, including admitted lane stutter. Only matching steps enter the product. Incoming match undefinedness precedes letter undefinedness, which precedes component expansion in lane order. Use negated generalized Büchi and the accepting rejection sink for safety. FR-177 uses the positive body's viable states for each original existential tuple in the witness set. Check `μ_U`, then `μ_E`, then the joint post-position letter, keeping the original ranking of faults and empty sets. FR-178 uses the positive body's deterministic viable-state safety monitor at position 0 and each joint visible post-position after `μ_U`. A skipped step advances one component and the host move count, with no letter, match read or monitor change. FR-179 step relations, FR-180 code handoff and FR-181 possible-family search keep their admitted methods. | Keep tuple lane order, original match and per-lane fairness, canonical first evidence shape and FR-182 distinctions among violation, vacuity and an exhausted method. FR-183 independently rebuilds joint or projected positions, re-evaluates match and body in the original first-fault order, and retains skip/visible markings for projected counterexamples. |
| Statistical, FR-189 and FR-193 | For an admitted bounded finite event, bind the original event and test instance and feed the seeded sample in trace-index order. A step horizon `h` permits at most `h + 1` sampled positions including position 0. Stop at the first decision and use terminal false extension at a genuine early terminal, with no synthetic read, activation or draw. Timed observation, measures, rewards, censoring and test decisions retain their own rules. | Keep the test outcome and first retained witness by trace index, exact path probability and separate undefined-sample retention. FR-193 rederives draws and replays the original path, profile and bound, including qualitative conversion where admitted. Statistical acceptance keeps its original strength. |
| Probability, FR-196, FR-201 and FR-202 | Bind only property roles the native profile already admits. In the bounded monitor profile read position 0 and subsequent admitted event positions, make the first decision absorbing, and close a genuine terminal by that profile's false extension. Keep the full canonical product key including the original binding and formula-bearing context. FSL owns actions, draw masses, optimization and exact arithmetic. Other profiles retain their terminal, reset, reward, time and graph rules. | FR-201 independently rebuilds ordered actions, masses, full keys and bounded ranks (remaining future positions while running, zero when decided), then checks equations and coverage. FR-202 reconstructs the accepted action and original path set with exact mass and first decision. Model-only keys, local IDs and a producer graph cannot serve as evidence. |
| Refinement and transfer, FR-142/143/145, FR-899 and FR-1030 | When the FR-1030 abstract-claim premise is missing, use the existing model property route on the original admitted abstract subject, clause, binding and fairness. For liveness use its selected FR-529 stutter closure. Feed the original abstract positions, including the closure's permitted self-loop at a nonterminal state. Supplied premises keep their own admission. FSL still constructs the refinement relation, maps steps and stutter, evaluates mapped enabled and Taken, and owns weak and strong fairness, hidden candidates and their Streett conditions. | Keep the abstract claim result at its original slot, with FR-1030 transfer settlement and the FR-128 checker for explicitly requested closure-only lasso replay. For refinement evidence, independently replay the concrete path, reconstruct the abstract mapping and test both fairness premises and the first failing row, transition or lasso. Property recurrence does not discharge divergence or establish abstract Taken or the refinement relation. |

In liveness, retain one property mark per admitted signed recurrence
occurrence in canonical order. For guarded and unguarded TP-4 `on each`,
FSL owns activation set 0, containing only active states. Read an
original guard before any atoms and preserve the first
`UndefinedEvaluation` and activation locus. Synthetic finite closure
does not read the guard or activate. Real terminal stutter can. FSL
derives whole/each weak/strong transition fairness independently of
property and activation marks. Keep the FR-007 64-atom and
`PastOverFuture` boundaries and FR-329 bounded-lasso refusals where
applicable. Preserve value-size refusals and search-bound stops, time
limits and cancellation. Resource limits for a selected route apply on
that route. A stop or undefined evaluation supplies no Boolean truth or
fallback profile.

#### Qualification controls

Compare existing and candidate consumers on the same admitted subject,
binding and semantics. Require equal values, errors, verdicts, findings,
canonical order for ordered results, value-size refusals and search-bound
stops. Timing and cancellation behavior can differ with implementation and
speed. A diagnostic step count does not constrain execution. Qualification
has no requirement to reproduce the reference route's work or its time or
cancellation stop point. The evidence and reconstruction controls below run
in explicit evidence or independent-check modes.

| Consumer | Paired controls and first result |
|---|---|
| Model | FR-126-AC-2's `Counter` with event-position false extension and `on each` reaches 3 within `[0,3]`. Upper bound 1 refutes with the first prefix `0 -inc-> 1`. The closure checker accepts FR-338-AC-1's TP-1 artifact and reports FR-338-AC-2's `SuccessorMissing` at `(1,0)` after that state is removed. The component checker accepts FR-339-AC-1's weak-each artifact. Changing the `{(*, 0, q1)}` witness from `upd(b)` to `upd(a)` yields FR-339-AC-2's `WitnessFails` at that component's first state. |
| Counted protocol | FR-329-AC-8's fair fork/join lasso returns `Completed(true)` for `eventually[0,1]` with an atom true at a loop position at distance 0. With the atom false everywhere and bound `[1,1]`, the direct lasso result is `Completed(false)` at position 0. A counted closing edge gives FR-329-AC-9's refusal. The closure checker accepts FR-338-AC-31's TP-3 past-operator certificate over repaired `Fill` from source and from the checked package. Replacing the post-`attempt` key with the pre-`attempt` key yields `SuccessorMissing` at the reached state. |
| Hyperproperty | FR-176-AC-1's secure vault holds. Its leaky variant gives the canonical pair from `(0,0)` and `(1,0)`, in lane order, with joint `step(0)` and loop entry 1; FR-175/183 reproduce the first public-output difference at joint position 1. The unmatched FR-176 control retains `VacuousMatch`. FR-177-AC-2's secure `Opaque` keeps the singleton partner at every reachable universal state and holds. FR-177-AC-1's leaky case empties `X` first at position 1, with the universal lasso `(0,0) -step(0)-> (0,0)` and loop entry 0. FR-178-AC-1 holds with `mix` skipped and refutes under lockstep. The aligned leaky case of FR-178-AC-2 refutes at visible position 1, with paths of lengths 1 and 2 and exactly one skipped `mix` on the longer path. |
| Statistical | For FR-193-AC-3's `Health` under `Steady`, replay a fault sample for `probability <= 0.01 [eventually[0,1000] holds(not n.healthy)]`. It returns `Reproduced` and refutes the qualitative claim that the negation of the bounded eventuality holds on every behaviour. Replace the first fault-reaching step with the other choice of the same draw and its post-state key, drop the later steps and keep the seed and path probability. Replay returns `Inconclusive(ReplayParity)`. An early-terminal bounded event reads and draws no further position. As a native measure regression, FR-189-AC-1's `Service` P95 is accepted at 5 ms and rejected at 2 ms. Under FR-193-AC-1/3 with seed 7, keep the first over-2 ms witnesses in trace-index order and reproduce the witness on replay. |
| Probability | FR-201-AC-13's horizon-2 undelivered/delivered chain yields `3/4`. Initial and one-loss visits share the model key but keep distinct full keys with ranks 2 and 1. Changing rank 2 to 3 yields FR-201-AC-14's `RankBroken` at the initial full key. FR-202-AC-14's terminal non-target at horizon 2 reproduces the empty rejecting path of mass 1; a live undecided prefix cannot. |
| Refinement | FR-1030-AC-4's liveness premise holds over the abstract stutter closure and transfers through `CasRefinesCounter`. FR-1030-AC-7's `PendingTwo` takes one real step to value 1 and has the closure self-loop there as its sole violating loop. Replay the closure-only lasso and retain slot 1 as `refuted`; the transfer settles `inconclusive`, `premise-unproved`, naming slot 1 and result `refuted`. For the refinement boundary, FR-899-AC-3's `Pair` holds with weak abstract whole fairness and refutes with strong abstract whole fairness. Reproduce the first `AbstractUnfair{flipB}` lasso visiting `a = 0` and taking no `flipB`. AC-4 removes it under the stated concrete strong-each constraint, and AC-1's hidden `peek` loop still reports `HiddenUnfair{write}`. |

For the FR-176 first-fault order, replay FR-183-AC-9's position-1
collision of `μ_U` and the body letter and require the match conjunct
as the reproduced locus. In FR-183-AC-10, require the body atom as the
reproduced locus ahead of component `b`'s undefined contract conjunction
`G` at that position.
Substituting the later locus in either envelope settles
`inconclusive` with `Verdicts`.

Apply [MLTL TC-001](ix://agent-ix/filament-mltl/TC-001)'s direct
language, first-rejection and independent small-graph controls. On the
same admitted owner, independently rebuild initial states, ordered edges,
acceptance, first outcome and evidence through the existing checker and
replay entry points. Attempt in-process machine or view substitution
from a separate owner or occurrence with equal letter bytes and require
custody refusal. Portable canonical certificates may re-admit through
independent reconstruction from a matching source or checked package.
FR-338-AC-11 and FR-339-AC-4 retired the package-ID staleness test.
The portable check uses resolved clause context, complete keys and
evidence, with no same-instance or package-ID requirement.
Exercise competing semantic guard and atom faults, inactive guards,
reordered acceptance marks and synthetic closure versus terminal stutter.
In an explicit evidence run, validate the canonical encoding and schema
of the requested artifact. Use the independent checker to validate or
refuse that particular artifact. These are artifact and checker controls. Use QSL-5066's complete call-site inventory to check
every classified production route, including native and observed
execution, monitor revision and resume, EN-1/4/5, simulation and corpus
paths, mutation, and symbolic, generated and accelerated evaluation.
Account separately for independent S6a, non-discrete semantics and other
non-execution roles that the inventory excludes from production TL
consumption. CI fails for an unclassified production evaluator, and a
route cannot qualify without a positive receipt for the original TL
program identity, version and consumed instructions. Disable the provider
and require each production route's specific negative control without
replacement execution. Before adoption, feature-off builds retain the
reference route and dependency boundary.

Collect old and new costs over those same subjects, bindings and caller
options. Count model expansions across bindings separately from property
compilations, views, states, edges and letter work for diagnostics. Measure
peak memory and product wall time by phase and in total. Qualify the
QSL-5104 default after the mode migration, with evidence construction,
writing, retention and independent verification off. Measure requested
evidence writing, replay and verification separately. Report any newly
repeated model expansion per binding with its cause and measured cost.
Apply the result comparison above before claiming a speedup.

### 14. Discrete producer inventory and removal controls

An inventory entry names the public request, profile and backend mode,
the source or admitted-package dispatch, and the defining Rust symbol
that makes the temporal decision. Follow re-exports, generated calls,
and dynamically selected providers to the implementation. The unit of
retirement is the exact producer call site. One evaluator may have both
production and independent-reader callers. Classify each caller before
changing it.

These entries identify the implementation boundaries to audit. Keep the
observed source revisions, installed dependency pins and product receipts
on QSL-5066. A source match records a candidate for a control.
Qualification requires a separate release receipt. Production entries
retain their current disposition until the ordinary request consumes the
TL program and passes the applicable controls below.

| Public entry and profile | Current defining route and boundary | Positive control and required behavior with TL execution disconnected after adoption |
|---|---|---|
| Native `run` and Analyze, source and checked package, including observed finite/lasso and retained clauses | `fsl-command/src/command.rs::execute_prepared_clause_with_phases` calls `fsl-replay-clause/src/spine/clause.rs::run_clause_with_cancel_and_selection` for ordinary execution. The observed diagnostic's `execute_lowering` dispatch uses `run_temporal_valuation_with_cancel_and_selection` and `run_temporal_behaviours_with_cancel_and_selection` before comparison. `fsl-eval/src/temporal/evidence/call.rs::evaluate_temporal_evidence` and the replay clause evaluation own native temporal facts. Source and package admission remain checked owners. | Run the same selected clause from source and package, with captured and unknown observations, exact boundaries and an accepted result. Disconnect the producer from each entry before execution and require no completed native verdict or alternative producer attempt. |
| Monitor batch and live sessions, for model and protocol observations | Driver `fsl-cli/src/cli/monitor.rs::run` calls `fsl-command/src/command/monitor.rs::monitor`. The FSL monitor dispatch enters `fsl-monitor/src/monitor.rs::monitor_with_evaluator` or `fsl-monitor/src/monitor_session.rs::MonitorSession`. Its `advance_slots`, `checkpoint` and `resume` use native `fsl-replay-clause/src/spine/clause/clause_state.rs::ClauseState`. Keep exact time, clock reset, progress, correction, capture and observation ownership. | Extend `event_position_monitor_generation_and_host_streams_agree` in Driver's `fsl-cli/tests/monitor_cli.rs` and require consumed TL instructions in timestamped, end-only and resumed sessions, including overlapping activations, repeated eviction, correction and failed-close rollback. Disconnect before append and after resume. Require the typed failure at the selected operation, zero settlement from the abandoned append, and preservation of the prior checkpoint. Timed/window controls test their own admitted authority. |
| EN-1 model and counted protocol clauses, safety, liveness and bounded or graph-witness products | `fsl-analyze/src/analyze/items.rs` dispatches to `fsl-engine-explicit/src/model_check/check.rs::{check_model_retaining_system_with_accounting,check_model_with_stutter_closure_with_accounting,check_protocol_finalizing_with_accounting}`. `fsl-engine-explicit/src/model_check/liveness.rs` and `state_graph/explore.rs` reach native automata under `fsl-eval/src/automaton` and `fsl-eval-kernel/src/automaton`. FSL retains graph expansion, witness traversal, fairness and scheduler semantics. Pure reachability and operation predicates do not qualify as a temporal-program positive. | Use the §13 model/protocol result controls and counted closing edges, including a graph witness with a temporal property. Disconnect each producer on eligible source and package requests. Require refusal rather than a native machine or a graph-only result substituting for the property. |
| EN-1 hyperproperty and refinement-dependent premise | `fsl-engine-explicit/src/model_check/hyper.rs::check_hyper` and `hyper/single.rs::check_single_existential` use native property machines. The FR-1030 abstract-claim premise in Analyze invokes the model route with stutter closure when needed. Independent hyper replay, match predicates, relation construction and fairness remain separate from temporal reductions. | Use distinct quantifier lane identities, match-before-letter faults, an actual skip and a closure-only lasso from §13. Disable the temporal producer in each eligible input form. Require failure of the original member with no substituted tuple, fairness result, or legacy premise. |
| EN-5 exact probability and reward products | `fsl-analyze/src/analyze/exact.rs::{exact_probabilistic_item,run_package_exact}` calls the product builder. `fsl-engine-probabilistic/src/exact_probabilistic/plan.rs::Plan::of` uses `translate_body` and native `Monitor<PropertyAutomaton>`; `build.rs` constructs the product. Include bounded, cyclic, on-each, reward and long-run requests wherever an actual discrete property is admitted. Masses, quotient assumptions, optimization, timed regions and arithmetic remain FSL responsibilities. | Use the §13 horizon-2 product and eligible cyclic, on-each, reward and long-run property controls under original bounds. Disconnect only the temporal program. Each eligible request fails production rather than manufacturing a probability value from a graph missing the property. A pure reward solve with no temporal property records no TL work. |
| EN-4 statistical observation and settlement | `fsl-analyze/src/analyze/items.rs` calls `fsl-engine-statistical/src/statistical/model.rs::check_statistical_with_references`; its bounded event builds a native `Monitor<PropertyAutomaton>`. Windows, idle clocks, seeded observations, early stop and sample order stay distinct from the test decision. | Compare the §13 seeded Health/Steady result and first retained path, including early terminal and idle-clock controls. Disconnect production before its temporal observation. Require no accepted/rejected statistical conclusion as a substitute for the refusal. When asked, the independent audit reopens the original draw evidence. |
| Simulation, ordinary model tester, guided sampling and batched walks | `fsl-analyze/src/analyze/simulation_item.rs::simulate` dispatches sampled work to `sample_model_runs` or `fsl-eval/src/simulation/model/prepared_walk.rs::sample_model_runs_with_walk_backend`. Source and package model-test commands call `run_model_based_test`. Guided scoring through `fsl-bench/src/guided_suites.rs` exercises a library route and does not qualify an ordinary guided command. Pure choice, effect, transition and sample transport work consumes no temporal instructions. | Run a public simulation or tester request with real discrete observation settlement across multiple rows and a search-bound stop control. Disconnect the observation evaluator. Check the designated refusal and absence of a substituted verdict. Require an installed ordinary guided route with a matching positive before crediting its removal control. |
| Operational protocol replay and offline corpus | `fsl-command/src/command/analyze/protocol_replay.rs::prepare_protocol_replay` and `fsl-analyze/src/protocol_analysis/finite_replay.rs::{replay_trace,package_replay_trace}` use the operational evaluator that calls `fsl-replay-engine/src/model_check/trace_engine/mod.rs::evaluate_protocol_trace`. `fsl-command/src/command/corpus_replay.rs::replay_temporal_corpus` invokes the native clause request path. Resuming or correcting a monitor belongs to the live session entry, even when observations come from a recorded stream. | Re-run a real admitted finite protocol trace and a retained corpus member, preserving selection and the ordered findings. Check any requested evidence in an explicit mode. Disconnect operational production and require its typed failure. A corpus leg that only reopens an evidence record under ADR-029 remains independent. |
| Semantic mutation evaluation | `fsl-command/src/semantic_mutation.rs` and `fsl-engine-mutation/src/lib.rs` implement bounded function support. An ordinary temporal mutation producer and its receipt still require qualification. | A product temporal mutation fixture must exercise a surviving and a killed mutation by the original selected observation/capture and preserve the semantic finding and canonical order. Disconnection fails qualification without credit for a killed mutant. Checker-side artifact mutations remain independent. |
| Symbolic product/proof and temporal executable lowering | Driver `fsl-cli/src/cli/commands.rs::start_providers` installs the linked SMT engine. Codegen `crates/routed/src/routed/smt/provider.rs::{settle_temporal_item,settle_exact_temporal_item}` consumes FSL queries from `fsl-analyze/src/provider/temporal.rs::prepare_linked_temporal_queries`. Inventory the linked hyper and refinement requests separately. Ordinary export dispatch is `fsl-command/src/command/export.rs::run_selected_bytes`. | Extend Driver's `fsl-cli/tests/linked_smt_cli.rs::linked_smt_certifies_bounded_counter_through_analyze` with consumed TL instructions and independently checked solver evidence. Keep the solver available and disable TL at query construction before any producer query or alternative settlement. Qualify eligible executed export requests through their published artifact. Translation-only output remains diagnostic. |
| Configured process temporal provider | Driver `fsl-cli/src/cli/commands.rs::start_providers` starts an explicitly configured session. `fsl-cli/src/analyze_provider.rs::SessionProvider::exchange` forwards admitted requests through the selected session and existing answer owner. A process solver that executes an already TL-lowered query has the solver role. A process that lowers or evaluates the property has the producer role and needs a verified TL operation-set identity and provenance for its selected artifact and request. Configuration or a capability name alone establishes neither. No eligible installed temporal process positive has been established. | In explicit qualification, observe the actual selected artifact and its TL consumption. Keep negotiation healthy while disconnecting only TL execution/linkage. Require refusal for the selected route and for a same-capability artifact that substitutes a nominal verdict without consuming the program. If the selected producer's provenance cannot be verified, exclude it with a typed result and withhold qualification credit. Preserve independently requested checking for admitted evidence. |
| Generated Rust and embedded monitors | Driver `src/drive/generate_callback.rs::generate_runtime_monitor` calls `src/monitor/emit.rs::emit`, whose emitter writes position progression and verdict in `Monitor::observe` for its restricted origin-activated, unwindowed `always holds` shape. Its supported profiles are infinite trace and event-position false extension. Driver's separate `src/monitor/prepare.rs::prepare_monitor` constructs the Runtime `monitor::Program` expression closure and layout for an application-defined tick/event contract. Contract Runtime executes the checked expression program. An ordinary CLI consumer of that Runtime preparation is unverified. | Extend Driver's `tests/generate.rs::runtime_monitor_emits_the_same_working_module_from_source_and_handoff` positive with a consumed TL program receipt. Remove the TL-generated artifact or its bound provenance and require generation or use to refuse. For a standalone binary, disconnect its required instructions or linkage at build time. |
| Native compiled and device execution | `fsl-engine-explicit/src/model_check/native_prepare.rs::prepare_native_model` can use an installed successor compiler. `fsl-jit/src/native_model/provider.rs` and `fsl-gpu-plan/src/lib.rs::lower_function` cover native functions/transition or predicate work. Admission of an atom or successor kernel does not establish temporal interpreter equivalence or a device TL route. No qualified device route is required to retire the corresponding replaced CPU evaluator. | Compare the public route to its reference on the original predicate bindings using the §13 result contract. Disable TL instruction delivery for the specialized artifact. Require typed refusal with no silent restart or scalar substitution. If the selected backend lacks this admitted capability, require its typed exclusion with no consumed-work credit. |
| Optional native/TL comparison, offline lowering and static processing | `fsl-command/src/command/tl.rs::{lower,lower_over_package}` dispatches the optional `tl_lowering` request to `fsl-analyze/src/tl_adapter.rs::{lower_package_clause,cross_evaluate}`. Native publication and explicit FR-932 correspondence remain separate. Static checking, parsing, profile selection, and display do not settle temporal truth. | Exercise the explicit diagnostic and its unavailable-provider response separately. Ordinary positives must omit `tl_lowering` and demonstrate execution through the installed producer. |
| Public AGPL owner assessment | Bridge `src/report.rs::evaluate` calls the Apache retained helpers for closed future, online prefix and past. `src/report.rs::read` opens an existing assessment without evaluation. The audited product cohort has no verified ordinary FSL caller settling through this library assessment. | Extend Bridge `tests/tc_086_native_correspondence.rs` with a separate disconnection control for each retained assessment helper and require no settled assessment. `tests/tc_088_nonevaluating_read.rs` must continue to reopen admitted bytes independently. This callable control does not qualify ordinary monitor execution. |
| Independent S6a reconstruction and audit | `fsl-replay-certificate-check/src/certificate/closure.rs::{check_closure,check_components,check_protocol_closure,check_protocol_components}` and `model_check/replay.rs::{replay_model_trace_from_package,replay_protocol_trace_from_package}` reconstruct using original checked input. Probability verification and EN-4 draw replay retain their independent evidence readers. Classify by proof of independent call-site authority under ADR-029, including evidence replay dispatched from the ordinary `replay` verb. | Disable the producer and explicitly request independent reopening of matching evidence from a retained request. Require acceptance and rejection of corrupted successor, mark, bound, draw or first-witness controls. Prove the production entry cannot reach the independent reader as fallback to make a fresh claim. |
| Dense-time, zone, hybrid, window and tick semantics | `fsl-engine-zone/src/zone_check/search.rs::check_timed_model` and `fsl-hybrid-reference/src/lib.rs::one_step_schedule` serve their admitted non-discrete semantics. Timed and hybrid engines can feed discrete observations, which are inventoried separately. A different clock contract is not an alternate discrete evaluator. | Preserve independent known-good and refusal controls at tied stamps, terminal windows, exact zone bounds and hybrid/tick admission. Disconnect discrete TL only at the admitted observation part of mixed routes. Do not count a wholly nondiscrete result as TL work. |

#### Checking the inventory

Reuse the Rust architecture guard's source inventory
(`tools/arch-lint/workspace.rs::SourceIndex`) and definition resolution
(`tools/arch-lint/reexports.rs::Workspace`). Follow the
`evaluator-imports` pattern for alias, re-export and test-only negative
controls, and preserve the independent checker restrictions already
checked by `arch-lint-trusted-base`. A source match is an enforcement
input. Dispatch and generated/link evidence cover dynamic calls that the
source scanner cannot resolve. Fail the guard for unclassified production
calls, ambiguous duplicate classifications, stale definition rows, or
missing configuration or external artifacts. Exercise a planted new call
under a facade alias and an unclassified dynamic registration, and require
both to fail. Also remove a qualified route's link or generated artifact
and require the linked positive to fail at the original route. Record
which source census, package/feature graph, artifact and provider the
check actually inspected. Absence from an incomplete scan supplies no
clearance.

Check both `fsl-analyze`'s direct Apache dependency and the `fsl-command`
dependency through the AGPL `filament-mltl` bridge. The bridge's
`src/dispatch.rs::consume_temporal` is an owner-assertion adapter. The
adopted route uses the reviewed bridge execution and automata features
as applicable and a matching Apache operation-set identity. Qualification
checks the installed product's resolved graph and actual link or generated
references across FSL, Driver, Codegen and admitted external consumers.
Use the existing layering, direction and trusted-base checks for the
dependency policy, including build, optional, target and test edges.
FSL and the AGPL bridge may depend on Apache TL and consume its
Apache-owned public ABI. The Apache crates may expose only generic
TL-owned types and must remain independent of FSL, the AGPL bridge and
restricted source across their entire resolved graph. A reverse edge or
an FSL or bridge type in the Apache ABI fails qualification, as do a
second instruction authority or a generated evaluator with unverifiable TL
operation-set provenance. The current guards cover dependency policy. The
product link and generated-source census remains an implementation gate.

Each producer positive uses the linked release, original public request
and result writer. In explicit qualification, use the existing receipt to
identify the selected, started and completed implementation, checked
occurrence and binding, TL program identity, version, consumed
instructions and any typed exclusion. Test disconnection against the
same request and settings, requiring the designated typed failure and
zero replacement producer executions. Compare outputs using the §13
result contract. Sweep length, window, nesting, activation density,
period, ambiguity and width. Record preparation, construction, execution
and fixed product overhead in the migrated QSL-5104 default mode. Clock
explicit evidence production and independent verification separately. For the online monitor,
use the designated 4k–64k complete-session ladder. Require a complete-session
doubling ratio of at most 2.3 there and rule out whole-execution staging of
observations in the qualified online route. After the last verified caller transfers, remove duplicate comparison construction, replaced native scans, replaced
discrete residuals and automata, and finally obsolete shadow switches
and exceptions. Executable clearance requires the relevant production
and explicit-mode controls.

### Ordinary closed sampled origin

For a one-sample closed record trace, the ordinary source and admitted-package
requests use the shared TL producer for an origin-activated event-position
false-extension clause whose complete checked formula is
`eventually[0,0] holds`. The clause has no capture, guard, aggregate or fairness
premise. Select from the original checked request and formula before reading a
letter. The existing `TemporalLetters` owner reads its unique original atom and
retains typed non-value outcomes. TL's prepared closed-word evaluator settles
the Boolean value for the only admitted anchor, with explicit limits for two
nodes, one atom, one carried position and one completion. Its fixed graph-walk
and index setup takes a separate bounded lease from the original caller.
TL includes the evaluation rows in its own scratch lease and reserves result
storage separately. The FSL report
retains its original basis, selection, source attribution and sample. The
selected evaluator's stop or execution fault ends that selection.
Other admitted shapes and the separately requested FR-932 comparison retain
their existing evaluators.

### Sampled origin safety cutover

The first ordinary monitor transfer is a sampled finite feed into an open
infinite-trace property, with one origin activation and an unbounded
`always holds` over a single checked condition. Select this class from
the checked clause and admitted request before constructing either evaluator.
It excludes a cutoff, lasso, reference subject, progress ledger, fairness,
guard, capture or aggregate. The Wind BrakeAt18 request exercises the class.
For a selected clause, only the TL residual may reduce the temporal word.
A missing program or an unavailable compiled TL route yields the existing
typed failure at that clause.

The compiled FSL node and sample reader retain the predicate, activation,
observation and source identities. A native read supplies one Boolean atom
to the residual. The original typed undefined or refusal remains with FSL
and follows the same report and disposition rules as the shipped monitor;
these results never become a false observation or a completion unknown.
The owner maps TL's current-visit breach key to the original staged
sample and document. The earliest report, later breach events, their order
and the existing empty-input, open-prefix and finish semantics remain
observable. Ordinary caller mode retains outcome-only TL carry and requests
ordered support only in the explicit mode.

The original clause mark owns the TL inverse edit for each selected staged
advance. The existing session journal restores rejected changes and publishes
breaches only after all clauses commit. A restored residual uses the same
versioned clause-state slot. The checkpoint authority must authenticate the
exact emitted carry and continuation, including the earliest concrete breach
after eviction, against the original package and occurrence, TL program and
version, stream, clock, binding, activation and evidence mode. The verifier
must establish this custody before calling TL restore. Comparing the live
source and package identities to the fields supplied in a checkpoint does
not establish custody of those emitted state bytes. Refuse old clause-state
versions through the typed version refusal for the residual route.

Test the ordinary source and checked-package routes against the existing
BrakeAt18 behavior for an empty input, an all-healthy prefix, a typed
undefined/refused input, and first and continuing breaches. Repeat with a
discarded identity window, a rollback followed by retry at the same visit,
and a checkpoint restored after eviction. A mismatched or unauthenticated
payload refuses before any report or atom read. The qualification also
disconnects the selected TL program and verifies the same ordinary request
fails without executing the native temporal producer. Keep this selection
inactive until the existing checkpoint owner can issue and verify the
required custody across process restart.

## Consequences

- A temporal claim over a finite model subject gets a `proved` or `refuted`
  verdict from FSL's own explicit-state engine, safety and liveness, with
  weak fairness. No IR or CG engine work is needed for that, only CG's
  negotiation arm.
- Every verdict states its strength through FSpec's existing labels and
  settlement bases plus `ProofBasis`. Bounded-to-`k` is `inconclusive`, so a
  depth-limited search never reads as proof.
- Replay, monitors and the engines share the temporal semantics. Requested
  independent replay rechecks a refutation from its original checked inputs.
- Counterexamples are ordinary FSL traces over the model and replay without
  the engine that found them.
- The explicit-state path makes the temporal spine migration and FR-120
  `ModelSystem` the critical path for model checking in FSL.
- The retained product graph costs memory proportional to the reachable
  product. State-space reduction is the place that cost is addressed.
- Every request with a model subject reports that subject's reachable
  deadlocks unless the model opts out, and every claim's verdict stays its
  SM-1 truth over stutter-extended terminal states.
- Infinite-trace formulas can nest bounded operators under unbounded ones.
  Their automaton grows with interval length, linearly per operator in the
  common lower-bound-0 shapes, and `max_automaton_states` turns an oversized
  translation into a stopped run rather than a refusal.

## Amendments made with this record

Each amended cell carries an "Amended by ADR-018" note.

- ADR-011 §1: the S6c stage row, and the E10 and E11 edges in the stage
  diagram; the S6b output role covers any negotiated IR-lowered backend; the
  S8 row compares a model counterexample's replay with the S6c refutation.
  §2.1: the E10 and E11 rows, and the E9 row's `replay_model_trace` entry.
  §4: S6c admits only S4 outputs. §6.1: layer A `fsl-analyze` with
  `model_check`, serving S6c; layer 5 with the model subject and the
  property-automaton translation; layer 6 `replay` with the verdict types,
  certificate checkers and settlement map (LA-1 to LA-3). §6.2: the
  `model_check` module row. T-13: the
  driver runs S6c, E11 and the E9 replay of a model counterexample.
- ADR-013 O-16: the proof column takes the model-check verdicts, with
  `ProofBasis` and `certification` on `Proved`, the new `InconclusiveCause` variants and
  their categories, and the replay settlements of a model counterexample.
  O-24 public type: `Proved` carries a `ProofBasis`, and the typed
  inconclusive causes include the four new ones.
- ADR-014 §1 B-5 "When reached": a run that completes its search horizon
  `k` (EN-1's `max_depth`) settles `inconclusive` `BoundReached{depth: k}`;
  a run stopped before it completes the horizon settles `incomplete`; EN-1's
  budget type is `ModelCheckLimits`. §2 B-1
  table, row "Temporal interval under `filament.temporal.infinite-trace/v1`":
  optional, refused only as `a > b`. §3 TR-3: under infinite-trace
  an operator holds a closed interval, an `[a,*]` interval or none (IV-1). §3 TR-8 and §10
  scenario 1: EN-1 is a registered liveness backend. §5 A-2: the
  infinite-trace admission admits closed intervals. §5 A-4: the safety
  fragment admits interval operators (IV-4), and lasso evaluation is the
  semantics every engine answers to (SM-1).
- ADR-016 §6: its rules hold for `explore` and `sample`; a model-check result
  reaches proof accounting through negotiation (§3), and a model
  counterexample enters E9 (§5).
- `spec/spec.md`: the index row for this record and for the compiler
  requirements that implement it.

## Alternatives Considered

- **Nested depth-first search for acceptance cycles.** Rejected. It handles
  one acceptance set, so weak fairness needs a degeneralization step, and it
  gives strong fairness no place to refine. SCC decomposition over the
  retained graph handles both and serves EF and AG EF.
- **On-the-fly emptiness during exploration.** Deferred to state-space
  reduction. Two phases keep the canonical counterexample simple to define
  and keep FR-101's engine unchanged apart from edge retention.
- **Bounded-to-`k` as a `proved` result qualified by `k`, through a new
  `FiniteBound` on the formula domain.** Rejected. FSpec FR-161 forbids proof
  from finite prefixes, and V-5 states the same strength as `inconclusive`
  with its depth, with no change to ADR-014 §4.
- **A separate verdict vocabulary for model checking** (exhaustive,
  bounded, inductive as new labels). Rejected. FSpec FR-360 and FR-243
  already carry the distinction; `ProofBasis` adds only the method and depth.
- **Universes as `ProofBound`s for EN-1.** Rejected, as in ADR-016 §2. A
  universe is part of the subject and enters the obligation identity as such.
- **Deadlock as a separate refusal instead of a stutter extension.**
  Rejected. The stutter extension keeps every behaviour infinite under
  infinite-trace, so "the system gets stuck before `p`" is an ordinary
  liveness refutation.
- **Deadlock as a conjunct of every claim over the subject.** Rejected. A
  claim would settle `refuted` on a behaviour where SM-1 says its formula is
  true, which breaks SM-7, and a TP-2 `on origin` claim could no longer settle
  V-2 at its horizon, because deadlock freedom is unbounded. One derived item
  per subject reports the deadlock once (DL-3).
- **Deadlock reporting as an exploration finding.** Rejected. A finding
  never reaches proof accounting (ADR-016 §6), so a model checked as
  deadlock-free would carry no verdict saying so.
- **A per-model opt-out with no terminal predicate.** Rejected. A model that
  halts on purpose in some states and can still get stuck in others would
  lose the report entirely; `terminal when P` keeps it.
- **`each` as the unmarked granularity.** Rejected. It is the stronger
  premise, so an unmarked constraint would assume more than TLA+'s `WF` and
  could prove a claim that holds only because every receiver and argument
  vector is served (RU-2).
- **Bounded `on each` clauses as the only form of bounded response under
  infinite-trace.** Rejected. They cannot put a bounded operator under an
  unbounded one (RU-4).
- **A syntactic cap on interval length.** Rejected. Automaton size depends
  on the formula's shape as well as its bounds (IV-5); a ceiling on the
  states actually materialized stops only the runs that are too large.
- **Model checking inside the simulation outcome.** Rejected. ADR-016 §6
  keeps exploration out of proof; the model checker is a negotiated backend
  with its own identity and result map.

## References

- Linear QSL-384: the infinite-trace profile requirements, which specify
  the observed-arm replay entry (CX-2).
- Owning ticket: Linear QSL-366. Its FSpec half, QS-1 to QS-13, is FSpec
  FR-360 to FR-370 (Linear STD-131). The language-feature tickets that build on
  this record: QSL-365 (strong fairness), QSL-367 (refinement mappings, whose record is ADR-020),
  QSL-368 (state-space reduction, whose record is ADR-021 on
  filament-spec-language#568), QSL-369 (EF and AG EF), QSL-370
  (hyperproperties).
- TL-256: the tl-mltl infinite-trace acceptance criteria. FSpec FR-251 gives
  closed-past infinite-trace requests the `mltl.infinite-trace/v1` TL target and
  every other infinite-trace request no TL target, so TL is not an engine for
  unbounded properties here; its
  conformance lassos are candidates for QS-10 (a).
- FSpec V1-TEMP-021 to V1-TEMP-026: infinite-trace capability inventory rows.
  V1-TEMP-026's `unsupported` settlement holds until EN-1's provider
  registers.
- The planned SMT backend and its SMT/runtime parity corpus are in the
  contract IR lane (Linear IR-33 and its predecessor).
- Later research on lowering to TLA+ and Quint: RES-40, RES-42, RES-49,
  RES-50.
- The protocol transition system that makes a `parallel` protocol a model
  subject: ADR-027 (Linear QSL-396).
