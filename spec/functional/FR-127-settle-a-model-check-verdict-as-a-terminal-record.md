---
id: FR-127
title: "Settle a model-check verdict as an FSpec FR-331 terminal record"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-015
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-013
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-014
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-018
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-069
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-072
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-126
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-255
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-128
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-338
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-339
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-314
    type: depends_on
---
# FR-127: Settle a model-check verdict as an FSpec FR-331 terminal record

## Description

FSL SHALL settle every temporal item over a model subject that EN-1 decides
as exactly one FSpec FR-331 terminal record whose value states the verdict's
strength (ADR-018 V-1, V-4 to V-7). `fsl-replay` owns the terminal record,
its category map and the `ProofBasis` and `InconclusiveCause` additions
(ADR-013 O-24, as amended by ADR-018), whose category map covers every
value ADR-018 V-1 to V-8 names. `fsl-replay`, in the qualified core,
also owns the one settlement map from `ModelCheckOutcome` (FR-126), and the
certificate checkers and counterexample replay path used when the request
selects `EvidenceMode::Checked`. The driver calls the map with the outcome
`fsl-analyze` returns and the originating request's `EvidenceMode`.

## Use case

A verification operator reads a run's results. A `proved` item says how it
was proved: exhaustive exploration, a bounded-complete unrolling, or
induction. A depth-limited search that found nothing says `inconclusive`
with its depth, never `proved`. A run that hit a limit says which limit, its
value and how to raise it. A counterexample is independently replayed when
evidence checking is explicitly requested; otherwise the exact engine's
refutation settles without replay or evidence writing.

## Semantic authority and boundary

FSpec owns the verdict table onto FSpec FR-360 and FR-243,
the method and depth members of the FSpec FR-331 terminal record, and the new
inconclusive causes on the wire (ADR-018 QS-6; References). This
requirement specifies FSL's types and its map from EN-1's outcomes. The SMT
backend's outcomes (V-2, V-3, `InductionNotClosed`) reach `TerminalValue`
through CG's map (ADR-018 DS-2), and a V-8 settlement through negotiation;
FSL supplies their types and categories.

## Inputs

- A `ModelCheckOutcome` (FR-126), with its `ProofCertificate` for `Holds`.
- For a certificate check: FR-098's replay request for the subject's
  package (package reference and byte provision), the subject's universes
  and initial-state snapshots, and the item.
- For `Violated`: the FR-072 result of replaying its counterexample
  (FR-128), or the `ReplayRefusal` that stopped it.
- For a cancelled run: the `CancelCause` its `Cancel` handle carries
  (FR-276).
- For an SMT proof of a temporal item: the `SmtProofOutcome` CG's SMT map
  hands over, the item's FR-338 `CertificateRequest`, and the request's
  FR-245 `CertificateCheckLimits` and FR-276 `Cancel` handle.

## Outputs

`TerminalValue` (`fsl_replay::proof_result`) with these additions:

```rust
pub enum ProofBasis {
    Checks { success_checks: u32 },   // Kani positive-check bounded proof; zero-check is inconclusive
    Exhaustive,
    BoundedComplete { depth: u64 },
    Inductive { depth: u64 },
}

pub enum Certification { Certified, Uncertified, Trusted }   // ADR-018 PC-1

// TerminalValue::Proved { basis: ProofBasis, certification: Certification }
// InconclusiveCause gains:
//   BoundReached { depth: u64 }, InductionNotClosed { depth: u64 },
//   UndecidedSuccessor, NoInitialState, NoInstance,
//   CertificateRejected { rule: CertificateRule, at: CertificateLocus },
//   written certificate-rejected{rule, at} (FSpec FR-331)
//   InvalidRequest { requested, certified },
//   written invalid-request{requested, certified}: the request-consistency
//   refusal, naming the two refinement names
//   RefutedIgnoringConstraints, written as the FSpec FR-331 inconclusive
//   cause refuted-ignoring-constraints; its lasso violates an explicitly
//   ignored memory constraint and is not an ordinary counterexample.
//   ProtocolAssumptionNotEstablished { reason, identities, witness },
//   written protocol-assumption-not-established (FSL FR-148): protocol
//   assumption strengthening or an undecided relation; never a
//   RefinementFailure and never a refutation.
//   FingerprintCollisionBound { fingerprint_bits, fingerprint_seed,
//   fingerprint_key_inputs }, written as FSpec FR-331 cause
//   fingerprint-collision-bound: EN-1 completed an opt-in inexact search
//   without a candidate violation; preserve the selected width, seed and
//   input-occurrence count, and emit no proof basis or certificate (FR-126).

// ProductStateRef, ClosureCertificate, CertificateRule: FR-338.
// ComponentCertificate, ProofCertificate: FR-339.
// IncompleteCause gains LimitReached { limit: ModelCheckLimit, value: u64, setting: RequestSetting },
//   FSpec FR-331's limit-reached; setting is the FR-255 setting name that raises it.
//   A monitor run (FR-251) writes the same record with limit `event_buffer` and
//   setting `monitor.max_event_rate`.
//   Cancelled { source: CancelCause }, written cancelled{source} (FSpec FR-331),
//   source the CancelCause wire name: requested or deadline (FR-276).
```

An SMT proof of a temporal item reaches the settlement map through this
handoff, a type and an entry of the `fsl-replay` facade:

```rust
/// The proof bases an SMT backend reports (ADR-018 V-2, V-3).
pub enum SmtProofBasis {
    BoundedComplete { depth: u64 },
    Inductive { depth: u64 },
}

/// What CG's SMT map hands FSL for an SMT proof of a temporal item: the
/// proof's basis and the solver's certificate when one came with it.
pub struct SmtProofOutcome {
    pub basis: SmtProofBasis,
    pub certificate: Option<SmtProofCertificate>,   // FR-314
}

pub fn settle_smt_proof(
    request: &CertificateRequest<'_>,   // FR-338: the item, its recompiled package and re-admitted subject
    outcome: &SmtProofOutcome,
    limits: &CertificateCheckLimits,     // FR-245: the request's actual limits
    cancel: &Cancel,                     // FR-276: the request's actual handle
) -> TerminalValue;
```

CG calls `settle_smt_proof` from its `replay` adapter module, as it calls
FR-182's `settle_hyper_smt` for an HP-2 item. An SMT proof of a temporal
item settles through `settle_smt_proof` and through no other entry. CG's SMT map
constructs every other SMT outcome of a temporal item (V-5,
`InductionNotClosed`, V-7 and replayed counterexamples, ADR-018 DS-2).
`SmtProofBasis` names only the two SMT bases, so a `Checks` or `Exhaustive`
basis cannot reach FR-314's checker. A refinement item's SMT records settle
through FR-146.

The certificate types and checkers are FR-338's and FR-339's. Their closed
`TemporalCertificateCheck` result has three alternatives: `Accepted`,
`Rejected(CertificateRejection)` and `Stopped(IncompleteCause)`. `Stopped` carries only
the existing `LimitReached{limit,value,setting}` or `Cancelled{source}`; it
adds no kernel or wire cause.

`InvalidRequest{requested, certified}` is the request-consistency refusal of a
simulation certificate: `requested` is the name of the refinement the request
names and `certified` is the name of the refinement the certificate names.
It carries the two names and nothing else.

and the FSpec FR-331 terminal record carrying the value, its FSpec FR-360 label, its FSpec FR-243 basis and its O-16 category.

## Behavior

### The map from EN-1's outcomes

- The settlement map SHALL map each input to exactly one row of this table:

| Verdict | Input | FSpec FR-360 label | FSpec FR-243 basis | `TerminalValue` | O-16 category |
| --- | --- | --- | --- | --- | --- |
| V-1 | `Holds{Exhaustive, certificate: None}` with `EvidenceMode::Off` | `proved` | `closed-scope` | `Proved{basis: Exhaustive, certification: Uncertified}` | success |
| V-1 | `Holds{Inductive{depth}, certificate: None}` with `EvidenceMode::Off` | `proved` | `closed-scope` | `Proved{basis: Inductive{depth}, certification: Uncertified}` | success |
| V-1 | `Holds{Exhaustive, certificate: Some(c)}` with `EvidenceMode::Checked` and the core checker accepts `c` | `proved` | `closed-scope` | `Proved{basis: Exhaustive, certification: Certified}` | success |
| V-6 | `Holds{Exhaustive, certificate: Some(c)}` with `EvidenceMode::Checked` and the core checker rejects `c` | `inconclusive` | `unsettled` | `Inconclusive(CertificateRejected{rule, at})` | inconclusive |
| V-4 | `Violated` with `EvidenceMode::Off` | `refuted` | `decisive-counterexample` | `Refuted`, with no replay evidence | violation |
| V-4 | `Violated` whose requested replay settles `reproduced-with-evaluated-witness` | `refuted` | `decisive-counterexample` | `Refuted` with accepted replay evidence | violation |
| V-4 | `Violated` with `kind: UndefinedEvaluation{where, cause}` whose requested replay reproduces the undefined value at `where` (FR-128) | `refuted`, cause `UndefinedEvaluation{where, cause}` | `decisive-counterexample` | `Refuted` | violation |
| V-5 | `BoundReached{depth}` | `inconclusive` | `unsettled` | `Inconclusive(BoundReached{depth})` | inconclusive |
| V-6 | `Undecided(UndecidedSuccessor)` (a refused contract conjunction), `Undecided(NoInitialState)` or `Undecided(NoInstance)` (an item with zero instances, FR-125) | `inconclusive` | `unsettled` | `Inconclusive(cause)` | inconclusive |
| V-6 | `Violated` whose replay settles `inconclusive` (`Verdicts` or `NoValue`) | `inconclusive` | `unsettled` | `Inconclusive(ReplayParity)` | inconclusive |
| V-6 | `Violated` whose replay refuses with `ReplayRefusal::UnfairLasso` (FR-131), an unfair lasso, which EN-1 never builds (ADR-019 SV-4) | `inconclusive` | `unsettled` | `Inconclusive(ReplayParity)` | inconclusive |
| V-6 | The protocol liveness engine returns `RefutedIgnoringConstraints` (FR-228), because its lasso violates an ignored memory fairness constraint | `inconclusive` | `unsettled` | `Inconclusive(RefutedIgnoringConstraints)` | inconclusive |
| V-6 | `Violated` whose FR-149 simulation certificate names a different refinement than its request | `inconclusive` | `unsettled` | `Inconclusive(InvalidRequest{requested, certified})`, naming the two refinement names | inconclusive |
| V-6 | `Violated` whose replay refuses with any other `ReplayRefusal` variant except an internal fault | `inconclusive` | `unsettled` | `Inconclusive(ReplayRefused)` | inconclusive |
| — | `Violated` whose replay refuses with `InternalFault` | `failed` | `unavailable` | `Failed` | failed (ADR-013 O-16 internal failure) |
| — | An SMT result whose `check_smt_proof` or `check_refinement_smt_proof` returns `SmtProofCheck::Fault` (FR-314, FR-315 "Internal faults") | `failed` | `unavailable` | `Failed` | failed (ADR-013 O-16 internal failure) |
| V-7 | `Stopped{cause: ResourceExhausted, limit: Some(ReachedLimit{limit, value})}`, a limit reached | `failed`, execution `resource-incomplete` | `unavailable` | `Incomplete(LimitReached{limit, value, setting})` | incomplete |
| V-7 | `Stopped{cause: Cancelled, limit: None}` | `failed`, execution `resource-incomplete` | `unavailable` | `Incomplete(Cancelled{source})`, written `cancelled{source}` | incomplete |

- With `EvidenceMode::Checked` and an outcome of `Violated`, the settlement
  map SHALL settle it `refuted` only after replay reproduces the counterexample.
  With the default `EvidenceMode::Off`, the exact engine's `Violated` outcome
  settles directly and independent replay is skipped. Evidence construction,
  independent checking, and emission follow the single paired mode; there is
  no check-only or write-only selection.
- When the protocol liveness engine returns `RefutedIgnoringConstraints`,
  the settlement map SHALL write the typed FSpec FR-331 cause
  `refuted-ignoring-constraints` as `inconclusive`. It SHALL retain neither a
  `refuted` label nor a proof basis, and it SHALL NOT send the lasso to the
  ordinary counterexample replay path or write it as a standard
  counterexample.
- When a claim, a contract conjunction or a `terminal when` predicate
  evaluates undefined on an admitted behaviour (ADR-018 UE-1, UE-6), the
  settlement map SHALL settle the item `refuted` with cause `UndefinedEvaluation{where,
  cause}`, carried as its counterexample's `kind` (ADR-018 UE-1, UE-2); it
  SHALL add no label, basis, `TerminalValue` variant or category for it.
- The settlement map SHALL write in a limit-reached record the limit, its
  value and the FR-255 setting that raises it (FR-126 `ReachedLimit`,
  FR-255 Behaviors 9 and 11), `max_automaton_states` included:

  | `ReachedLimit` | `limit` | `value` | `setting` |
  | --- | --- | --- | --- |
  | `{MaxStates, v}` | `max_states` | `v` | `model_check.max_states` |
  | `{MaxTransitions, v}` | `max_transitions` | `v` | `model_check.max_transitions` |
  | `{MaxAutomatonStates, v}` | `max_automaton_states` | `v` | `model_check.max_automaton_states` |
  | `{EvaluationStop(stop)}` | the common stopped outcome and its `StopRecord` fields | the bound and needed amount carried by `stop` | `stop.setting` |
  | `{MaxCandidates, v}` | `max_candidates` | `v` | `expansion.max_candidates` |

- When a V-7 stop is an evaluator stop, the settlement map SHALL preserve the
  common `StopRecord` unchanged in the terminal outcome, including its cause,
  setting, bound, needed amount and location. The same applies to a stop that
  a certificate check (FR-338, FR-339) returns. Model-check and expansion
  limits retain their own setting names in the settlement record.
- The settlement map SHALL write in each exploration record, the values of `max_states`, `max_transitions` and
  `max_automaton_states` the run used and whether any was reached (FR-126
  defaults).
- The settlement map SHALL give a run that completes every depth up to `k`
  execution `completed` and truth `pending` (V-5), and a run that reaches a
  budget before completing `k` V-7 (ADR-014 B-5 as amended by ADR-018).
- For explicit search the map SHALL write the method `explicit-state`, and
  for V-5 the depth.
- The settlement map SHALL settle a `DeadlockFreedom` item through the same map;
  its V-4 record carries the counterexample whose `kind` is `Deadlock`.
- The settlement map SHALL bind the subject in the record's obligation identity
  (ADR-013 O-09), so a verdict holds for exactly its subject.

- FR-072's replay causes `Verdicts` and `NoValue` SHALL settle the item
  `inconclusive`, cause `ReplayParity`, spelled `replay-parity` on the wire
  (FSpec FR-364); `Verdicts` names FR-072's replay result and
  `replay-parity` the item's cause, and no other name is used for either.

### Proof certificates

- With `EvidenceMode::Checked`, the settlement map SHALL run the core
  checker for an included `Holds{Exhaustive}` certificate, `check_closure`
  or `check_components`, and settle `Proved{Exhaustive, Certified}` when it
  accepts and `Inconclusive(CertificateRejected{rule, at})` when it returns
  `Rejected`. A `Stopped(cause)` SHALL settle V-7, execution
  `resource-incomplete`, basis `unavailable`,
  `TerminalValue::Incomplete(cause)`, category incomplete. The map SHALL
  preserve the applicable cancellation source. The limits
  and `Cancel` handle supplied to the checker are the request's actual ones;
  no certificate failure or unproved result substitutes for a stop. When
  `EvidenceMode::Off`, no certificate checker or counterexample replay runs.
  The exact proof is `Uncertified` and the concrete refutation retains its
  original status. No evidence payload is emitted.
- The checkers SHALL be FR-338's `check_closure` and FR-339's
  `check_components`; a rejection names the rule and the product state at
  which it failed.
- The request adapter SHALL include a captured certificate in `SmtProofOutcome`
  only for `EvidenceMode::Checked`. When given a certificate, `settle_smt_proof`
  SHALL run FR-314's `check_smt_proof` on the request, the outcome's
  `basis` and its `SmtProofCertificate`, and settle `Proved{basis, ..}` with
  `basis` the outcome's `BoundedComplete{depth}` or `Inductive{depth}`, and
  with
  `certification: Certified` when it returns `Verified`,
  `Inconclusive(CertificateRejected{rule, at})` when it rejects, and
  `proved` with `Uncertified` when it returns `Unverifiable` or the
  outcome's `certificate` is `None` (ADR-018 PC-6).
  In `EvidenceMode::Off` the adapter passes no certificate to settlement.
  A valid proof basis settles as `Uncertified` without checking or evidence.
  When `check_smt_proof` returns
  `Fault`, it SHALL settle `failed`, `TerminalValue::Failed` (the table's
  row). The map SHALL supply the
  request's actual `CertificateCheckLimits` and `Cancel` handle to
  `check_smt_proof` and `check_refinement_smt_proof`; when either returns
  `Stopped(cause)`, the map SHALL settle V-7 as for `check_closure` above:
  execution `resource-incomplete`, basis `unavailable`,
  `TerminalValue::Incomplete(cause)` with the exact limit, value and
  setting or cancellation source, category incomplete, never `proved`. A proof from any other
  native engine with no core certificate checker SHALL
  carry `Uncertified`; one from a third-party plugin SHALL
  carry `Trusted`; a positive-check Kani `Checks` proof SHALL carry
  `Uncertified` and wire basis `bounded-proof`, even though the prove path is
  in the qualified core. A zero-check, cover-unsatisfied or vacuous Kani
  result SHALL settle `Inconclusive(KaniVacuousProof)` with no proof basis or
  certification. Every `Proved` carries exactly one
  certification; each settles `proved` and maps to success (ADR-018 PC-1). CG's C-09 map (ADR-013 C-09, ADR-011 T-13) and its SMT
  map (ADR-018 DS-2) construct the values of their backends; this
  settlement map covers FSL's native engine, EN-1, and the SMT certificate
  check.
- **Bounded-complete basis check.** Independently of `EvidenceMode`,
  before it settles an SMT
  `BoundedComplete{depth}` result, with a certificate or without one, and
  before every other rule for that result above, the settlement map SHALL
  check the basis against the item: when the item is not a TP-2 `on origin`
  item, or `depth` is below the item's ADR-014 TR-4 horizon `h` (ADR-018
  V-2), it SHALL settle `inconclusive`, `unsettled`,
  `Inconclusive(CertificateRejected{ShapeMismatch, Query { part: Unrolling
  }})`, run no certificate check and charge nothing, never `proved`
  `Certified` or `Uncertified`. Below `h` the claim can fail at a position
  the query does not reach (FR-315 "Monitors"). This rule is the
  settlement's first step whichever entry settles the result; under the
  `fsl-replay` handoff entry for an SMT proof of a temporal item it is that
  entry's first step, ahead of its rule that a result with no certificate
  runs no check and settles `Uncertified`, which applies only to a basis
  this rule admits. FR-314's checker applies the same rule to a certificate
  it is given.
- Downstream need (IR/CG overlap): FSL needs CG's SMT backend to build its
  queries with FR-315's encoding and to hand each SMT `BoundedComplete` or
  `Inductive` result over with the solver's proof certificate, each refuted
  query and its proof in a format FR-314 names, so that the SMT label can
  be checked away (ADR-018 DS-2).

### Categories of every proof value

- `TerminalValue::category` SHALL map `Proved{basis: Checks{success_checks:
  n}, certification: Uncertified}` with positive `n` to success. A zero-check,
  cover-unsatisfied or vacuous Kani result is instead
  `Inconclusive(KaniVacuousProof)` and maps to inconclusive, with no proof
  basis or certification. `Proved` values with basis `Exhaustive`,
  `BoundedComplete{depth}` or `Inductive{depth}` map to success under the
  certification rules above.
- For a valid `Proved` value, certification does not change the category of
  its basis; positive-check Kani `Checks` is valid only with
  `Uncertified`. `Inconclusive` with each new cause, including
  `CertificateRejected`, SHALL map to inconclusive, and
  `Unsupported(cause)` SHALL map to unsupported.

## C6. Results and counterexamples

The replay vocabulary SHALL carry the original typed outcome or a finite
induction proof with a positive induction depth. The latter uses the existing
inductive proof basis and has no exploration statistics. Missing exploration
counts SHALL remain inapplicable, never zero. The analyzer composes the
engine report after settlement. A runtime ID never crosses the wire.

The existing `fsl_foundation::evidence::EvidenceMode` SHALL be the one public
verification setting, used without a second pair of Boolean controls. `Off`
is the default and selects ordinary execution. `Checked` pairs evidence
construction/emission with independent checking where the selected route
supports it. A strict request decoder rejects unknown and duplicate members.
Neither mode weakens the mathematical conditions of the method. Ordinary
success is uncertified. Only an accepted independent check can confer
certification. A route that cannot provide requested checking reports its
existing typed unavailability; rejection and interruption preserve their
typed settlement.

| Input | `EvidenceMode::Off` | `EvidenceMode::Checked` |
|---|---|---|
| Exhaustive without certificate | Settle an uncertified exact closure without inventing a reduction | Preserve the exact closure; report checking unavailable if the route supplies no certificate |
| Holds with certificate | Settle the exact proof without checking the certificate | Check against the originating request and emit the checked evidence |
| HoldsReduced | Preserve reductions and proof strength | Report unavailable when no applicable certificate checker exists |
| Finite induction | Settle the inductive basis, with no exploration counts | Check initialization, preservation and conclusion when the method supplies a checker |
| Violated | Lift the chosen concrete witness without independent replay | Replay against the original subject and claim, then emit the accepted evidence |
| FingerprintComplete, BoundReached, Undecided | Preserve inconclusive completion, bound or cause | Preserve the same result; do not claim a proof or refutation |
| Reduction, Memory, RecoveryView | Preserve the mapped unsupported or inconclusive reason | Preserve the same reason unless a specific checker applies |
| RefutedIgnoringConstraints | Preserve the diagnostic without claiming a refutation | Preserve the same diagnostic; do not replay it as an ordinary counterexample |
| Incomplete, Stopped, StoppedShared | Preserve incomplete cause, cancellation, deadline or limit | Preserve the same incomplete cause; do not convert it to a verdict |

For a refutation the discovery owner SHALL retain predecessor and origin
history through reconstruction. Borrow from the selected end to the
original root, undo permutations, restore each action occurrence, choice,
post-state key and lasso boundary in forward order, then release the borrow.
A foreign ID, cycle in the predecessor chain, missing action or corrupt row
is a typed failure. A malformed history cannot settle as refuted. Mathematical
witness construction is required even when independent replay is off.

The history owner SHALL issue an opaque `WitnessEnd` tied to its store and
subject. Its closed alternatives SHALL distinguish a state finding, a
transition finding, and a temporal loop with an owner-checked loop entry.
`reconstruct(end)` SHALL walk only that history, validate every predecessor,
permutation and retained step, and return the concrete temporal counterexample
or its typed witness failure. The outcome passed to settlement SHALL remain
bound to the originating subject, claim and method basis. The analyzer SHALL
compose the engine report from the settled outcome and expose the actual
executed route and applicable search counts to the product runner.
The passive route observation SHALL include
`execution_class: Option<ExecutedRouteClass>`. The closed route classes SHALL
be `General`, `Compiled`, and `Mixed`, where `Mixed` means both general and
compiled execution actually occurred for the observed request. The producer
sets this field from dispatch that executed; an observer or consumer SHALL
not infer it from backend, stage, checker name, or counts. `None` means the
route was not exposed or did not execute. Adding the observation SHALL
preserve the request's refusal, cancellation, deadline, and other
interruption semantics, including when interruption occurs before admission.
The shared `ExecutedRouteClass` SHALL be owned by `fsl-engine-kernel` and
re-exported through `fsl-command::command` and `fsl-analyze::analyze`.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-127-AC-1 | Each row of the map settles its `TerminalValue`, FR-360 label, FR-243 basis and O-16 category exactly as the table states: `Holds{Exhaustive, certificate: None}` with default `EvidenceMode::Off` settles `Proved{Exhaustive, Uncertified}`; with `EvidenceMode::Checked` and an accepted certificate it settles `Proved{Exhaustive, Certified}`; a rejected checked certificate settles `Inconclusive(CertificateRejected{rule, at})`; a `Violated` result settles `refuted`, with replay required only in `EvidenceMode::Checked`; `BoundReached{depth: 2}` carrying depth 2 and method `explicit-state`; `Undecided(UndecidedSuccessor)`; `Undecided(NoInitialState)`; `Stopped{ResourceExhausted, {MaxStates, 2}}` settling `Incomplete(LimitReached{limit: max_states, value: 2, setting: model_check.max_states})`. | Test (TC-522) |
| FR-127-AC-2 | `TerminalValue::category` maps a positive-check Kani `Proved{Checks{1}, Uncertified}` with wire basis `bounded-proof` to success; zero-check, cover-unsatisfied and vacuous Kani results map to `Inconclusive(KaniVacuousProof)` with no proof basis or certification, category inconclusive. `Proved{Exhaustive, Certified}`, `Proved{BoundedComplete{depth: 5}, Certified}`, `Proved{BoundedComplete{depth: 5}, Uncertified}` and `Proved{Inductive{depth: 2}, Uncertified}` map to success; `Inconclusive` with `BoundReached{1}`, `InductionNotClosed{2}`, `UndecidedSuccessor` and `NoInitialState` maps to inconclusive. | Test (TC-522) |
| FR-127-AC-3 | With `EvidenceMode::Checked`, FR-126-AC-1's weak `each` proof carries an accepted certificate and settles `proved`, `closed-scope`, `Proved{Exhaustive, Certified}`, success. Its counterexample under the constraint with no granularity settles `refuted` after FR-128 replay reproduces it. The same counterexample replayed in an envelope for the weak `each` clause, whose fairness it fails, settles `inconclusive`, `ReplayParity`; a replay whose loop does not close settles `inconclusive`, `ReplayRefused`; one whose formula evaluates `true` on replay settles `inconclusive`, `ReplayParity`. A replay that returns `InternalFault` settles `failed`, category failed. With `EvidenceMode::Off`, the proof and refutation settle without checker or replay and with no evidence emitted. | Test (TC-522) |
| FR-127-AC-4 | FR-126-AC-6s `max_automaton_states` run settles FR-360 `failed`, execution `resource-incomplete`, result `incomplete`, `unavailable`, and `Incomplete(LimitReached{limit: max_automaton_states, value: 50, setting: model_check.max_automaton_states})`; a cancelled run settles `incomplete` and preserves its requested or deadline cause. Every record states the three model-check limits used and whether one was reached. FR-126-AC-5s `max_depth` 2 run settles `inconclusive`, `BoundReached{depth: 2}`, execution `completed`, truth `pending`; its evaluator-bounded run settles with the common stopped outcome and StopRecord. | Test (TC-522) |
| FR-127-AC-5 | With `EvidenceMode::Checked`, FR-126-AC-3's deadlock-freedom violation settles `refuted` after replay, with a record whose counterexample `kind` is `Deadlock`, and the record's obligation identity differs from the authored claims' over the same subject. With `EvidenceMode::Off`, the exact violation settles without replay or emitted counterexample evidence. | Test (TC-522) |
| FR-127-AC-6 | With `EvidenceMode::Checked`, FR-126-AC-9's undefined-evaluation counterexample settles `refuted`, `decisive-counterexample`, `Refuted`, category violation, after FR-128 replay reproduces it, and the record's counterexample carries `kind: UndefinedEvaluation{where: position 2, cause: division-by-zero}`. The same payload with its cause changed to another undefined reason settles `inconclusive`, `ReplayParity`. With `EvidenceMode::Off`, no independent replay occurs. | Test (TC-538) |
| FR-127-AC-7 | With `EvidenceMode::Checked`, FR-338-AC-1s TP-1 proof with its accepted certificate settles `proved`, `closed-scope`, `Proved{Exhaustive, Certified}`; with FR-338-AC-2s `(1, 0)`-removed certificate it settles `inconclusive`, `unsettled`, `Inconclusive(CertificateRejected{SuccessorMissing, (1, 0)})`. Exhausting the auxiliary checker graph budget returns `Stopped(LimitReached{max_states, value, model_check.max_states})` and settles `Incomplete` with those exact members; a certificate check stopped by an evaluator bound preserves the common StopRecord and settles `Incomplete`. Caller and deadline cancellation retain their causes. Neither stop settles `CertificateRejected` or `WitnessFails`. With `EvidenceMode::Off`, the proof settles `Uncertified` and no check runs. | Test (TC-522) |
| FR-127-AC-8 | With `EvidenceMode::Checked`, FR-339-AC-1's weak `each` proof with its accepted certificate settles `Proved{Exhaustive, Certified}`; with FR-339-AC-2's `upd(a)` witness it settles `Inconclusive(CertificateRejected{WitnessFails, ...})` naming that component's first state. With `EvidenceMode::Off`, no certificate check runs and the exact proof settles `Uncertified`. | Test (TC-522) |
| FR-127-AC-9 | The `TerminalValue`s `Proved{Checks{3}, Uncertified}` with wire basis `bounded-proof`, `Proved{BoundedComplete{depth: 5}, Certified}`, `Proved{BoundedComplete{depth: 5}, Uncertified}`, `Proved{Inductive{depth: 2}, Uncertified}` and a plugin's `Proved{Exhaustive, Trusted}`, as CG's maps and the settlement map construct them, each read `proved` with category success, never `inconclusive`, and each keeps its one certification. Zero-check and cover-unsatisfied Kani outcomes read as `Inconclusive(KaniVacuousProof)` with no proof basis or certification; `Inconclusive(CertificateRejected)` maps to category inconclusive. | Test (TC-522) |
| FR-127-AC-10 | A replay result with cause `Verdicts` settles the item `inconclusive`, cause `ReplayParity`, written `replay-parity` in the FSpec FR-331 record. | Test (TC-522) |
| FR-127-AC-12 | **RETIRED (staleness check withdrawn).** The criterion asserted that a replay request with another package's `package_id` refuses `PackageIdMismatch`; no replacement. | Test (TC-1141), retired |
| FR-127-AC-13 | **RETIRED (staleness check withdrawn).** The criterion asserted the stale closure and component certificate settlements; no replacement. | Test (TC-1141), retired |
| FR-127-AC-14 | `settle_smt_proof`, a `fsl-replay` entry, settles each `SmtProofOutcome` for FR-314-AC-1's `Counter` items: `BoundedComplete{depth: 3}` with FR-314-AC-1's accepted certificate as `Proved{BoundedComplete{depth: 3}, Certified}`, `proved`, success; `Inductive{depth: 1}` with its accepted certificate as `Proved{Inductive{depth: 1}, Certified}`; `BoundedComplete{depth: 3}` with `certificate: None` as `Proved{BoundedComplete{depth: 3}, Uncertified}`, with no check run and the request's meters unchanged; FR-314-AC-2's `QueryMismatch` certificate as `Inconclusive(CertificateRejected{QueryMismatch, Query { part: Unrolling }})`; FR-314-AC-2's `hole` certificate as `Proved{BoundedComplete{depth: 3}, Uncertified}`; FR-314-AC-5's limit-stopped certificate as `Incomplete(LimitReached{MaxCertificateBytes, 1, certificate_check.max_certificate_bytes})`; FR-315-AC-30's faulting rebuild as `Failed`. A crate whose only FSL dependency is `fsl-replay` names `SmtProofOutcome`, `SmtProofBasis`, `SmtProofCertificate` and `settle_smt_proof` and compiles. | Test (TC-1199) |
| FR-127-AC-15 | With `EvidenceMode::Checked`, over FR-314-AC-1's `Counter` under event-position false-extension, an SMT `BoundedComplete{depth: 0}` result for `always[0,3] eventually[0,1] holds(c.value = 3)` (horizon 4) settles `inconclusive`, `Inconclusive(CertificateRejected{ShapeMismatch, Query { part: Unrolling }})`; the same result with a certificate settles the same before query encoding. `BoundedComplete{depth: 3}` for `always holds(c.value <= 3)` settles the same; depth 3 for `always[0,3] holds(c.value <= 3)` (horizon 3) settles `Proved{BoundedComplete{depth: 3}, Certified}` with an accepted certificate. With `EvidenceMode::Off`, the outcome settles `Uncertified` without checking or evidence, even when the backend captured a certificate, because the adapter omits it before settlement. | Test (TC-1201) |
| FR-127-AC-16 | The settlement map maps evaluator `StopRecord`s to incomplete records with their applicable cause, setting, bound, needed amount and location; it also maps `{MaxCandidates, 1}` to `Incomplete(LimitReached{limit: max_candidates, value: 1, setting: expansion.max_candidates})`. Each model-check or expansion setting is one the FR-255 settings operation accepts. | Test (TC-522) |
| FR-127-AC-19 | A run whose `spill_memory_ceiling_bytes` is 1024 and cannot continue after spilling returns `Stopped{ResourceExhausted, {SpillMemoryBytes, 1024}}` and settles `incomplete`, execution `resource-incomplete`, `Incomplete(LimitReached{limit: spill_memory_bytes, value: 1024, setting: model_check.spill_memory_ceiling_bytes})`, category incomplete; no model verdict, certificate or proof basis is emitted. | Test (TC-3245) |
| FR-127-AC-17 | FR-228-AC-10's `RefutedIgnoringConstraints` engine result settles as `inconclusive`, `unsettled`, `Inconclusive(RefutedIgnoringConstraints)`, with no basis and no standard counterexample record; it is never readable as `refuted`, `Refuted` or any proof. | Test (TC-673) |
| FR-127-AC-18 | A `Violated` outcome whose FR-149 simulation certificate names a different refinement than its request settles `inconclusive`, `unsettled`, `Inconclusive(InvalidRequest{requested, certified})`, `requested` the refinement name in the request and `certified` the one in the certificate. | Test (TC-556) |
| FR-127-AC-20 | A `FingerprintComplete` completion from any FR-126 exact-search route settles `inconclusive`, execution `completed`, result `inconclusive`, with FSpec FR-331 cause `fingerprint-collision-bound` and the selected fingerprint width, seed and key-input occurrence count; it carries no proof basis or certificate and never settles `proved`, `refuted` or `Holds`. The model route uses this map directly; protocol settlement uses `settle_protocol_check` with these same terminal semantics; state-graph and HP-5 outcomes use FR-169, HP-1 through HP-4 and HP-6 use FR-182, and refinement outcomes use FR-144, each delegating to the corresponding FR-127 cause semantics. | Test (TC-3244) |
| FR-127-AC-21 | With `EvidenceMode::Off`, an `Inductive{depth: 1}` temporal proof with no certificate settles `proved`, `Proved{Inductive{depth: 1}, Uncertified}`, with no checker run or evidence emitted. An exact `Violated` result settles `refuted`, `decisive-counterexample` without independent replay. | Test |
| FR-127-AC-22 | The two `EvidenceMode` variants preserve the concrete witness and implement the paired behavior: `Off` performs no independent check or evidence emission; `Checked` requests both where supported. Unknown and duplicate wire values fail. Finite induction supplies a basis without counts. Exhaustive matching covers every outcome above and preserves typed failures. | Compile controls and targeted tests |
| FR-127-AC-23 | For passive `AnalyzeRouteObservation`, `execution_class` is `Some(General)`, `Some(Compiled)`, or `Some(Mixed)` only when the producer observed that actual dispatch for the request; it is `None` when dispatch did not occur or route class is not exposed. Changing or omitting an observer does not change the route, settled outcome, refusal, cancellation, deadline, or pre-admission interruption. No class is inferred from backend or stage. | Compile controls and route-observation tests |

## Dependencies

- ADR-018 §1 (V-1 to V-8, `ProofBasis`, the new causes, length, depth,
  UE-1 and UE-2);
  ADR-013 O-16 and O-24 as amended by ADR-018; ADR-014 B-5 as amended.
- [FR-069](FR-069-implement-typed-proof-result-envelope.md) (terminal record
  and category map), [FR-072](FR-072-implement-typed-replay-result.md)
  (replay result), [FR-126](FR-126-check-a-temporal-clause-over-every-behaviour-of-a-model.md),
  [FR-128](FR-128-replay-a-model-counterexample.md),
  [FR-338](FR-338-check-an-en-1-closure-certificate.md) and
  [FR-339](FR-339-check-an-en-1-component-certificate.md) and
  [FR-314](FR-314-check-an-smt-proof-certificate.md) (the checkers),
  [FR-315](FR-315-encode-the-smt-lib-transition-relation.md) (the SMT encoding).

## References

- FSpec FR-364 (the `replay-parity` cause).
- FSpec FR-363 (every-behaviour temporal verdicts) and FR-360 (the
  infinite-trace result disposition): the FSpec half of ADR-018 QS-6 (Linear
  STD-131).
