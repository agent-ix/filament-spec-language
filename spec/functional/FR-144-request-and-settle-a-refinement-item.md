---
id: FR-144
title: "Request and settle a refinement item"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-018
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-013
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-014
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-018
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-020
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-075
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-123
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-124
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-127
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-142
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-143
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-148
    type: depends_on
  - target: ix://agent-ix/filament-semantic-value/FR-121
    type: depends_on
---
# FR-144: Request and settle a refinement item

## Description

FSL SHALL write one requirement record for each refinement declaration and
settle it as exactly one FR-331 terminal record (ADR-020 §5 "Claim kinds",
"Strength" and "Negotiation", RE-4, RS-9). The record's kind is
`temporal-satisfaction`, its property form is TP-5 `Refinement` with a
safety half and, when `F_A` is non-empty, a liveness half. Layer 6,
`fsl-replay`, owns the map from a `RefinementOutcome` (FR-142, FR-143) and the replay of
its counterexample (FR-145) to `TerminalValue`, extending FR-127's map.

## Use case

A verification operator reads the result of a refinement request. A
`proved` refinement says it was proved by exhaustive exploration of the
concrete subject. A refuted one has a replayed counterexample. A
refinement whose liveness half FSL cannot decide says so and still reports
what the safety half found. The concrete model's own deadlocks are reported
beside it as a separate item.

## Inputs

- A `CheckedRefinement` in the S4 package (FR-135).
- The request's concrete subject and the abstract subject's initial
  snapshots.
- A `RefinementOutcome` (FR-142, FR-143) or the refusal `check_refinement`
  returned, and for a `Violated` half the
  FR-072 result of replaying its counterexample (FR-145) or the
  `ReplayRefusal` that stopped it.
- For a protocol refinement, FR-148's typed
  `ProtocolAssumptionNotEstablished` outcome and, when present, the FR-145
  `ProtocolAssumption` replay result.

## Outputs

- A requirement record (`temporal-satisfaction`, `Unbounded{domains}`)
  with `PropertyForm::Refinement{liveness: bool}` (TP-5), where `liveness`
  is `true` exactly when `F_A` is non-empty. The variant is
  `filament_semantic_value::fairness::PropertyForm::Refinement { liveness }`,
  a fifth variant of FSV FR-121's `PropertyForm` (the type FR-123
  records), encoded as the JSON object `{"refinement":{"liveness":<bool>}}`
  and ordered after `Liveness`, `liveness: false` before `true`.
  `RefinementFailure` (ADR-020 RC-1, FR-141) stays an FSL type: only the
  property form crosses the semantic-value seam.
- `InconclusiveCause::MappingUndetermined` beside FR-127's causes, written
  on the wire as cause `mapping-undetermined` (FSpec FR-379).
- `InconclusiveCause::ProtocolAssumptionNotEstablished{reason, identities,
  witness}` for FR-148. It is written `protocol-assumption-not-established`
  and carries the paired assumption witness when one exists; it is not a
  `RefinementFailure`.
- One FR-331 terminal record per refinement item, carrying the item's
  `TerminalValue`, each half's `TerminalValue` (none for an item settled from a
  refusal), the method
  `explicit-state`, its FSpec FR-360 label, FSpec FR-243
  basis and O-16 category by FR-127's table.

## Behavior

### Requirement record and request

- S3 SHALL write one requirement record for each refinement declaration,
  keyed by its occurrence key, with kind `temporal-satisfaction` and the
  TP-5 form. No other capability kind SHALL be written for it.
- Negotiation SHALL route the record by its kind and form to the
  explicit-state engine's provider (FR-075), whose manifest advertises
  `temporal-satisfaction`; a record whose concrete subject declares
  `time dense` routes to EN-6's provider instead (FR-430).
- The item's obligation identity SHALL bind the refinement node, the
  concrete subject and the abstract subject's initial snapshots (ADR-013
  O-09), so its verdict holds for exactly that concrete subject against
  that abstract subject with the derived universes.
- For FR-124's derivation the request writer SHALL count a refinement item
  as a temporal item over the concrete subject, so the request carries the
  concrete subject's deadlock-freedom item unless the concrete model's
  package declares `terminal any` for it. A refinement item SHALL NOT add a
  deadlock-freedom item for the abstract subject (ADR-020 RS-9).

### Settlement

- The item's value SHALL be:
  - the safety half's value when the safety half is not `Holds`;
  - `Proved{basis: Exhaustive, certification: Certified}` when the safety
    half holds, FR-149 accepts its certificate and `liveness` is `None`, for
    a concrete subject that does not declare `time dense`; for one that
    does, `Proved{basis: ZoneCertified, certification: Certified}` when the
    safety half holds, FR-245 accepts its refinement-form zone certificate
    (FR-244) and `liveness` is `None`;
  - the liveness half's value when it is `Checked`;
  - `Unsupported(unsupported-requested-capability)` when it is
    `Unsupported`, with the record carrying the safety half's value
    `Proved{basis: Exhaustive, certification: Certified}` beside it, or
    `Proved{basis: ZoneCertified, certification: Certified}` for a `time dense`
    concrete subject (ADR-020 AX-5).
- Each half's value SHALL come from FR-127's map, with
  `Undecided(MappingUndetermined)` settling V-6 `inconclusive`,
  `Inconclusive(MappingUndetermined)`, and an `UndefinedEvaluation`
  counterexample settling V-4 `refuted` with that cause once it replays
  (ADR-020 RE-5).
- A protocol refinement with `ProtocolAssumptionNotEstablished` SHALL settle
  the item `inconclusive`, basis `unsettled`, with that exact typed cause,
  after FR-145 reproduces its assumption-relation outcome. It SHALL NOT
  settle `refuted` or `proved`. A mismatch SHALL settle
  `Inconclusive(ReplayParity)`; a replay refusal SHALL settle
  `Inconclusive(ReplayRefused)`. A product limit before the relation is
  decided SHALL settle `incomplete` with the limit cause, never
  `ProtocolAssumptionNotEstablished` or `proved`.
- A `Violated` half SHALL settle `refuted` only through its replay (FR-145)
  settling `reproduced-with-evaluated-witness`; a replay that settles
  `inconclusive` SHALL settle V-6 with `ReplayParity` (wire cause
  `replay-parity`, FSpec FR-379), a refusal V-6 with
  `ReplayRefused`, and a fault `failed`. A `StepVerdict::Fault` (FR-141), from
  an internal fault in the mapping, settles the item `failed` likewise. A
  refusal from `check_refinement` (FR-143: an internal fault in the second
  phase) settles the item `failed` with that fault and no half value.
- The record SHALL read neither model's `terminal` declaration; its value SHALL
  be the same under every combination of them.
- **Certificate.** A refinement whose abstract subject is a model and whose
  product proves SHALL settle `proved` only after FR-149's checker accepts
  its certificate. A protocol refinement whose abstract side is a protocol
  subject follows FR-148: neither its protocol-step decisions nor its
  additional checks have a core certificate checker. FR-149's simulation
  certificate covers the model-subject step relation and does not certify
  protocol-subject decisions. A completed proof of the protocol refinement
  therefore settles `proved` with `certification: Uncertified`
  (FR-148-AC-2, TC-553). For a concrete subject that declares `time dense`
  and an abstract model subject, the certificate is the zone certificate of
  FR-244's refinement form and the checker is FR-245's (FR-430); a rejection
  SHALL settle V-6 `CertificateRejected{rule, at}` (ADR-018 PC-2), and a checker stopped by a limit
  V-7 naming the limit, a cancelled check V-7 naming the cancellation, and a check stopped by an expansion that names no limit V-7 `ResourceExhausted` (ADR-020 CT-3).
- **Certification label.** A `proved` record SHALL carry ADR-018 PC-1's
  `Certified` label when every half was certified. A `proved` with a
  liveness half, or with an abstract protocol subject whose safety decision
  has no core certificate checker, SHALL settle `proved` labelled
  `Uncertified` (ADR-020 CT-4, RU-7; FR-148-AC-2).

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-144-AC-1 | `CasRefinesCounter` writes one requirement record (`temporal-satisfaction`, `PropertyForm::Refinement{liveness: true}`); with its `ensure` row removed, `liveness: false`. The record routes to the explicit-state provider. The request carries the concrete subject's deadlock-freedom item and none for the abstract subject; with `terminal any` on `Impl::Counter` it carries none. | Test (TC-549) |
| FR-144-AC-2 | `CasRefinesCounter` settles `proved`, `closed-scope`, `Proved{basis: Exhaustive, certification: Uncertified}`, method `explicit-state`, safety half `Proved{basis: Exhaustive, certification: Certified}` and liveness half `Proved{basis: Exhaustive, certification: Uncertified}`. The divergence variant settles `refuted`, `decisive-counterexample`, after its lasso replays, with safety half `Proved{basis: Exhaustive, certification: Certified}` and liveness half `Refuted`. | Test (TC-549) |
| FR-144-AC-3 | FR-142-AC-4's `writes` variant settles `inconclusive`, `unsettled`, `Inconclusive(MappingUndetermined)`, category inconclusive; FR-142-AC-6's `only` variant settles `refuted`, `decisive-counterexample`, cause `UndefinedEvaluation`, after FR-145 replay reproduces it. FR-143-AC-4's hidden-field refinement with its `ensure` row settles `unsupported`, `unavailable`, `Unsupported(unsupported-requested-capability)`, with the safety half `Proved{basis: Exhaustive, certification: Certified}` on the record. | Test (TC-549) |
| FR-144-AC-4 | The lost-update refinement whose counterexample is replayed with its recorded failure changed to `AbstractStepRejected{position: 3, …}` settles `inconclusive`, `Inconclusive(ReplayParity)`, never `refuted`; replayed with an `initial` index of 1 over its one-snapshot subject, it settles `inconclusive`, `Inconclusive(ReplayRefused)`. | Test (TC-549) |
| FR-144-AC-5 | Two `CasRefinesCounter` requests that differ only in the abstract subject's initial snapshots (`value` 0 and `value` 1) have different obligation identities; the second settles `refuted` with `InitialNotAbstract`. | Test (TC-549) |
| FR-144-AC-6 | FR-140-AC-5's incomplete `items` row settles `inconclusive`, `unsettled`, `Inconclusive(MappingUndetermined)` (wire cause `mapping-undetermined`), never `refuted`; FR-141-AC-7's undefined argument settles `refuted`, `decisive-counterexample`, cause `UndefinedEvaluation`, after FR-145 replay reproduces it; so does a reachable concrete contract guard with no value (FR-142-AC-9's `PeekPre`, `q(2 - self.value) >= 0`): the item settles `refuted`, `decisive-counterexample`, cause `UndefinedEvaluation`, and only after FR-145 replay reproduces the undefined contract at the same position and clause (ADR-018 UE-6, ADR-020 RE-5). | Test (TC-555) |
| FR-144-AC-7 | `CasRefinesCounter` with its `ensure` row removed settles `proved`, `closed-scope`, `Certified`, after FR-149 accepts the certificate; with its `ensure` row it settles `proved`, `Uncertified`; with the certificate's `Taken` for the `commitA` edge from `(0, 0, t, 0, f)` changed to `Stutter`, it settles `inconclusive`, `CertificateRejected`. | Test (TC-556) |
| FR-144-AC-8 | `filament_canonical::to_vec` of `CasRefinesCounter`'s record property form gives the bytes `{"refinement":{"liveness":true}}`, and with its `ensure` row removed `{"refinement":{"liveness":false}}`; `PropertyForm::Liveness < Refinement{liveness: false} < Refinement{liveness: true}`. | Test (TC-1167) |
| FR-144-AC-9 | A protocol refinement whose paired lasso satisfies all specification assumptions and violates a named implementation assumption settles `inconclusive`, `unsettled`, with `ProtocolAssumptionNotEstablished{reason: strengthened}` after FR-145's paired replay reproduces both paths and predicates; it is never settled `refuted` or `proved`. A mismatched replay settles `inconclusive`, `ReplayParity`, and a product limit settles `incomplete`. | Test (TC-553) |
| FR-144-AC-10 | A protocol refinement with an undecided source fairness enabledness predicate and no violating paired lasso settles `inconclusive`, `unsettled`, with `ProtocolAssumptionNotEstablished{reason: relation-undetermined}` after paired replay reproduces the typed locus and both finite prefixes. It is never `refuted` or `proved`; an altered replay settles `inconclusive`, `ReplayParity`, and a product limit remains `incomplete`. | Test (TC-553) |
| FR-144-AC-11 | Exploring Handover with `max_states` 1 stops at the second distinct product state. The item settles `incomplete` and reports the limit, its setting and the value 1. | Test |
| FR-144-AC-12 | Replaying a concrete protocol counterexample with a changed recorded failure position settles the item `inconclusive` with `replay-parity`. It retains the selected refinement target, fairness assumptions and both the recorded and recomputed failures. | Test |

## Dependencies

- ADR-020 §2 RS-9, §4 AX-5, §5 RE-1, RE-4, "Claim kinds", "Strength" and
  "Negotiation"; ADR-018 §1 V-1 to V-8 and §10 DL-3; ADR-013 O-09 and O-16;
  ADR-014 A-3.
- [FR-075](FR-075-compute-candidates-from-registered-backends.md),
  [FR-123](FR-123-check-fairness-and-interval-operators-of-infinite-trace-clauses.md),
  [FR-124](FR-124-declare-intended-terminal-states-and-derive-deadlock-freedom.md),
  [FR-127](FR-127-settle-a-model-check-verdict-as-a-terminal-record.md),
  [FR-142](FR-142-check-a-refinement-s-safety-half-on-the-explicit-state-product.md),
  [FR-143](FR-143-check-a-refinement-s-liveness-half-under-abstract-fairness.md),
  [FR-148](FR-148-decide-steps-against-an-abstract-protocol.md).
- filament-semantic-value FR-121: the shared `PropertyForm`, which must carry
  the `Refinement { liveness }` variant, its spelling and its order before
  FR-144-AC-8 can pass.

## References

- The FSpec half (claim kinds and the `mapping-undetermined` cause): FSpec FR-379 (Linear STD-133).
- The filament-semantic-value half (the `Refinement { liveness }` variant of
  FSV FR-121's `PropertyForm`): Linear STD-326.
