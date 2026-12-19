---
id: FR-072
title: "Implement the typed replay result and record carrier"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-010
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-013
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-071
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-145
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-148
    type: references
---
# FR-072: Implement the typed replay result and record carrier

## Description

FSL SHALL implement a typed replay result, defined in the layer-6 `replay`
module and part of its public API (ADR-013 O-27), as one per-item result
whose `arm` member is a sum of distinct, independently-typed arm results —
a `Witness`-arm result, an `Input`-arm result, an observed-temporal
result, and a `ProtocolAssumption` result. The `Witness` and `Input` results each carry their own settlement,
the O-16 category, evaluated value, decisive FSpec FR-351 record, resolved
  nested regions (ADR-013 O-12), and any common stop record. The observed-temporal
result carries its own settlement, O-16 category, decoded trace position,
  typed evaluated temporal value, resolved regions and any common stop record.

Parity is agreement between the proved and replayed verdicts, each verdict
taken from the FSpec outcome-to-verdict map fixed per O-16 category
(ADR-013 QC-8). A disagreement SHALL settle `inconclusive` with a typed
cause, never repaired: the result type exposes no public constructor,
setter, or conversion that can turn a disagreement into an agreement
result. Agreement on an `Input`-sourced packet SHALL settle
`reproduced-without-witness`, distinct from `reproduced-with-evaluated-witness`
on the `Witness` arm and never counted as backend evidence.

This requirement defines the result type and safe settlement constructors.
FR-331 performs the observed-temporal evaluation and parity comparison, then
uses the observed-temporal constructor defined here. The function, frame and
state-clause constructors continue to carry the native outcomes produced by
their replay executors. This requirement defines no new witness or replay
type for consumers such as #217's function-application exemplar.

## Inputs

- A native execution outcome (kernel `Outcome`, ADR-013 O-16) for the
  replayed item, or an observed temporal evaluation and its decoded
  `trace_position` (FR-331).
- The originating `ReplaySource` arm (`Witness`, `Input` or
  `ProtocolAssumption`) and, for the
  `Witness` arm, the FSpec FR-351 separating-witness record decoded from it.
- For the observed-temporal arm, the shared `WitnessEnvelope` and observed
  `TemporalCounterexample` payload, the decoded packet position, and the
  typed temporal outcome at that position (FR-331).
- For the `ProtocolAssumption` arm, FR-148's typed
  `ProtocolAssumptionNotEstablished` outcome and its FR-145 replay result.
- A common stop record when evaluation reaches a caller bound.

## Outputs

- A typed replay result carrying the O-16 category, arm-specific settlement,
  nested FSpec FR-351 witness record where decisive, resolved regions and
  stop record; the observed-temporal arm additionally carries its decoded trace
  position and typed evaluated temporal value. The `ProtocolAssumption` arm
  carries the typed reason, exact assumption identities, paired paths when
  present, and its replay settlement.

## Behavior

- The result's `arm` member SHALL be a sum of `Witness`, `Input`, observed-
  temporal and `ProtocolAssumption` results, and a hybrid result for a
  replay target that names a hybrid claim, which settles by FR-450 and is
  written as FSpec FR-323's `hybrid` row (FR-750); each arm SHALL carry its own `settlement`, and
  no shared, arm-agnostic Boolean or flag SHALL represent agreement across
  the arms.
- Agreement on the `Witness` arm SHALL settle `reproduced-with-evaluated-witness`.
- Agreement on the `Input` arm SHALL settle `reproduced-without-witness`,
  never reported or convertible into backend evidence. AD-016's
  Replay-ownership table gives the CG parity comparator's sealed
  backend-evidence-verdict type — constructible only from an agreeing
  `Witness`-arm result, with no public field and no `Deserialize`,
  `Default`, `From` or `TryFrom` — as the type that actually enforces this
  in CG; that sealed type belongs to CG, not this requirement. This
  requirement's own obligation is narrower and is what CG's comparator
  depends on: the `Witness`-arm and `Input`-arm result types SHALL be
  distinct types with no `From`, `TryFrom`, `Into` or blanket conversion
  between them in either direction, so that no call site typed to accept a
  `Witness`-arm result can be satisfied by an `Input`-arm result.
- The observed-temporal result SHALL carry the packet's decoded
  `trace_position` separately from its typed evaluated value. An undefined
  evaluation is a completed temporal value and SHALL retain its actual
  position, source locus and catalogued cause. It SHALL settle
  `reproduced-with-evaluated-witness` only when FR-331 has established that
  the observed value agrees with the packet's formula or undefined-evaluation
  claim at the packet's position; otherwise its constructor SHALL settle
  `inconclusive` with `InconclusiveCause::ReplayParity`. This arm SHALL
  remain a distinct result type from both `Witness` and `Input` arms.
- The observed temporal value SHALL use a closed typed representation of the
  existing temporal outcome. `Holds` maps to O-16 success; `Violated` and
  `Undefined` map to O-16 violation; `Pending` maps to the category pending;
  `InsufficientData` maps to O-16 undefined; and incomplete outcomes retain
  their category and typed stopped outcome assigned by FR-327, FR-328 and
  FR-329. The result SHALL preserve the undefined value's own position,
  source locus and catalogued cause; it SHALL NOT encode these as a rendered
  diagnostic string. Its FSpec FR-323 `results` row SHALL use
  the closed member set FSpec FR-323 "Replay result rows" gives the `observed-temporal` arm.
- A `ProtocolAssumption` result SHALL carry
  `ProtocolAssumptionNotEstablished{reason, identities, witness}` and SHALL
  have O-16 category `inconclusive`. Its arm settlement SHALL be
  `reproduced-with-evaluated-witness` only when FR-145 reproduces the exact
  typed outcome. For `relation-undetermined`, the result carries the paired
  finite prefixes and typed `ContractUndetermined` locus, with no lasso. This
  arm remains a distinct type and cannot convert to a `Witness`-arm result,
  backend-evidence verdict, or `RefinementFailure`.
- A disagreement between the proved and replayed verdicts (each taken from
  the fixed O-16-category-to-verdict map) SHALL settle `inconclusive` with a
  typed cause, with no public API path on the result type that constructs
  an agreement result from disagreeing verdicts.
- A refinement replay that completes with a different failure SHALL settle
  `inconclusive` with `Failure{expected, recomputed}`. The recorded and
  recomputed failures each carry their own undefined evaluation exactly
  for `undefined` and `undefined-contract`. The closed failure kinds,
  canonical counts, member sets and comparison follow FSpec FR-323
  "Refinement failure disagreement". A mapping locus carries `kind`
  `mapping`, the mapping `row` and an `object` (null or its `population`
  declaration and `key`). A contract locus carries `kind` `contract` and
  the `clause` name. Each `where.position` must equal its failure's
  `position`. A failure pair carries no verdicts.
- A function, frame or state-clause arm result's evaluated value, and a
  `Witness`-arm result's FSpec FR-351 record with it, SHALL be absent when
  the replay completed no value (a `refused`, `incomplete` or `undefined`
  S6a outcome, or a family result).
  A result with no value SHALL settle `inconclusive` with a `NoValue`
  cause whatever the two verdicts are; a result with a value settles
  `inconclusive` with a `Verdicts` cause when the verdicts differ. The
  evaluated value is the kernel `Value`, compared under ADR-013 O-13
  semantic equality (ADR-031 SW-5, SW-7). **Amended** (FR-128): on the
  `ModelTrace` arm, an undefined evaluation reproduced at the
  counterexample's `where` is a completed value,
  `ModelTraceValue::Undefined`, not the no-value case.
- A construct → serialize → read round trip of a decisive `Witness`-arm
  result SHALL preserve the nested FSpec FR-351 record's deciding quantifier,
  deciding element, index, value path and trace position exactly (ADR-031
  SW-5).
- A comparison of two results for agreement SHALL read only the typed
  FSpec FR-351 fields, never a transcript's rendered text or a diagnostic message
  string.
- #217's function-application exemplar SHALL construct and compare a
  replay result using the result type together with FR-070's witness
  envelope and FR-071's request type, with no new witness or replay type
  defined in #217's own scope.
- The reader SHALL refuse a result whose encoded size exceeds the
  configured reader bound, and SHALL NOT return a truncated or
  partially-populated result in that case.

## Constraints

| ID | Constraint | Type | Validation |
|----|------------|------|------------|
| FR-072-CON-1 | The wire this result type's serializer targets is FSpec FR-323's result envelope (ADR-013 O-27, OQ-2), FSpec's own contract; this requirement's Rust type refuses any `contract_version` other than FR-323's. | Design | Inspection |

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-072-AC-1 | Given a `Witness`-arm agreement and an `Input`-arm agreement, each settles its own distinct value (`reproduced-with-evaluated-witness` and `reproduced-without-witness` respectively); the `Witness`-arm and `Input`-arm result types are distinct with no `From`, `TryFrom`, `Into` or blanket conversion between them, so no `Input`-arm result can satisfy a call site typed for a `Witness`-arm result (the only input CG's sealed backend-evidence-verdict type, AD-016, admits). | Test (TC-189) |
| FR-072-AC-2 | Given a proved verdict and a replayed verdict for the same item that differ under the fixed O-16-category-to-verdict map, the result settles `inconclusive` with a typed cause, and no public constructor, setter or `From`/`TryFrom` conversion on the result type can produce an agreement result from those disagreeing verdicts. | Test (TC-190) |
| FR-072-AC-3 | A positive `Witness`-arm result's construct → serialize → read round trip preserves the nested FSpec FR-351 record's deciding quantifier, deciding element, index, value path and trace position exactly, and a subsequent equality/agreement comparison between two results reads only those typed fields, never a rendered transcript or message string. | Test (TC-191) |
| FR-072-AC-4 | #217's function-application exemplar constructs and compares a replay result using only this type together with FR-070's witness envelope and FR-071's request type, with no new witness or replay type defined in #217's repository scope. | Test (TC-192) |
| FR-072-AC-5 | A result whose encoded size exceeds the configured reader bound refuses, and no truncated or partially-populated result is returned. | Test (TC-191) |
| FR-072-AC-6 | The observed-temporal result constructor preserves the decoded packet position and typed temporal outcome; FR-331's undefined evaluation at the same position, source locus and cause settles `reproduced-with-evaluated-witness`, while one at another position settles `inconclusive` with `ReplayParity`. `Holds`, `Violated`, `Undefined`, `InsufficientData`, `Pending` and incomplete values retain the O-16 category and typed fields assigned by FR-327/328/329, with FSpec FR-323's closed `observed_temporal` encoding. | Test (TC-847) |
| FR-072-AC-7 | A `ProtocolAssumption` replay whose strengthening witness or no-lasso `relation-undetermined` prefixes and `ContractUndetermined` locus reproduce returns the distinct arm result with arm settlement `reproduced-with-evaluated-witness` and O-16 category `inconclusive`; a changed identity, prefix, reason or locus returns `inconclusive` with `ReplayParity`. Neither result is convertible to a `Witness`-arm or backend-evidence result. | Test (TC-553) |
| FR-072-AC-8 | The failure codec round-trips a lasso pair and two rejections of the same step with different causes. It refuses equal failures, extra or missing members, unknown kinds, members of another kind, verdicts on a failure pair and noncanonical or overflowing counts. | Test |

## Dependencies

- **Upstream**: [FR-070](FR-070-implement-typed-counterexample-witness-envelope.md),
  [FR-071](FR-071-implement-typed-replay-request.md); ADR-013 O-27, O-16
  (category-to-verdict map); FSpec
  [FSpec FR-351](https://github.com/agent-ix/filament-specification/blob/main/spec/objects/protocol/FR-351-separating-witness-record.md)
  (separating-witness record, the normative record shape this result type
  carries) and FR-323 (the result envelope FR-072-CON-1 targets). FSpec AD-016's Replay-ownership table
  (`spec/assurance/AD-016-semantic-family-extension-path.md`) assigns the
  "Replay result" row to FSL (#231, this requirement) and the separate
  "Backend-evidence verdict" row to the CG parity comparator; this
  requirement builds only the former and defines no backend-evidence
  verdict type itself.
- **Shared types**: #213 (ARCH-20) owns the O-16 category-to-verdict map's
  kernel `Outcome` type and the ADR-013 O-12 resolved-region type this
  result's nested fields reuse; this requirement adds no parallel type for
  either.
- **Downstream**: [#217](https://github.com/agent-ix/filament-spec-language/issues/217)'s
  function-application exemplar; [#186](https://github.com/agent-ix/filament-spec-language/issues/186)'s
  state-specific payload; the CG
  parity comparator, which builds the sealed backend-evidence-verdict type
  (AD-016) from this requirement's `Witness`-arm result.
