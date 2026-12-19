---
id: FR-336
title: "Make a model subject finite by its universes, apart from proof bounds"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-033
    type: implements
  - target: ix://agent-ix/filament-spec-language/US-015
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/ADR-013
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-014
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-016
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-018
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-097
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-120
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-125
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-126
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-333
    type: depends_on
---
# FR-336: Make a model subject finite by its universes, apart from proof bounds

## Description

A temporal item over a model subject (FR-125) SHALL become finite only
through the subject's universes and the model's own declared domains (ADR-018 §1 Scope, EN-1
pre-check; ADR-016 §2, EX-1). A universe is part of the subject and of the
item's obligation identity, and a verdict holds for exactly that subject.
The item's requirement record is computed from checked types alone, so an
unbounded declaration keeps an `Unbounded` record whatever universe a
request supplies (ADR-014 §4).

## Use case

An author models accounts with `Population<Account>` and no maximum, and
checks a liveness claim over two accounts, then over three. Each run tells
them which universe its verdict is about. When they forget a universe, or
an operation takes an unranged `Integer`, the checker says which root needs
a bound and how to give one, instead of picking one.

## Inputs

- A model subject (FR-125): the checked package, initial states, universes
  and `ProofBound`s.
- A temporal item over it (FR-123, FR-124) and its requirement record.

## Outputs

- `ModelCheckRefusal::RequiresBound` naming each unbounded root, or an
  explored run (FR-126).
- The item's obligation identity, binding the subject.
- The subject's identity projection, `SubjectIdentity`:

```rust
pub struct SubjectIdentity { /* private members */ } // Clone, Debug, Eq, Hash

impl SubjectIdentity {
    pub fn of(subject: &ModelSubject<'_>) -> Self;
}
```

## Behavior

- The requirement record of a temporal clause over a population with no
  declared maximum SHALL be `Unbounded` with that population's domain
  (FR-097), independent of the universes any request supplies. A population
  contributes when its member type is equal to, a subtype of, or a supertype
  of the clause's `over` type; a population whose member type is unrelated by
  subtyping contributes no domain. Each contributing population appears once
  in ascending declaration-key order.
- When a run starts, EN-1 SHALL classify every root of the subject (FR-120
  `domains()` under the subject's universes) before any expansion: a
  population root with a universe is finite with the universe's length, one
  with no universe is unbounded, and a parameter, result or field root is
  finite exactly when its declared type is.
- When any root is unbounded, EN-1 SHALL return
  `ModelCheckRefusal::RequiresBound` naming each unbounded root's
  `WireNodeId`, before exploring any state. The caller answers a population
  root with a universe and any other root by changing the model, for
  example with a `bounded_domain`.
- A `ProofBound` in the subject SHALL NOT make an EN-1 root finite. It
  qualifies the item through its obligation identity (ADR-014 B-4) and is
  read by a bounded-mode backend reached by negotiation.
- The request writer SHALL keep a universe apart from every `ProofBound`:
  a universe changes neither the item's proof bounds nor its requirement
  record.
- The item's obligation identity SHALL bind the subject, its universes
  included (ADR-013 O-09), so a verdict over one universe joins only its own
  request and is no verdict over another universe or over the unbounded
  declaration.
- The subject enters the obligation identity as its identity projection, not
  as the whole subject: the initial states, each
  population's universe, the identities of the domain packages the checked
  package's model selections name, and the proof bounds. The order of the
  initial states SHALL NOT change the identity. A universe's key list is
  part of the identity with its order, so two subjects that differ only in
  that order have different identities (FSpec FR-475-AC-3, FR-169). The
  expansion limits, caller value, storage, search and deadline bounds, the
  observation and normalization limits and the snapshot provision decide
  whether a run finishes, not what a
  finished run holds, so they are no part of it.
- The identity projection's type SHALL be `SubjectIdentity`, defined in the
  `fsl-replay` facade crate at `fsl_replay::SubjectIdentity`, so that the
  EN-1 request path in `fsl-analyze` and a caller that depends only on
  `fsl-replay`, CG included (FR-059), name the one type.
- The `fsl-analyze` crate SHALL use `SubjectIdentity` from `fsl-replay`,
  with no definition or re-export of its own at another path.
- The `SubjectIdentity` type SHALL compare member by member, with a hash
  that agrees with that equality, does not depend on the order of the initial
  states or of the proof bounds, and keeps each universe's key order.
- `SubjectIdentity::of` is infallible. The package enters the identity only
  through the clause's node key, which carries its package.
- The EN-1 request path SHALL write a clause's item from the clause and the
  model subject: the item's requirement record is the clause's own record in
  the subject's checked package, and its obligation identity is the subject's
  identity projection with the clause's occurrence. A clause the subject's
  package has no record for is refused, not written.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-336-AC-1 | Over ADR-018 §6's ConfigVersion example with `config_history` declared with no maximum, the clause `ReachesTwo` has record (`temporal-satisfaction`, `Unbounded`) with the population's domain both when the request supplies universe `{a, b}` and when it supplies `{a, b, c}`. | Test (TC-846) |
| FR-336-AC-2 | The same subject with no universe for `config_history` returns `RequiresBound` naming the population root and explores no state; with `{a, b}` it explores and returns FR-126-AC-1's outcome. | Test (TC-846) |
| FR-336-AC-3 | A `Counter` variant whose operation `step(n: Integer)` takes an unranged parameter returns `RequiresBound` naming that parameter root, both with no `ProofBound` and with a `ProofBound{IntegerRange{0, 3}}` on the clause's domain; with `n: Int[0, 3]` declared in the model it explores. | Test (TC-846) |
| FR-336-AC-4 | `ReachesTwo` under `fair weak each` over universe `{a, b}` and over `{a, b, c}` gives two obligation identities that differ only in the subject's universe, and each `proved` result joins only its own request index. | Test (TC-846) |
| FR-336-AC-5 | A subject that differs from another only in a proof bound or only in an initial state has a different identity, and the two get two request indices; a provision carrying a package the model does not select leaves the identity unchanged; a clause the subject's package has no requirement record for is refused and no item is written. | Test (TC-846) |
| FR-336-AC-6 | `fsl_replay::SubjectIdentity::of` over FR-336-AC-4's subject gives the identity `fsl-analyze`'s request path writes into the item, and the same subject with its initial states and its proof bounds each listed in reverse order gives an equal identity with an equal hash, while the same subject with its universe's keys listed in reverse order gives a different identity. | Test (TC-1190) |
| FR-336-AC-7 | For a temporal clause over `ConfigVersion`, an unbounded `config_history` whose member type is `ConfigVersion` and an unbounded `recent_history` whose member type is a proper subtype of `ConfigVersion` each appear exactly once in the record's `Unbounded` population domains, in declaration-key order, regardless of the subject universes; an unbounded population whose member type is unrelated by subtyping appears nowhere in that record. | Test (TC-846) |

## Dependencies

- [FR-315](FR-315-encode-the-smt-lib-transition-relation.md) "Product
  identity" (the HP-2 product identity that holds one `SubjectIdentity` per
  alias).
- ADR-018 §1 (Scope), §2 SM-2, §3 (EN-1 pre-check, amended in place with the
  proof-bound rule); ADR-016 §2 and EX-1; ADR-014 §1 B-4, §4, §8; ADR-013
  O-09.
- [FR-120](FR-120-simulate-a-checked-package-s-state-family.md) ("Bounds"),
  [FR-125](FR-125-read-a-model-subject-s-behaviours-as-temporal-traces.md),
  [FR-126](FR-126-check-a-temporal-clause-over-every-behaviour-of-a-model.md)
  (pre-check), [FR-097](FR-097-classify-claim-extent-and-write-bounded-requests.md),
  [FR-333](FR-333-read-an-optional-collection-bound-and-population-maximum.md).
- FSpec FR-153-AC-9 (a population with no declared maximum is unbounded).

## References

- Linear QSL-385 (spec ticket); QSL-42 (implementation).
- FSpec FR-361 (the model subject) and FR-368 (its place in negotiation and
  the obligation identity): Linear STD-131 (QS-1, QS-9).
