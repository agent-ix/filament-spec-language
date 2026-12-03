---
id: FR-162
title: "Offer reductions through TransitionSystem hooks and expand the reduced product"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-019
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-021
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-101
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-120
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-126
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-152
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-155
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-156
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-158
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-160
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-216
    type: depends_on
---
# FR-162: Offer reductions through TransitionSystem hooks and expand the reduced product

## Description

FR-101's `TransitionSystem` carries three optional hooks that a system
implements to offer a reduction: `canonical` for symmetry, `footprint` for
partial-order reduction and `holds_constraint` for a state constraint
(ADR-021 EI-4), and `offered_reductions` says which of them it implements.
`ModelSystem` implements all three. The model checker's product system
delegates each hook to its model component, so the property automaton is
never reduced. `model_check`, in `fsl-analyze`, SHALL expand the reduced product
in FR-101's breadth-first order, canonicalising each initial state and
successor, choosing ample sets, cutting at the constraint, and retaining
each edge with its permutation (EI-2, EI-3). FR-101's `explore` and `sample`
and FR-120's `explore_model` never call the hooks (RD-2).

## Use case

A verification operator's reduced run and unreduced run differ only in which
states are stored. Simulation of the same subject still reports a finding at
every reachable state (US-019).

## Inputs

- A `TransitionSystem` and the admitted reductions (FR-159).

## Outputs

The hooks `offered_reductions`, `canonical`, `footprint` and
`holds_constraint` are members of FR-101's `TransitionSystem`, which
`fsl-eval` owns; this FR states their behaviour and does not restate the
trait. `Footprint` is FR-155's, `OfferedReductions` FR-159's and
`ConstraintValue` FR-158's. `RetainedEdge` is owned by `model_check` in
`fsl-analyze` (ADR-018 LA-1).

```rust
pub struct RetainedEdge {
    pub source: ProductStateId,
    pub transition: TransitionIdentity,
    pub target: ProductStateId,       // canonical
    pub permutation: Permutation,     // identity without symmetry
}
```

## Behavior

- **Offering.** `offered_reductions` SHALL name exactly the hooks the system
  implements, and the pre-check settles a request selecting a reduction it
  does not offer V-8 (FR-159). When a hook the system offers returns `None`
  in a run, the engine SHALL settle an internal fault,
  `TerminalValue::Failed`. `ModelSystem` SHALL offer all three and return `Some` from each, through FR-152, FR-155
  and FR-158. `ProtocolSystem` (FR-215) SHALL offer `holds_constraint` and
  return `Some` from it, through FR-158. It SHALL offer `partial_order` and
  return `Some` from `footprint` for every protocol transition identity,
  through FR-216. The source-checker route SHALL construct this
  `ProtocolSystem` from the admitted source protocol, and the package-checker
  route SHALL construct it from the admitted checked package. When either
  route admits a protocol, that route SHALL use its `ProtocolSystem` in the
  protocol model-check pre-check and expansion path. When a protocol is
  admitted on either route, that route SHALL report
  `partial_order` as offered for the `ProtocolSystem`. When a protocol
  model-check request selects
  partial-order reduction, both routes SHALL apply the ample set computed
  from those footprints (FR-156), including enabled and disabled identities,
  and retain the edges needed by FR-160 settlement and counterexample
  concretisation. `ProtocolSystem` does not offer `symmetry`; selecting
  symmetry on either route SHALL settle V-8
  `unsupported-requested-capability`, naming `symmetry`, before expansion
  (FR-159). Offering partial-order reduction does not imply offering
  symmetry.
- **State-free footprint hook.** The `footprint` hook takes a transition
  identity and no state, and SHALL return `Some` for every transition
  identity of the system, enabled or disabled and whether or not the objects
  it names exist in any state (FR-155). `model_check` SHALL use it for the
  enabled and the disabled members of a candidate (FR-156).
- **Product delegation.** The product system SHALL answer
  `offered_reductions` with its model component's answer, and `canonical` by
  canonicalising its model component and keeping the automaton state,
  `footprint` with its model component's footprint, and `holds_constraint`
  with its model component's answer. The terminal stutter edge SHALL have an
  empty footprint and belong to no ample-set candidate.
- **Initial states.** `model_check` SHALL canonicalise each initial product
  state and coalesce by canonical key, in subject order. A constraint false
  at an initial state SHALL make it a boundary state.
- **Expansion.** `model_check` SHALL expand each product state in
  breadth-first order by computing the full enabled set and each enabled
  identity's successors, choosing `A(s)` (FR-156) or taking `E(s)`,
  canonicalising each successor through `A(s)` and keeping its permutation,
  applying C3 against the discovered set, marking each successor where the
  constraint is false as a boundary state, and retaining each edge as a
  `RetainedEdge`. `model_check` SHALL leave boundary states unexpanded
  (FR-158).
- **Combination.** With symmetry and partial-order reduction both admitted,
  `model_check` SHALL choose ample sets at the canonical state and judge C3
  on canonical product states.
- **Second phase.** FR-126's SCC phase and fairness filter, and FR-153's
  annotated quotient, SHALL run on the retained edges.
- **Limits.** `max_states` SHALL count stored product states, boundary
  states included; the frontier SHALL hold canonical state keys
  (ADR-014 TR-7). FR-126's limit map holds; `max_depth` is the search horizon, not a limit,
  and FR-160 settles a partial-order run that completes to it.
- **Simulation unchanged.** `explore`, `sample`, `explore_model` and
  `sample_model` SHALL NOT call `canonical`, `footprint` or
  `holds_constraint`.
- **Determinism.** The retained product SHALL be a function of the subject,
  the item, the reductions and the limits.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-162-AC-1 | `ModelSystem` offers all three reductions through `offered_reductions` and returns `Some` from all three hooks for ADR-021 §7.1's annotated subject. A test `TransitionSystem` whose `offered_reductions` is `NONE` settles a request selecting symmetry, one selecting partial-order reduction, and one selecting a constraint each V-8 in the pre-check. FR-120's `explore_model` over §7.1's annotated subject stores 27 states and records findings for each, as it does without the annotation. | Test (TC-587) |
| FR-162-AC-2 | The product system's `canonical` keeps the automaton state and canonicalises only the model state; its `footprint` for a model transition equals `ModelSystem::footprint`; the terminal stutter edge of FR-126-AC-3's subject has an empty footprint. Under symmetry every retained edge's target is canonical and `permutation` maps the concrete successor to it; without symmetry every `permutation` is the identity. | Test (TC-587) |
| FR-162-AC-3 | Combination: ADR-021 §7.2's subject with `counters` annotated `symmetric`, `[[a, b, c]]` and partial-order reduction, instance `x = a` (group `{id, (b c)}`): the run stores 7 model states, `(0,0,0)`, `(0,0,1)`, `(0,1,1)`, `(0,1,2)`, `(0,2,2)`, `(1,2,2)` and `(2,2,2)`, and returns `Holds`, settling `Proved{Reduced{[Symmetry{…}, PartialOrder{BreadthFirstRevisit}]}, Uncertified}`. | Test (TC-587) |
| FR-162-AC-4 | `max_states` 5 over ADR-021 §7.3's constrained run stops `Stopped(ResourceExhausted, MaxStates)` with boundary states counted toward the 5. Two runs of AC-3 retain equal edge lists. | Test (TC-587) |
| FR-162-AC-5 | `ModelSystem`'s `footprint` hook is called with no state: for `bump(d)` of FR-155-AC-7, whose `d` no state holds, and for `bump(a)`, whose precondition is false at some state, it returns `Some` with the footprints FR-155 derives; the product system's `footprint` for the same transitions equals the model's. | Test (TC-1075) |
| FR-162-AC-6 | On the source-checker route, the independent-attempt fixture of TC-3303 with claim `always holds(a.v <= 1)` and partial-order reduction stores fewer states than its unreduced run and settles `Proved{Reduced{[PartialOrder{BreadthFirstRevisit}]}, Uncertified}` (`Holds`). The hand-derived verdict is `Holds`: branch A increments `a.v` once from 0 to 1; the claim does not read `b.v`. | Test (TC-3303) |
| FR-162-AC-7 | On the package-checker route, the checked package for the same independent-attempt fixture of TC-3303 stores fewer states under partial-order reduction than unreduced and settles the same hand-derived `Holds` result and proof basis as the source-checker route. | Test (TC-3303) |
| FR-162-AC-8 | For the disabled-step fixture of TC-3303, at the initial state enabled `attempt(A)` writes exactly `{(a, v)}`, enabled `attempt(B)` writes exactly `{(b, v)}`, and disabled `attempt(C)` has enabling footprint exactly `{(a, v), ctl(C)}`; `attempt(A)` affects that enabling footprint and `attempt(B)` does not. Per FR-156, the candidate seeded by `attempt(B)` is `{attempt(B)}` and the candidate seeded by `attempt(A)` is `{attempt(A), attempt(C)}`. With the claim reading `a.v`, only `attempt(A)` is visible; when all candidate successors are fresh, the selected ample set is `{attempt(B)}` by the minimum-size rule, and the disabled candidate does not invalidate it. | Test (TC-3303) |
| FR-162-AC-9 | On both source and package routes, the violating fixture of TC-3303 with partial-order reduction settles `refuted`, `decisive-counterexample`, for the hand-derived false claim `always holds(a.v = 0)`. The concrete prefix is exactly `[fork(Both), attempt(B), attempt(A)]` in that order: `attempt(B)` leaves `a.v = 0`, then `attempt(A)` reaches `a.v = 1`; the prefix replays successfully from the initial state. | Test (TC-3303) |
| FR-162-AC-10 | On both source and package routes, selecting symmetry for the protocol fixture of TC-3303 settles V-8 `unsupported-requested-capability`, naming `symmetry`, with zero product states expanded. | Test (TC-3303) |
| FR-162-AC-11 | On both routes, selecting partial-order reduction for the fixture of TC-3303 whose PT-2 preservation row is false settles `ReductionNotPreserving` before any product state is expanded. | Test (TC-3303) |

## Dependencies

- ADR-021 RD-2, EI-2 to EI-5, §2 "Combining reductions"; ADR-014 TR-7.
- [FR-101](FR-101-explore-finite-models-with-canonical-order-and-the-fspec-sampler.md)
  (the trait and engine), [FR-120](FR-120-simulate-a-checked-package-s-state-family.md)
  (`ModelSystem`, `explore_model`), [FR-126](FR-126-check-a-temporal-clause-over-every-behaviour-of-a-model.md)
  (the product and its phases), [FR-152](FR-152-canonicalise-a-model-state-by-sorting-its-symmetry-classes.md),
  [FR-155](FR-155-derive-and-enforce-read-and-write-footprints.md),
  [FR-156](FR-156-expand-ample-sets-with-the-breadth-first-proviso.md),
  [FR-158](FR-158-cut-the-search-with-a-state-constraint.md),
  [FR-160](FR-160-settle-reduced-verdicts-and-reduction-causes.md)
  (settlement and replay), and
  [FR-216](FR-216-give-every-protocol-step-a-static-footprint.md)
  (protocol footprints and independence).
- [FR-160](FR-160-settle-reduced-verdicts-and-reduction-causes.md) requires
  reduced verdict settlement and replay; [FR-216](FR-216-give-every-protocol-step-a-static-footprint.md)
  defines the checked protocol footprints consumed by FR-156.
- FSpec owns reduced exhaustive exploration as normative semantics (ADR-021
  QS-2).

## References

- FSpec half: FSpec FR-383 (Linear STD-134; ADR-021 §9 QS-2). Owning ticket: Linear
  QSL-368.
