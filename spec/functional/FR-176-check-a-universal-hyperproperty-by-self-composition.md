---
id: FR-176
title: "Check a universal hyperproperty by self-composition (EN-1)"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-021
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-018
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-023
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-101
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-120
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-125
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-126
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-173
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-175
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-184
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-621
    type: depends_on
---
# FR-176: Check a universal hyperproperty by self-composition (EN-1)

## Description

FSL's layer-A `fsl-analyze` engine EN-1 (ADR-029 CB-3) SHALL decide an HP-2 item by exploring a
`HyperProduct` (ADR-023 HC-1): the tuple of component model states, one per
universal variable, with the state of the generalized Büchi automaton for
the negated body, stepping only on joint steps where `μ_U` holds. It reuses
FR-126's first phase, SCC phase, fairness filter and lasso, with every
fairness constraint scoped to its own component (ADR-023 HC-4). It runs at
S6c over E10. The engine also performs the pre-check shared by every hyper
form (ADR-023 HC-8) and detects a vacuous match (ADR-023 HM-7).

## Use case

A verification operator requests noninterference over a vault model. The
engine builds the pair product of the model with itself, steps both copies
only on equal inputs, and either proves the clause over every matched pair
of fair behaviours or returns the canonical pair of lassos on which the
public outputs differ.

## Inputs

- A `ModelCheckRequest` (FR-126) whose item is an HP-2 clause (FR-173), with
  one model subject per alias and `ModelCheckLimits` (FR-184).

## Outputs

- FR-126's `ModelCheckOutcome`, with `Violated` carrying a
  `HyperCounterexample` of kind `Lockstep` (FR-183), and with
  `Undecided(MatchUndetermined)` and `Undecided(VacuousMatch)` added
  (FR-182).

## Behavior

### Pre-check (every hyper form)

- Before building any product, the engine SHALL classify every root of
  every subject as FR-126's pre-check does, and explore each subject's
  reachable graph once under the request's limits. A subject that alone
  reaches a limit SHALL stop the item V-7 before the product is built,
  naming the limit.

### Product

- The product's state, key, initial states and successor function SHALL be
  `fsl-eval`'s `HyperProduct` `TransitionSystem`, which the engine explores
  and the core certificate checker (FR-163) expands with the same code
  (ADR-018 LA-2).
- The product state SHALL be the tuple of component states in quantifier
  order with an automaton state, keyed by the component FR-101 state keys
  in quantifier order and the automaton state index.
- The initial states SHALL be every tuple of initial states, each component
  from its own subject's initial list, with the automaton reading joint
  position 0. The same subject twice SHALL give every ordered pair, a
  state's pair with itself included.
- The successors SHALL be every tuple of component steps, each an FR-120
  transition enabled at its component or the stutter step at a terminal
  component, on which `μ_U` holds, each with every joint post-state and
  automaton successor. A joint step's identity is the tuple of component
  identities.
- `μ_U` SHALL be evaluated through the one clause evaluator (FR-107) over
  the joint step's labels. If it evaluates `Undefined` at a reachable
  joint step, then the engine SHALL return `Violated` with FSpec FR-400's
  `Undefined` counterexample ending at that joint step, one path per trace
  variable (ADR-023 HV-8). If it evaluates refused or incomplete there, then the engine SHALL
  return `Undecided(MatchUndetermined)`.
- The engine SHALL read the body's letter at a joint position when it
  creates the product state for it (ADR-018 UE-4), and a product state
  whose letter is undefined SHALL end the first phase there with no
  expansion. Otherwise it SHALL expand the state, reading each component's
  contract conjunctions through FR-120's expansion, components in
  quantifier order, and then `μ_U` over each joint step. At one joint
  position of one tuple of paths the undefined evaluation the engine
  reports is therefore the first in this order: `μ_U` over the joint step
  that enters the position, the letter there, then the contract
  conjunctions there, component by component, each component's in the
  order its expansion records them. FR-183 replays in the same order.

### Phases

- The engine SHALL explore the product with FR-101's canonical
  breadth-first engine, retaining every edge, and then run FR-126's SCC
  phase for every body: for a safety body the automaton's rejecting monitor
  state is an accepting sink with a self-loop, so a violation is a fair
  accepting cycle through it.
- The fairness filter SHALL read a constraint of variable `k` as enabled and
  taken on component `k` of the joint state and joint step, and is
  otherwise FR-126's.
- A passing candidate SHALL return `Violated` with the canonical lasso split
  into its components (FR-126's canonical stem and loop over the product).
- No passing candidate SHALL return `Holds{Exhaustive}`, or
  `Holds{Reduced{…}}` under FR-174.

### Vacuity

- When `μ_U` is non-empty and no tuple of fair universal behaviours matches
  it at every joint step, the engine SHALL return `Undecided(VacuousMatch)`
  and never `Holds` (ADR-023 HM-7): the explored product has no fair cycle
  under the scoped fairness filter, the stutter loop at terminal components
  included. From EN-1, `VacuousMatch` means that no matched fair tuple
  exists; FR-182 states the cause's full meaning, which also covers an EN-3
  proof that came with no accepted match witness.

### Instances

- The engine SHALL select the item's outcome over the clause's instances as
  FR-177 "Instances" states: the first refuted instance in FR-125's canonical
  order, which no finding of a later instance replaces at any depth, and which
  an earlier instance that is undecided, bounded or stopped does not hide.

### Limits

- `max_states` SHALL count product states, `max_transitions` joint steps
  and `max_automaton_states` automaton states (FR-184).

## Shared runtime

The complete product key SHALL retain the ordered trace tuple, alias
partition, per-trace property state, and joint automaton state. A lasso witness
SHALL retain each trace's own state and edge sequence projected at the shared
joint loop entry. A shorter component cycle may repeat within the joint lasso;
all trace paths retain the same joint step count and split at that shared
entry.

A universal self-composition SHALL key ordered model-row tuples, aliases, per-trace property states, the complete joint automaton state, bindings and residuals together. Reversing distinct copy positions changes identity unless an admitted symmetry proves equivalence. Hashes may select equality candidates but SHALL NOT decide product membership. The shared C5 control `qsl5087_shared_position_identity_keeps_ordered_hyper_remainder` verifies that changing any one of these components changes the complete position identity. See [FR-1097-AC-11](./FR-1097-define-exact-product-row-visitors-and-lifetimes.md).

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-176-AC-1 | ADR-023 §8.1, no reduction: the leaky product has 10 reachable states and two accepting SCCs, and returns `Violated` with a `Lockstep` counterexample of the §8.1 table's shape, `a` from `(0, 0)`, `b` from `(1, 0)`, joint steps `(step(0), step(0))`, loop entry 1. The secure product has 8 states and returns `Holds{Exhaustive}`. | Test (TC-601) |
| FR-176-AC-2 | `NonInterference` with its `match` block removed returns `Violated` over the secure model. `match { a.step.op = V::Vault::step and b.step.op = stutter }` over the vault, which has no terminal state, returns `Undecided(VacuousMatch)`. | Test (TC-601) |
| FR-176-AC-3 | The secure vault with an added `reset` operation (no precondition, postcondition `self.l = 0`, frame `[l]`) and the one-variable clause `forall trace a of V { always eventually holds(v.l @ a = 0) }`: under `fair { weak V::Vault::reset }` on `a` it returns `Holds`, and with the empty fairness set `Violated` with a loop of `step(1)` steps. In a two-variable clause over a subject where `a` can reach a terminal state, `μ` `a.step.op = b.step.op` pairs `a`'s stutter step only with `b`'s stutter step. | Test (TC-601) |
| FR-176-AC-4 | A subject that alone exceeds `max_states` stops the item `Stopped(ResourceExhausted, MaxStates)` before the product is built. `NonInterference` over the secure vault with the added `match` conjunct `(if present(a.step.Vault::step.i) then q(value(a.step.Vault::step.i)) else 0) = 0`, where `function q using v(x: Integer): Integer pure { 1 mod x }` is checked under `CheckMode::Kernel` and the Linked clause calls it (FR-495-AC-3, FR-952), so the conjunct has no value on a joint step whose `a` step is `step(0)`, returns `Violated` with an `Undefined` counterexample ending at the first such joint step in canonical order, with a path for `a` and for `b` and cause `division-by-zero`. Running AC-1's leaky request twice gives byte-equal counterexamples. | Test (TC-601) |
| FR-176-AC-5 | Over ADR-023 §8's secure vault with the added `pre G using v on V::Vault::step { q(1 - self.h) = 0 }`, which has no value from a state with `h` 1, and `NonInterference` with the body `always holds(q(1 - v.h @ a) = q(1 - v.h @ b))`, `q` being AC-4's Kernel-checked function, whose letter has no value at a joint state with either `h` 1: the item returns `Violated` with an `Undefined` counterexample at `trace_position` 0 at the initial tuple `a = (0, 0)`, `b = (1, 0)`, the first with an `h` 1 in canonical order, whose locus is the body atom, naming `a` and `b`, with cause `division-by-zero`, not `G`. FR-183 replays it to `reproduced-with-evaluated-witness`. With the body `always holds(v.l @ a = v.l @ b)`, whose letter is defined there, the counterexample at `trace_position` 0 at the same tuple names `G` with `b`'s `step` transition, and `b` only. | Test (TC-601) |
| FR-176-AC-6 | Instances of a universal clause. `pets` declares `Thing`, which has the subtype `Lamp`; its universe is `[l, m]`; the model has no operation; the one initial state holds a `Lamp` under `l`. `forall trace a of M forall trace b of M { always holds(present(lookup<M::Thing>(M::pets, v) absent empty) @ a) }` with `v: M::Thing` has the one instance `l` (FR-125): `check_hyper` returns `Holds` with a certificate for `l` and none for `m`, and the source `native-analyze/1` item settles `proved`, exit 0. | Test (TC-3219) |
| FR-176-AC-7 | The universal package route. A `package` request over the handoff directory of AC-6's unit settles an item record equal to the source route's: `proved`, exit 0, certificate accepted, for the instance `l` and none for `m`. Over FR-125-AC-19's subject, `forall trace x of M forall trace y of M { always holds(present(lookup<M::Thing>(M::P1, v) absent empty) @ x) }` settles on both routes `refuted` at the instance `a`, with a counterexample that replays and no instance binding naming `u`. FR-172-AC-11's parameter type, in a two-universal clause, settles `inconclusive`, `no-instance`, on both routes. | Test (TC-3219) |
| FR-176-AC-8 | The first refuted instance in order decides. `Counter`'s `value` is `Int[0, 5]`; `inc` raises its receiver's value by 1 and is enabled below 3; `idle` changes nothing and is always enabled; the universe is `[p, q]`, with one initial state; the clause is `forall trace a of M` with `v: M::Counter` and no fairness set. With `p` at 0 and `q` at 2, `always holds((v.value <= 1) @ a)` returns `Violated` for the instance `p`, on a trace on which `p` reaches 2, although `q` is violated at position 0, and the item settles `refuted`. With `p` at 0 and `q` at 4, `always holds((v.value <= 3) @ a)` with `max_depth` 1, where `p` is bounded by the search horizon, returns `Violated` for the instance `q` and settles `refuted`, never `inconclusive`. | Test (TC-3219) |
| FR-176-AC-9 | In a fair joint SCC where one trace component has a two-edge cycle and another a one-edge self-loop, the joint lasso has two steps for each trace; the one-edge self-loop repeats twice. Both paths replay and split at the shared joint loop entry. The product key remains the ordered current tuple and property state. | Test (TC-601) |

## Dependencies

- ADR-023 §4 HC-1, HC-4, HC-5, HC-8, HC-9; §2 HM-3, HM-5, HM-7; §4.2
  (MCHyper's method); ADR-018 §3 EN-1, FA-4, CX-5; ADR-011 §1 (S6c, E10).
- [FR-126](FR-126-check-a-temporal-clause-over-every-behaviour-of-a-model.md)
  (EN-1's phases, fairness filter and canonical lasso),
  [FR-101](FR-101-explore-finite-models-with-canonical-order-and-the-fspec-sampler.md),
  [FR-120](FR-120-simulate-a-checked-package-s-state-family.md),
  [FR-173](FR-173-classify-hyper-clauses-into-forms.md),
  [FR-175](FR-175-evaluate-a-body-over-a-tuple-of-behaviours.md),
  [FR-184](FR-184-bound-hyper-runs-with-caller-budgets.md).
- EN-2 refutation and EN-3 induction of HP-2 are the SMT backend's on the
  IR side (ADR-023 HC-6, HC-7, DS-3); EN-3's base and step queries over
  this product are FR-315's hyper queries; FR-182 settles their outcomes.
- FSpec owns the `μ_U`/`μ_E` relativisation and vacuity (ADR-023 QS-2).

## References

- ADR-023. FSpec half: FSpec FR-395 and FR-399 (Linear STD-136; ADR-023 QS-2, QS-9).
