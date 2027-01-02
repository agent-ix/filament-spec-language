---
id: FR-178
title: "Check a projection-aligned universal hyperproperty (EN-1)"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-021
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-014
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-018
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-023
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-101
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-126
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-173
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-176
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-184
    type: depends_on
---
# FR-178: Check a projection-aligned universal hyperproperty (EN-1)

## Description

FSL's layer-A `fsl-analyze` engine EN-1 (ADR-029 CB-3) SHALL decide an HP-6 item, a universal clause
with a safety body and `align skip { O, … }`, over its projected product
(ADR-023 PA-2 to PA-6): components take skipped steps one at a time, take
visible steps together when `μ_U` holds, and the body's safety monitor reads
only joint visible positions. A reachable rejecting monitor state is a
violation, found in EN-1's first phase. The layer-5 evaluator SHALL evaluate
a body three-valued over a joint projected prefix.

## Use case

A verification operator checks noninterference on a vault where a secret of
1 adds an internal `mix` step after each `step`. Lockstep pairs one run's
`step` with the other's `mix` and reports a leak no observer can see. With
`align skip { V::Vault::mix }`, the runs align on their `step`s and the
clause is proved.

## Inputs

- A `ModelCheckRequest` (FR-126) whose item is an HP-6 clause (FR-173), with
  one subject per alias and `ModelCheckLimits` (FR-184), after FR-176's
  pre-check.

## Outputs

- FR-126's `ModelCheckOutcome`, with `Violated` carrying a
  `HyperCounterexample` of kind `Projected` (FR-183): one finite trace per
  variable, every trace with the same number of visible steps and the total
  lengths free. The total lengths are equal when every trace takes the same
  number of skipped steps, and differ otherwise.
- From the evaluator: the three-valued value of a body over a joint
  projected prefix.

## Behavior

### Projection

- A step SHALL be **skipped** when its operation is in the clause's `align
  skip` list and **visible** otherwise.
- The projection of a finite path SHALL be its position 0 followed by each
  position a visible step enters; projected position `j` is the `j`-th of
  them. At a projected position an atom SHALL read the state the visible
  step entered and `μ` that step's label. Interval operators SHALL count
  projected positions.

### Projected product

- The product state SHALL be the tuple of component states with the body's
  deterministic safety monitor state (ADR-018 SM-6), keyed as FR-176 keys a
  state. The initial states SHALL be FR-176's, the monitor reading joint
  position 0.
- A **skip move** SHALL let one component take an enabled skipped step while
  every other component and the monitor stay.
- A **visible move** SHALL let every component take an enabled visible step
  together when `μ_U` holds on the joint step, the monitor reading the joint
  post-position.
- The engine SHALL explore the product with FR-101's canonical breadth-first
  engine. A reachable rejecting monitor state SHALL return `Violated`, the
  counterexample being the first path in breadth-first order to it, split
  into its components' steps with each step marked skipped or visible.
- Exploration that completes with no rejecting state SHALL return
  `Holds{Exhaustive}`; FR-174 names no reduction for an HP-6 item.
- `max_depth` SHALL count moves of either kind; `max_states` product states;
  `max_transitions` moves.

### Undefined and undetermined evaluation

- The engine SHALL evaluate `μ_U` on every joint visible step and the
  monitor's letters at every joint projected position through the one
  clause evaluator (FR-107).
- If one evaluates `Undefined`, then the engine SHALL return `Violated`
  with FSpec FR-400's `Undefined` counterexample ending there, one path per
  variable, the first such product state in breadth-first order; between it
  and a rejecting monitor state, the first in that order SHALL be returned
  (ADR-023 HV-8).
- The paths of an `Undefined` counterexample SHALL be unmarked and SHALL
  hold every step the path took, skipped steps included, so their total
  lengths may differ. Its `trace_position` and `where` position SHALL be the
  projected position: the number of visible steps of the path, not its moves.
- If `μ_U` evaluates refused or incomplete at a reachable joint visible
  step, and no refuting evidence comes first, then the engine SHALL return
  `Undecided(MatchUndetermined)` (ADR-023 HV-4).
- If a component's contract conjunction evaluates `Undefined` at a product
  state, then the engine SHALL return `Violated` with an `Undefined`
  counterexample naming that component alone, ending at the state's projected position.
- If a component's contract conjunction is refused or incomplete at a
  product state, and no refuting evidence comes first, then the engine SHALL
  return `Undecided(UndecidedSuccessor)`.

### Ranking

- A rejecting monitor state, a joint position whose letter has an atom with
  no value, and a visible move on which `μ_U` has no value SHALL each be a
  product state of their own, with no move following it. The engine SHALL
  return the first of them in FR-101's breadth-first order: the fewest
  moves of either kind, and at one depth the one discovered first. A
  rejecting state and an undefined evaluation at one depth are therefore
  decided by discovery order, whichever kind comes first.
- A refused or incomplete `μ_U` is no product state: it SHALL rank at the
  depth of the state its move would have entered, after any refuting state
  at that depth.
- An undefined contract conjunction is no product state: it SHALL rank as a
  refuting finding by its state's depth in moves, in that state's discovery
  order; the depth ranks it and is not its position.
- A refused or incomplete contract conjunction SHALL rank at its state's
  depth, after any refuting finding at that depth.

### Vacuity

- A projected clause SHALL NOT settle `VacuousMatch` (ADR-023 HM-7). Under
  ADR-023 PA-3 the tuple of initial states with its empty projected prefix
  counts as matched, so the matched set is never empty, and a `μ_U` that no
  joint visible step satisfies leaves the item deciding on the position-0
  prefix alone. A subject with no initial state still settles
  `NoInitialState`, and a clause with no instance `NoInstance`.

### Three-valued prefix evaluation

- The evaluator SHALL evaluate a safety body over a tuple of finite
  projected traces of equal projected length by ADR-014 A-4's three-valued
  reading, returning `false` exactly when the joint projected prefix is a
  bad prefix of the body.

## Shared runtime

An aligned product SHALL retain each copy’s projection position, pending
movement, and current alignment obligations in its complete identity. Equal
current rows alone cannot establish alignment. Reordering distinct trace
components or changing a pending move or obligation changes position identity.
Skipped/visible marks and each trace’s own stem/loop split belong to retained
edge and lasso provenance, not an unbounded sequence in product identity; a
repeated skipped self-loop therefore cannot create a fresh key solely by
extending history. A shared joint loop position does not imply equal component
loop positions. Every checked skipped-step occurrence remains in the closed
parent edge range in producer order, including multiple occurrences that
reach one equal target. Edge occurrences do not enlarge position identity. The
shared C5 identity control
`qsl5087_shared_position_identity_keeps_ordered_hyper_remainder` exercises
ordered tuple, pending movement, and obligation distinctions. See
[FR-1097-AC-11](./FR-1097-define-exact-product-row-visitors-and-lifetimes.md).

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-178-AC-1 | ADR-023 §13's vault (`busy`, `mix`, `step` setting `l = i` and `busy` to `h = 1`), with `μ` matching the arguments of two `step` steps: the lockstep clause (HP-2) returns `Violated`; with `align skip { V::Vault::mix }` (HP-6) it returns `Holds{Exhaustive}`. | Test (TC-603) |
| FR-178-AC-2 | §13's vault with the leaky post clause `l = (i + h) mod 2`, its initial snapshots `(h, l, busy)` = `(0, 0, false)` and the secret-1 run caught mid-operation, `(1, 0, true)`, and `align skip { V::Vault::mix }` returns `Violated` with a `Projected` counterexample at `trace_position` 1 whose traces have one visible step each, total lengths 1 and 2 (the mid-operation run takes a skipped `mix` first), no loop entry, and each step marked skipped or visible. Started idle, `(1, 0, false)`, the same clause is refuted by one visible step of each trace, total lengths 1 and 1. | Test (TC-603) |
| FR-178-AC-3 | Three-valued evaluation of `always holds(v.l @ a = v.l @ b)` over a joint projected prefix whose last projected position has unequal `l` returns `false`; over one with equal `l` throughout it returns no `false`. | Test (TC-603) |
| FR-178-AC-4 | AC-2's mid-operation request with `max_depth` 1 returns `BoundReached{depth: 1}`, since its rejecting state is two moves away and a skip move counts as one move; with `max_depth` 2 it finds the counterexample. Started idle, `max_depth` 1 finds the counterexample and `max_depth` 0 returns `BoundReached{depth: 0}`. Running AC-2's request twice gives byte-equal counterexamples. | Test (TC-603) |
| FR-178-AC-5 | AC-1's `align skip` clause with the added `match` conjunct `(if present(a.step.Vault::step.i) then q(value(a.step.Vault::step.i)) else 0) = 0`, where `function q using v(x: Integer): Integer pure { 1 mod x }` has its body checked under `CheckMode::Kernel` and the Linked clause calls it (FR-495-AC-3, FR-952), which has no value on a joint visible step whose `a` step is `step(0)`, returns `Violated` with an `Undefined` counterexample, one unmarked path per variable ending at the first such step in breadth-first order, cause `division-by-zero`. | Test (TC-603) |
| FR-178-AC-6 | AC-1's `align skip` clause with a `match` conjunct that reaches its owner-specific finite evaluation visit bound at the first joint visible step stops with `cause: search-limit` and returns `Undecided(MatchUndetermined)`, never `Holds`. | Test (TC-603) |
| FR-178-AC-7 | AC-1's `align skip` clause with the added `match` conjunct `false`, which no joint visible step satisfies, returns `Holds{Exhaustive}` and never `Undecided(VacuousMatch)`. | Test (TC-603) |
| FR-178-AC-8 | Over idle starts with the body `always holds(v.l @ a = 0)` and AC-5's `match` conjunct, `step(1)` rejects and `step(0)` is the visible move on which the conjunct has no value; `step(0)` is canonically first, so the item returns the `Undefined` counterexample. Over idle starts with `l = 1`, the body `always holds(v.l @ a = 1)` and a `match` conjunct with no value where `a`'s input is 1, `step(0)` rejects and is canonically first, so the item returns the `Projected` counterexample. | Test (TC-603) |
| FR-178-AC-9 | AC-5's request with both runs starting mid-operation, `(1, 0, true)`, returns an `Undefined` counterexample whose unmarked paths each hold a skipped `mix` and the visible `step(0)`, with `trace_position` and the evaluation position 1, the number of visible steps, not the moves that reach it. | Test (TC-603) |
| FR-178-AC-10 | The shared product identity distinguishes reordered component rows and different current pending-move/alignment-obligation states, while a repeated skipped self-loop with no change to those finite states reuses the same position key. | Test (TC-603) |
| FR-178-AC-11 | One producer parent expansion emits two checked skipped-step occurrences to the same projected target. Both remain in the closed range in producer order, while the equal finite successor components reuse the same product key. | Test (TC-603) |

## Dependencies

- ADR-023 §13 PA-2 to PA-6, §12 RU-1, §5 PH-4; ADR-014 A-4; ADR-018 SM-6.
- [FR-126](FR-126-check-a-temporal-clause-over-every-behaviour-of-a-model.md),
  [FR-176](FR-176-check-a-universal-hyperproperty-by-self-composition.md)
  (pre-check, product keys), [FR-173](FR-173-classify-hyper-clauses-into-forms.md),
  [FR-184](FR-184-bound-hyper-runs-with-caller-budgets.md),
  [FR-101](FR-101-explore-finite-models-with-canonical-order-and-the-fspec-sampler.md).
- FSpec owns projection alignment and its prefix reading (ADR-023 QS-2) and
  the `Projected` counterexample (QS-6).

## References

- ADR-023. FSpec half: FSpec FR-398 (Linear STD-136; ADR-023 QS-2, QS-6).
