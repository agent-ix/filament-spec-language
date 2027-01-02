---
id: FR-177
title: "Check a forall-exists safety hyperproperty by witness sets (EN-1)"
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
  - target: ix://agent-ix/filament-spec-language/FR-621
    type: depends_on
---
# FR-177: Check a forall-exists safety hyperproperty by witness sets (EN-1)

## Description

FSL's layer-A `fsl-analyze` engine EN-1 (ADR-029 CB-3) SHALL decide an HP-3 item by exploring a
witness-set product (ADR-023 HC-2): each state is a tuple of universal
component states with the set `X` of (existential tuple, safety automaton
state) pairs still consistent with it. An empty `X` from which a fair
universal cycle exists is a violation. The `WitnessSet` step is one construction
in `fsl-eval`, which ADR-020's hidden-field refinement and the core
certificate checker (FR-163) also use. It needs no Büchi complementation.

## Use case

A verification operator states that for every run of a vault there is a
run with the other secret and the same inputs whose public outputs are the
same. On the leaky vault, after one step no such run is left, and the
engine returns the universal run and the position at which every candidate
partner has failed.

## Inputs

- A `ModelCheckRequest` (FR-126) whose item is an HP-3 clause (FR-173), with
  one subject per alias and `ModelCheckLimits` (FR-184), after FR-176's
  pre-check.

## Outputs

- FR-126's `ModelCheckOutcome`, with `Violated` carrying a
  `HyperCounterexample` of kind `WitnessExhausted{position}` (FR-183).

## Behavior

### Safety automaton

- The engine SHALL build the Büchi automaton for the body, remove every
  state whose language is empty, and treat every remaining state as
  accepting.

### Product

- The product state SHALL be (universal tuple, `X`), `X` a set of
  (existential tuple of model states, safety automaton state). `X` SHALL be
  stored as the sorted sequence of its members' keys, so equal sets
  coalesce.
- The initial states SHALL be, for each initial universal tuple, `X_0`
  holding every (initial existential tuple, automaton state reached by
  reading joint position 0).
- A successor SHALL exist for each universal joint step on which `μ_U`
  holds; its `X'` SHALL hold every (existential post-tuple, automaton
  successor) reached from a member of `X` by an existential joint step on
  which `μ_E` holds against that universal step, the automaton reading the
  joint post-position.
- With no universal variable, the one universal tuple is the empty tuple
  and every joint step is an existential one.
- When an `X` would hold more than `max_witness_set` members, the engine
  SHALL stop and return `Stopped(ResourceExhausted, MaxWitnessSet)`
  (FR-184).

### Undefined and undetermined evaluation

- A runtime `Undefined` from a division reaches this evaluation only through a function body checked under `CheckMode::Kernel` that the clause or guard calls, because declared clauses, guards and `match` bodies are always checked Linked (FR-952) and Linked refuses an unproved integer division `Unproved(Nonzero)` before evaluation (FR-495-AC-3).
- The engine SHALL evaluate `μ_U`, `μ_E` and the safety automaton's letters
  through the one clause evaluator (FR-107) at every joint step and joint
  position it builds, for universal and existential components alike.
- If one evaluates `Undefined`, then the engine SHALL return `Violated`
  with FSpec FR-400's `Undefined` counterexample ending at that joint
  position, one path per universal and existential variable, the first such
  position in canonical breadth-first order (ADR-023 HV-8). Between it and
  an empty `X`, the first in that order SHALL be returned (see "Ranking
  findings").
- If `μ_U` or `μ_E` evaluates refused or incomplete at a reachable joint
  step, and no refuting evidence comes first, then the engine SHALL return
  `Undecided(MatchUndetermined)` (ADR-023 HV-4).
- If a universal component's contract conjunction is refused or incomplete
  at a product state, or an existential contract conjunction is refused,
  incomplete at a member of that state's `X`, so that the member's
  existential steps are not exactly known, and no refuting evidence comes
  first, then the engine SHALL return `Undecided(UndecidedSuccessor)` and
  never `Holds`. A universal component's contract conjunction that is
  undefined is an undefined evaluation of the universal side, and an
  existential member's contract conjunction that is undefined is an
  undefined evaluation of that member's component (ADR-018 UE-6): the
  counterexample is the `undefined` kind whose paths end at the member's
  tuple, with the locus `contract` naming the existential component alone.
  When several existential partners have an undefined expression, the
  engine reports the one whose undefined position is earliest (shortest
  prefix first, ADR-018 UE-4), the first of them in the partner list on a
  tie. Every partner is read: a holding partner listed before or after an
  undefined one does not witness, and the verdict does not depend on the
  order of the partners. A partner whose reading was refused or incomplete
  ranks by the joint position where it stopped, as "Ranking findings"
  states: one that stopped at a position before the earliest undefined
  partner's leaves the tuple `Undecided`, and at the same position the
  undefined partner comes first.
- When the evaluation is on the universal side at a product state whose `X`
  is not empty, the existential variables' paths SHALL be the path of the
  first member of `X` in `X`'s sorted order, which ends at that member's
  tuple. For an undefined `μ_U` on a joint step out of the state, the
  universal paths include that step and the existential paths end at the
  state it leaves, one step short, and `trace_position` is the position the
  step enters. For an undefined `μ_E` or a body letter, the evaluation is
  of one member, and the existential paths are that member's, including the
  existential step that was evaluated.
- If `μ_U` or a universal component's contract conjunction is undefined at a
  product state whose `X` is empty, then the engine SHALL refuse the item
  with `HyperRefusal::NoPartnerPath` and return no outcome, since the
  counterexample would have no existential path for FSpec FR-400's one path
  per variable. It ranks as the undefined evaluation it is among its
  instance's findings, and ends the item only as "Instances" states.
- The `NoPartnerPath` refusal is a request refusal returned to the caller. It
  has no terminal record, no V-x settlement and no catalog code or cause,
  and none is defined until FSpec FR-400 either admits an empty existential
  path for its `undefined` kind or accepts this refusal.
- An `Undefined` counterexample whose locus is a body letter or a `match`
  conjunct SHALL name every trace variable, universal and existential, in
  quantifier order, each with its state key at the position, so that
  `variables` and `state_keys` hold as many entries as there are traces,
  however many universal variables the clause has. One whose locus is a
  component's contract conjunction names that component alone, as FSpec
  FR-400 states for a guard.

### Ranking findings

Findings are ranked within one instance only.

- A finding SHALL have the joint position at which it is made: an undefined
  letter, the position the letter reads; an undefined or refused `μ_U` or
  `μ_E`, the position its joint step enters, one past the state it leaves;
  a contract conjunction, the position of its product state; an empty `X`
  with a fair universal cycle, the first joint position at which `X` is
  empty.
- The engine SHALL take as an instance's finding the one at the least joint
  position.
- At one position an undefined evaluation SHALL come before a refused or
  incomplete `μ` or universal contract conjunction, or a contract
  conjunction that leaves a member's steps unknown, which SHALL come before
  an empty `X`, since a refused `μ_E` may have dropped members from the `X`
  that then empties.
- A refused or incomplete `match` at a joint step SHALL NOT hide an atom of
  the body that has no value at an earlier position: that atom is the
  finding. A caller-bound stop of the body's evaluation whose position the
  evaluator does not report SHALL rank at position 0, so that it leaves the
  instance `Undecided` and is never overturned into a refutation by an
  undefined evaluation at a later position. The stop carries the common
  `StopRecord`.
- At one position and rank the first in FR-101's breadth-first discovery
  order of product states SHALL win, and within a state the first finding its
  expansion recorded.
- At one joint position of one tuple of paths, the undefined evaluations
  SHALL rank in this order, which FR-183 replays: `μ_U` and then `μ_E`
  over the joint step that enters the position; the body's letter there,
  its atoms in clause-node order; then each universal component's contract
  conjunctions there, the components in quantifier order and each
  component's in the order its expansion records them, then each existential
  member's component's, in the member's own order.
- A later finding SHALL NOT replace an earlier one: an undefined evaluation
  at a position after an empty `X` with a fair universal cycle returns the
  empty `X`'s `WitnessExhausted` counterexample.

### Instances

- The engine SHALL take the clause's instances in FR-125's canonical order,
  decide each from its own findings as "Ranking findings" states, and SHALL
  NOT rank findings of different instances by joint position, kind or
  discovery order.
- The item SHALL take the outcome of the first refuted instance in that
  order (FR-621 "Items over several claim instances"; FSpec FR-361-AC-10,
  FR-396). A later instance SHALL NOT replace it, whatever its finding. The
  engine need not explore a later instance, and the statistics SHALL count
  only the instances it explored.
- An instance that is neither refuted nor holds, `Undecided`, bounded by the
  search horizon or `Stopped` on a limit, SHALL NOT end the search: the engine
  SHALL decide each later instance with what remains of the run's limits, and
  a later refuted instance is the item's outcome. With no instance refuted,
  the item takes the outcome of the first instance that does not hold; it
  holds only when every instance holds. A cancellation ends the run.
- For this selection a `NoPartnerPath` refusal is its instance's refutation:
  it ends the item exactly when no earlier instance is refuted.

### Violation

- `X` empty SHALL be absorbing.
- The engine SHALL run FR-126's SCC phase over the product states with `X`
  empty, with the fairness filter scoped to universal components as FR-176
  scopes it. A reachable state with `X` empty from which a cycle exists that
  is fair for every universal variable SHALL return `Violated`. With no
  universal variable, a reachable empty `X` SHALL return `Violated`.
- The counterexample SHALL be the canonical universal lasso through the
  first such state, with `position` the first joint position at which `X`
  is empty. The first such state is the first in FR-101's discovery order
  among the empty-`X` states from which a fair component of the empty part
  is reachable. The lasso SHALL be the tree path to it, then the shortest
  path on, by the retained edges in their stored order, to the nearest
  state of a fair component, then that component's canonical loop (ADR-018
  CX-5).
- The loop entry SHALL be canonical: it SHALL rotate back one step at a time
  while the lasso is unchanged, that is while the lasso's last step is the
  step before the entry and both leave universal states with equal
  state keys. The lasso with the least loop entry is the one reported.
- No such state SHALL return `Holds{Exhaustive}`; FR-174 names no reduction
  for an HP-3 item.

## Shared runtime

The product identity SHALL include the ordered universal tuple, each
existential witness candidate's ordered model-row tuple paired with its
automaton state, alias partition, per-trace property state, complete joint
property state, and witness-set configuration. When a witness set is empty,
the product remains `(universal tuple, empty X)`; there is no witness-member
automaton state to invent. Reordering trace positions or changing a witness
set or a member automaton state changes
identity unless an explicitly admitted symmetry proves equivalence.
Witness-set updates SHALL remain attached to their canonical joint position
and SHALL not be inferred from the model tuple alone. A fingerprint selects
comparison candidates only; the complete ordered row tuple and hyper remainder
decide equality, including when fingerprints collide. The shared C5 identity control
`qsl5087_shared_position_identity_keeps_ordered_hyper_remainder` exercises
these distinct components.

A quantified safety product SHALL preserve each universal position with the ordered surviving existential alternatives and the history required to recover its witness. See [FR-1097-AC-11](./FR-1097-define-exact-product-row-visitors-and-lifetimes.md).

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-177-AC-1 | ADR-023 §8.2's `Opaque` over the leaky vault: from `a = (0, 0)`, `X_0` is `{((1, 0), g)}` and `X_1` is empty; the product has 6 reachable states; the item returns `Violated` with `WitnessExhausted{position: 1}` whose one trace is `a`'s lasso `(0, 0) -step(0)-> (0, 0)` with loop entry 0. | Test (TC-602) |
| FR-177-AC-2 | `Opaque` over the secure vault: every reachable universal state `(h, l)` has `X = {((1 - h, l), g)}`, the product has 4 states, and the item returns `Holds{Exhaustive}`. | Test (TC-602) |
| FR-177-AC-3 | The `exists trace b of V exists trace c of V` clause (`n = 0`) with body `holds(v.h @ b != v.h @ c) and always holds(v.l @ b = v.l @ c)` and `match { b.step.Vault::step.i = c.step.Vault::step.i }` returns `Holds` over the secure vault and `Violated` over the leaky vault. | Test (TC-602) |
| FR-177-AC-4 | `Opaque` over the leaky vault with `max_witness_set` 0 returns `Stopped(ResourceExhausted, MaxWitnessSet)` naming the limit and its value; with the default it returns AC-1's outcome. | Test (TC-602) |
| FR-177-AC-5 | `Opaque` over the secure vault with the added `match` conjunct `(if present(b.step.Vault::step.i) then q(value(b.step.Vault::step.i)) else 0) = 0` on the existential variable `b`, where `function q using v(x: Integer): Integer pure { 1 mod x }` is checked under `CheckMode::Kernel` and the clause calls it (the clause is checked Linked and would refuse a bare `mod` as `unproved-nonzero`, FR-495-AC-3, FR-952), so `q` has no value on a joint step whose `b` step is `step(0)`: the item returns `Violated` with an `Undefined` counterexample whose traces hold a path for `a` and for `b`, ending at the first such joint step in canonical order, with cause `division-by-zero`; it never returns `Holds`. | Test (TC-602) |
| FR-177-AC-6 | `Opaque` with a `match` conjunct that calls a function whose evaluation reaches a caller value/storage bound at the first joint step returns `Undecided(MatchUndetermined)` with the common `StopRecord` and never `Holds`. | Test (TC-602) |
| FR-177-AC-7 | `Opaque` over the leaky vault whose `step` has the precondition `d(1 - self.l + self.h) >= 0`, where `function d using v(x: Integer): Integer pure { 1 div x }` is checked under `CheckMode::Kernel` and the Linked precondition calls it (a bare `div` in the guard is refused `Unproved(Nonzero)` before evaluation, FR-495-AC-3, FR-952), so the guard has no value in the state `(h, l) = (0, 1)`, with the added `match` conjuncts `(if present(a.step.Vault::step.i) then value(a.step.Vault::step.i) else 0) = 0 and b.step.op != stutter`, so that `a` never reaches `(0, 1)` and an existential member does: the item returns `Violated` with an `undefined` counterexample of position 1, locus `contract` `Guard` naming the existential variable `b` alone, and cause `DivisionByZero`, and never `Holds`. With a `μ_U` evaluation refused on a joint step that enters position 2, it returns the same counterexample, the contract at position 1 coming first. A contract conjunction that is refused at a member, with none undefined, returns `Undecided(UndecidedSuccessor)`. | Test (TC-602) |
| FR-177-AC-8 | Over the leaky vault, a `μ_U` conjunct with no value on `step(1)` from joint position 1 on, a joint step that enters position 2, does not replace the empty `X` at position 1: the item returns `Violated` with `WitnessExhausted{position: 1}`. AC-6's refused `μ_E` returns `Undecided(MatchUndetermined)` although the members it drops would empty `X` at the same position. | Test (TC-602) |
| FR-177-AC-9 | AC-1's lasso is the canonical one: the stem is `step(0)` into the empty `X`, the loop is `step(0)` from that state, and since the loop's step repeats the stem's step from an equal universal state the loop entry rotates back to 0. Over the leaky vault with `step` requiring `l = 0`, an added `reset` requiring `l = 0` with postcondition `l = 1`, and `fair { weak V::Vault::reset }` on `a`, the empty state after `step(0)` has only the unfair loop `step(0)`: the lasso goes on by one connecting step to `l = 1`, where nothing is enabled, and loops on the terminal stutter, with `position: 1` and loop entry 2. | Test (TC-602) |
| FR-177-AC-10 | `Opaque` over the secure vault with the added `match` conjunct `(if present(a.step.Vault::step.i) then q(value(a.step.Vault::step.i)) else 0) = 0` (`q` is AC-5's Kernel-checked function, FR-495-AC-3, FR-952) on the universal variable `a`: the item returns `Violated` with an `Undefined` counterexample at position 1 with cause `division-by-zero`, whose trace for `a` takes `step(0)` and whose trace for `b` is the first member's path, from the initial state `(1, 0)` with no step, one step short of `a`'s; `variables` and `state_keys` hold two entries. With a second universal variable `c` before `b` they hold three, in the order `a`, `c`, `b`. | Test (TC-602) |
| FR-177-AC-11 | Each instance is decided on its own findings, and the item takes the first refuted instance in order. With two instances, `v` first and `w`: when both end at the undefined `μ_E` of AC-5 at position 1, the run returns `v`'s counterexample. When `v` is violated at position 0 by an empty `X` and `w` has an atom with no value at position 0, the run returns `v`'s `WitnessExhausted` counterexample, and a `max_states` under which a run of `v` alone returns `Violated` returns `v`'s `Violated` for both. When `v` is violated at position 1 and `w` at position 0, the run returns `v`'s counterexample at position 1. When `v`'s `X_0` has a member, `w`'s `X_0` is empty with a fair universal cycle and `max_witness_set` is 0, so that `v` stops on `MaxWitnessSet`, the run returns `w`'s `Violated`, not `v`'s `Stopped`. | Test (TC-602) |
| FR-177-AC-12 | `Opaque` over the secure vault from the one initial state `(0, 0)`, where both variables share the secret so `X_0` is empty, with a `μ_U` conjunct that has no value on every joint step, is refused with `HyperRefusal::NoPartnerPath` and returns no outcome. With a second instance whose empty `X` is at the same position as the refusal: when the refusing instance is first in order, the refusal ends the item; when the other instance is first, the item returns its `Violated`. | Test (TC-602) |
| FR-177-AC-13 | Over the closed event-position form `forall` `exists`, one existential partner of a universal tuple holds and another has an atom with no value at position 1: the tuple refutes with the undefined atom at position 1 whether the holding partner is listed before or after the undefined one, and no holding partner witnesses it. | Test (TC-2243) |
| FR-177-AC-14 | Over the closed event-position form `forall` `exists`, one existential partner is refused at joint 1 and another has an atom with no value at position 2: the tuple settles `Undecided(MatchUndetermined)` at position 1 whether the refused partner is listed before or after the undefined one, and does not refute. A refused partner and an undefined partner at the same position settle on the undefined partner (refuted). With two stopped partners the one at the least position settles. A body atom with no value at position 0 and a `match` refused at joint 1 settle on the undefined atom at position 0. A body whose caller-bound stop has an unreported position ranks at position 0 and settles `Undecided` with the common `StopRecord` against an undefined partner at position 2. | Test (TC-2243) |
| FR-177-AC-15 | The shared typed joint identity distinguishes changes to ordered universal/existential rows, alias partition, per-trace and joint property state, witness-set state (including a represented empty set), member automaton state, and current alignment state. | Shared `Position` adversarial control (TC-602) |

## Dependencies

- ADR-023 §4 HC-2, HC-4, HC-9, HC-11; §6 HV-4, HV-8; §8.2; §5 PH-6; ADR-014 A-4
  (safety fragment); ADR-018 §3 EN-1 and CX-5.
- [FR-126](FR-126-check-a-temporal-clause-over-every-behaviour-of-a-model.md)
  (SCC phase), [FR-176](FR-176-check-a-universal-hyperproperty-by-self-composition.md)
  (pre-check, scoped fairness), [FR-173](FR-173-classify-hyper-clauses-into-forms.md),
  [FR-184](FR-184-bound-hyper-runs-with-caller-budgets.md),
  [FR-101](FR-101-explore-finite-models-with-canonical-order-and-the-fspec-sampler.md).
- [FR-125](FR-125-read-a-model-subject-s-behaviours-as-temporal-traces.md) (canonical
  instance order).
- FSpec owns the forms and HP-3's evidence (ADR-023 QS-3, QS-6). Its
  `undefined` kind (FSpec FR-400) ends each path at the state the evaluation
  reads: for an undefined `μ_U` on a joint step, the universal paths' state
  after the step and the existential paths' state before it, so paths of one
  `Undefined` counterexample may differ in length by that step.

## References

- ADR-023. FSpec half: FSpec FR-399 (Linear STD-136; ADR-023 QS-3, QS-6).
