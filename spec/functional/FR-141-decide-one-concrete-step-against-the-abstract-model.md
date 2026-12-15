---
id: FR-141
title: "Decide one concrete step against the abstract model (check_step)"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-018
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-018
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-020
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-027
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-120
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-377
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-378
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-383
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-126
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-125
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-136
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-138
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-140
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-495
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-952
    type: depends_on
---
# FR-141: Decide one concrete step against the abstract model (check_step)

## Description

FSL's layer-6 crate `fsl-replay` SHALL hold one function that decides
each concrete step of a refinement, `check_step`, and one that decides each
concrete initial state, `check_initial` (ADR-020 RS-1 to RS-6, AX-2). The
explicit-state product (FR-142, FR-143), replay (FR-145) and the simulation
certificate checker (FR-149) call these and
no other step rule, as every temporal engine answers to the trace evaluator
(ADR-018 SM-1). The initial-state and step rules they decide are FSpec
FR-377's, and the hidden-field candidate set is FSpec FR-378's (ADR-020
QS-2); this requirement states how FSL decides them and what it reports.

## Use case

A concrete step is mapped to an abstract increment. The step check computes
the abstract states before and after, asks the abstract model whether that
increment takes the one to the other, and, when it does not, says which
clause rejected it. The same answer comes from the model checker and from
replay.

## Inputs

```rust
pub enum SideState { Model(ModelState), Protocol(ProtocolState) }  // ADR-027 PS-8

pub enum AbstractSystem<'a> {
    Model(&'a ModelSystem<'a>),        // FR-120
    Protocol(&'a ProtocolSystem<'a>),  // ADR-027 TS-1, for FR-148
}

pub struct RefinementPosition {
    pub concrete: SideState,          // a model state, or a protocol state over a protocol subject
    pub history: HistoryValues,       // FR-138
    pub abstract_states: Vec<SideState>, // one state, or the AX-2 set, sorted by state key
}

pub fn check_initial(
    refinement: &CheckedRefinement,
    concrete_system: &ModelSystem<'_>,   // FR-140's row evaluator; a model subject
    abstract_system: AbstractSystem<'_>,
    index: u64,                       // the initial state's index among the concrete initial states
    concrete_initial: &SideState,
) -> StepVerdict;

pub fn check_step(
    refinement: &CheckedRefinement,
    concrete_system: &ModelSystem<'_>,   // FR-140's row evaluator; a model subject
    abstract_system: AbstractSystem<'_>,
    pre: &RefinementPosition,
    step: &ConcreteStep,              // transition identity, post-state, result, position
) -> StepResult;

pub struct ConcreteStep { /* transition identity, post-state, result, */ pub position: u64 }
// `position` is the position of the step's post-state in the path: the first
// step after an initial state is position 1.
```

## Outputs

```rust
pub enum StepVerdict {
    Passes { post: RefinementPosition, taken: Taken },
    Fails(RefinementFailure),
    Undefined(UndefinedEvaluation),   // ADR-020 RE-5: a mapping row, argument or history update
    Undetermined(InconclusiveCause),  // MappingUndetermined, UndecidedSuccessor
    Stopped(ReachedLimit),            // the abstract side's evaluation budget or candidate limit; not a verdict
    Fault(InternalFault),             // FR-140's Fault or WrongSystem; not a verdict
}

pub struct StepResult {
    pub verdict: StepVerdict,
    pub abstract_successors: u64,     // the abstract successors this call computed
}

pub enum Taken { Stutter, Abstract(Vec<ModelTransition>) }  // abstract identities matched
```

`Stopped` carries FR-126's `ReachedLimit` with `limit` `EvaluationMeter` or
`MaxCandidates` (members of the subject's FR-120 limits) and its value, as
FR-120 and FR-126 state them for an expansion or evaluation of the abstract
system.

`ModelTransition` and `ProtocolTransition` are `filament-semantic-value` types
(ADR-018 LA-5).

`RefinementFailure` is ADR-020 RC-1's: `InitialNotAbstract{initial}`,
`StutterChanged{position}`, `AbstractStepRejected{position, transition,
cause}` with cause `Precondition{clause}`, `Frame{code}` or
`Postcondition`, `NoAbstractMatch{position}`, the liveness kinds of
FR-143, and `Undefined{position, row}`, FSpec FR-379's seventh kind, which
the engine writes from a `StepVerdict::Undefined` (FR-142).

## Behavior

### Initial states (RS-2)

FSpec FR-377's initial-state rule, with FSpec FR-378's initial candidate
set when the abstract side has hidden fields, is the rule `check_initial`
decides.

- `check_initial` SHALL compute `h0` by FR-138's `initial_history` and
  `map(c0, h0)` by FR-140.
- It SHALL take the abstract initial states from the abstract subject's
  own FR-106 snapshots, compare them by state key, and return `Passes`
  with `abstract_states` the one matching state, or with hidden fields the
  candidate set in state-key order.
- When the rule rejects the state it SHALL return
  `Fails(InitialNotAbstract{initial})`, with `initial` the `index` passed.

### Selecting the row

- `check_step` SHALL select the step's row (FR-136): over a model subject,
  its operation's row; over a protocol subject, the row of its step class,
  with an attempt node's row taking precedence over its operation's row
  and a compensation template's row over its operation's row (ADR-027
  PR-1). The concrete terminal stutter step (ADR-018 SM-4, FR-125) SHALL be
  decided as a `stutter` row (RS-6).
- It SHALL compute the post history by FR-138's `step_history` and the post
  mapped state by FR-140. A `MappingFailure::Undefined` from either SHALL
  return `Undefined` with `where` naming the step's post-state position,
  the row and the object (ADR-020 RE-5). A `MappingFailure::Undetermined`
  from either SHALL return `Undetermined(MappingUndetermined)`.
- `check_step` SHALL lift a reference nested inside an option, collection or
  map value of the row's receiver or of an argument, at every depth, to the
  abstract `Reference<T_A>` with the same key (FR-140), before it applies the
  abstract operation, taking the abstract type of each reference, where a
  concrete type is the source of several object rows, from the abstract
  parameter's declared type for an argument and from the row's target type
  for the receiver (ADR-020 RM-5; the target type is the abstract type the
  row names for the receiver, a subtype of the declaring type when the
  operation is inherited, and it is carried in the abstract-operation
  target), by FR-140's conformance rule. A protocol node row's arguments are
  lifted by the declared type of the field of the concrete node's record that
  each fills (the checked node field types), by the same rule; a concrete type
  that several object rows name lifts to the conforming row and is a
  `StepVerdict::Fault` only when no row conforms or none is most specific, a
  case S3 admits no row for. An argument whose reference names an object of a type no
  object row maps SHALL return `Undetermined(MappingUndetermined)` naming the
  argument and the `UnmappedType` cause.
- `check_initial` SHALL return `Undefined` with position 0 when FR-140
  returns `MappingFailure::Undefined` at an initial state.
- `check_step` SHALL read the row's receiver, each argument of the row, the
  post history and the post-state mapping together, in that order (the
  arguments in the order the row writes them, the post-state rows in FR-140's
  order), and SHALL return:
  - `StepVerdict::Fault` when any read returns `MappingFailure::Fault` or
    `WrongSystem`, whatever the other reads return (a fault takes no part in
    the order, FSpec FR-377-AC-12 and FSpec FR-383);
  - otherwise `Undefined` for the first read that is undefined, even when an
    earlier read is undetermined, naming the step's `position`, the row and
    the object;
  - otherwise `Undetermined(MappingUndetermined)` for the first read that is
    undetermined: refused, incomplete, out of type (`OutOfType`) or of an
    unmapped type (`UnmappedType`).

  This is FSpec FR-377's failure precedence across a step (FR-377-AC-12),
  which `check_step` implements.

- **Undetermined history update.** If FR-138's `step_history` returns
  `Undetermined` for an update, then `check_step` SHALL count a post-state row
  that reads that history field as an undetermined read at its place in the
  read order above, SHALL NOT evaluate it at any stand-in, and the read-order
  rule SHALL decide (an undefined read anywhere in the order, or a fault, wins
  as that rule states). An update that evaluates `Undefined` is not covered:
  `check_step` returns `Undefined` for it as above.

### Deciding the step rules

FSpec FR-377's step rules (`stutter`, abstract operation and `any`; ADR-020
RS-3 to RS-5) and, with hidden fields, FSpec FR-378's candidate-set rule
(ADR-020 AX-2) are the rules `check_step` decides. FSL's obligations are
how it evaluates them and what it reports:

- **Abstract-operation evaluation.** `check_step` SHALL evaluate the row's
  receiver and arguments at the pre-state, with the concrete arguments and
  history, enumerating each `_` argument's parameter domain in FR-120's
  canonical order. For each abstract transition identity it SHALL make the
  calls `ModelSystem` makes when it expands the pre mapped state `a`,
  applied to the one candidate post-state `a'`: the effective
  precondition at `a`, the frame decision (FR-120 "The frame decision") over `(a, a')`, and the
  effective postcondition over `(a, a', delta)`, binding the abstract
  result to the concrete step's result when the row has `binds_result`.
- **`any` enabling.** An abstract transition identity SHALL count as
  enabled at `a` when FR-120's successor relation gives it a successor.
- **Passing.** A passing step SHALL return `Passes` with `Taken::Stutter`
  when the `stutter` rule admitted it, and otherwise `Taken::Abstract`
  listing every accepted abstract transition identity in canonical order.
- **Failure kinds.** A rejected step SHALL return:
  - `StutterChanged{position}` for a `stutter` row;
  - `AbstractStepRejected` for an abstract-operation row, naming the first
    identity in canonical order and the first check that rejected it:
    `Precondition{clause}`, `Frame{code}` or `Postcondition`;
  - `NoAbstractMatch{position}` for an `any` row, and for any row whose
    post candidate set is empty. With hidden fields, a row whose post
    candidate set is empty fails `NoAbstractMatch`, which takes precedence over
    `AbstractStepRejected`.
- **Candidate sets.** With hidden fields, `check_step` SHALL apply the
  rules to each member of `pre.abstract_states` and return the post set
  sorted by state key. If any member has an undecided completion or successor whose
  visible part equals the mapped one, then `check_step` SHALL return
  `Undetermined(UndecidedSuccessor)` and SHALL NOT drop it from the set, even
  when another completion is accepted. Each abstract successor computed SHALL count toward
  FR-101's `max_transitions` of the run that called `check_step`.
- If the abstract system's evaluation or expansion exhausts its per-evaluation
  meter or `max_candidates` while `check_step` decides, then it SHALL return
  `StepVerdict::Stopped` with that limit and its value; such a stop is a
  budget stop, never `Fault`, `Fails` or `Undetermined`. Every clause
  evaluation of either subject gets a fresh meter (FSpec FR-377, "Abstract
  budget stop"), and the abstract subject exhausting its meter stops the run
  (FSpec FR-377-AC-13). The step rules are decided only when every read
  returned a value, so an undefined, undetermined or faulted read in the same
  step settles by the read-order rule above, not by the stop: an engine that
  exhausts the abstract meter before it finds the post-state row `P`
  undefined reports `P`, since the abstract precondition needs only the
  receiver and the arguments. The `max_candidates` stop follows FSpec FR-378.
  `check_initial`
  takes the abstract initial states from snapshots and compares their keys,
  evaluates nothing on the abstract side, and never returns `Stopped`. A mapping
  row or step-row argument that is incomplete stays `Undetermined`
  (`MappingUndetermined`).
- `StepResult.abstract_successors` SHALL be the number of abstract successors
  `check_step` computed: one for each candidate post-state `a'` judged
  against an abstract transition identity from a pre abstract state, and, for
  an `any` row, one for each successor FR-120's relation gives in its
  enabling check. It includes those of a `Stopped`, `Fails` or `Undetermined`
  verdict.
- A `MappingFailure::Fault` or `MappingFailure::WrongSystem` from FR-140
  SHALL return `StepVerdict::Fault`. A `WrongSystem` arising inside
  `check_step` or `check_initial` means the engine code that called them
  (FR-142, FR-145) passed a system that is not the refinement's own, which
  is an internal fault of that code, not a verdict. The engine (FR-142), replay (FR-145)
  and FR-144 carry it unchanged and the item settles `failed` (FSpec
  FR-383); it is never `Fails`, `Undefined` or `Undetermined`.
- A contract conjunction of either model that is refused, with no clause false
  and none undefined, SHALL return `Undetermined(UndecidedSuccessor)`. One with
  no value (undefined) refutes (ADR-018 UE-6, ADR-020 RE-5): `check_step`
  returns `Undefined` naming the contract clause (FR-142-AC-9).

### Purity

- `check_initial` and `check_step` SHALL be functions of their inputs, the two systems included.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-141-AC-1 | Over ADR-020 §8's `CasRefinesCounter`: `check_initial` on `(0, 0, f, 0, f)` passes; `beginA` from `(0, 0, f, 0, f)` passes with `Taken::Stutter`; `commitA` from `(0, 0, t, 0, f)` to `(1, 0, f, 0, f)` passes with `Taken::Abstract([inc(c)])`. Over the lost-update model, `commitB` from `(1, 0, f, 0, t)` to `(1, 0, f, 0, f)` fails `AbstractStepRejected{transition: inc(c), cause: Postcondition}`. | Test (TC-546) |
| FR-141-AC-2 | The concrete initial state with `value` 1 fails `InitialNotAbstract{initial: 0}`. With `commitA` mapped `-> stutter`, `commitA` from `(0, 0, t, 0, f)` fails `StutterChanged`. With both commit rows `-> any`, the lost-update `commitB` step of AC-1 passes with `Taken::Stutter`, and `commitB` from `(2, 1, f, 0, t)` to `(1, 1, f, 0, f)` fails `NoAbstractMatch`. Over the lost-update model with the §8 rows, `commitA` from `(2, 1, t, 0, f)` to `(2, 1, f, 0, f)` fails `AbstractStepRejected{transition: inc(c), cause: Precondition{clause: CanInc}}`. | Test (TC-546) |
| FR-141-AC-3 | Over `RingIsQueue`, `take` from `head = 1`, `size = 2`, `s0.value = 0`, `s1.value = 1` returning 1 passes RS-4 as `deq(r)` with the result bound; the broken `take` returning 0 from the same state fails `AbstractStepRejected{transition: deq(r), cause: Postcondition}`. `put -> enq(self.ring, _)` with `put(1)` from the empty queue passes with `Taken::Abstract([enq(r, 1)])` only. | Test (TC-546) |
| FR-141-AC-4 | Fixture `Coin`: abstract `Spec::Coin` with `tossed: Boolean`, `side: Int[0, 1]`, `shown: Boolean`, `face: Int[0, 1]`, operation `toss()` (precondition `not self.tossed`, frame `modifies [tossed, side]`, postcondition `self.tossed`) and `show()` (precondition `self.tossed and not self.shown`, frame `modifies [shown, face]`, postcondition `self.shown and self.face = self.side`), initial all false and 0; concrete `Impl::Coin` with `tossed`, `shown`, `face`, operations `toss()` (precondition `not self.tossed`, frame `modifies [tossed]`, postcondition `self.tossed`) and `reveal()` (precondition `self.tossed and not self.shown`, frame `modifies [shown, face]`, postcondition `self.shown`); rows `tossed`, `shown` and `face` mapped by name, `side` hidden, `toss -> Spec::Coin::toss(self)`, `reveal -> Spec::Coin::show(self)`. After concrete `toss` the candidate set holds two states, `side` 0 and `side` 1; after `reveal` to `face = 1` it holds the one with `side` 1. With the row `side = self.face` added, `reveal` to `face = 1` fails `AbstractStepRejected{transition: show(c), cause: Frame{…}}`. | Test (TC-546) |
| FR-141-AC-5 | Over FR-136-AC-4's protocol subject with branch `A`'s attempt node mapped `-> any` and `incA` mapped `-> Spec::Counter::inc(self)`, a step of that attempt node that leaves `value` unchanged passes RS-5 with `Taken::Stutter`, so the node row was selected; the `fork` step, mapped `-> stutter`, passes RS-3. | Test (TC-546) |
| FR-141-AC-6 | Over `RegisterHistory` with FR-138's `inv` update, `check_step` on `write(r, 0)` from the initial state returns `Undefined` with `where` position 1, the `inv` update and object `r`, cause `division-by-zero`; with the `writes` update of FR-138-AC-4 instead, the second `write(r, 0)` returns `Undetermined(MappingUndetermined)`. | Test (TC-554) |
| FR-141-AC-7 | Over `RingIsQueue` with `function g using v(i: Int[0, 1]): Int[0, 1] pure { if 1 mod i = 0 then 0 else 1 }` genuinely checked under `CheckMode::Kernel` and the Linked row `put -> enq(self.ring, g(self.index))` (`mod` is always Euclidean, so no division law is selected), `check_step` on `put(1)` with receiver `s0` (index 0) from the empty queue (`head = 0`, `size = 0`) returns `Undefined` naming the step-row argument, cause `division-by-zero`, with `RefinementFailure::Undefined{position: 1, row: put}` written by the engine; with receiver `s1` (index 1) the argument is `g(1)` = 0, since `1 mod 1 = 0`. Checking `g`'s unguarded body under default Linked instead refuses `undefined_expression`/`unproved-nonzero` at `mod` before evaluation (FR-495, FR-952); the mode does not relax the row's own Linked obligations. With the original row and a per-evaluation meter budget of zero for the argument `self.ring`, `check_step` returns `Undetermined(MappingUndetermined)`. | Test (TC-555) |
| FR-141-AC-8 | A `MappingFailure::Fault` from FR-140 during `check_step`, and a `WrongSystem` from a swapped system passed to it, each return `StepVerdict::Fault`; FR-144 settles the item `failed`, not `refuted` or `inconclusive`, even when an earlier step of the run was undefined or an earlier read of the same step is undefined (FR-141-AC-10). | Test (TC-555) |
| FR-141-AC-9 | Fixture `HeavyEnq`: `RingIsQueue` whose abstract `enq` postcondition is a conjunction over every ring slot costing more than the per-evaluation meter budget B, while every concrete contract evaluation, mapping row and step-row argument fits in B. With the meter at B, `check_step` on `put(1)` from the empty queue returns `StepVerdict::Stopped` with limit `EvaluationMeter` and value B, not `Fault`. FR-142 over `HeavyEnq` with that meter ends the run `Stopped{ResourceExhausted, {EvaluationMeter, B}}` after the initial state's concrete expansion, and FR-144 settles the item as FR-127's V-7 row spells it: execution `resource-incomplete`, `TerminalValue::Incomplete(LimitReached{EvaluationMeter, B, setting})`, category incomplete, never `TerminalValue::Failed`. With `HeavyEnq`'s meter at B and FR-141-AC-7's row `put -> enq(self.ring, g(self.index))` using its Kernel-checked `g`, `check_step` on `put(1)` returns instead `Undefined` naming the argument for receiver `s0` (`g(0)` undefined), `Undetermined(MappingUndetermined)` naming the argument when `g`'s body costs more than B; and, with a heavy abstract `enq` precondition (costing more than B) and a post-state row `P`, a `Queue` field mapped by `d(1 - self.size)`, where `function d using v(x: Integer): Integer pure { 1 div x }` is Kernel-checked and the row remains Linked (defined at the empty queue, `size` 0, and undefined after `put(1)`, `size` 1), `Undefined` at `P`, not `Stopped`, because the abstract precondition's meter is exhausted only after every read has returned (an engine that stops before it finds `P` undefined is wrong); with a mapping fault injected into `P` (TC-555 step 4) and the heavy precondition kept, `StepVerdict::Fault`, not `Stopped` (FSpec TC-315 step 9 (h), (i), (j)). | Test (TC-555) |
| FR-141-AC-10 | Fixture `Reads`: a refinement whose row is `put -> enq(R, A1, A2)` over a model where each of the receiver `R`, the arguments `A1` and `A2`, the post-history update `H` and a post-state row `P` can be chosen as cheap, over-budget (costing more than the meter B, so incomplete), undefined (division by zero), out of type (`H` only) or of an unmapped type (`P` only). `check_step` returns: `Undefined` at `A1` for `R` over-budget and `A1` undefined; `Undefined` at `P` for `A1` over-budget and `P` undefined; `Undefined` at `A1` for `A1` and `A2` both undefined; `Undetermined(MappingUndetermined)` naming `H` for `H` out of type and `P` over-budget; `Undetermined` naming `P` for `P` of an unmapped type and nothing undefined; `Undefined` at `R` for `R` and `A1` both undefined; `Undefined` at `A1` for `A1` and `P` both undefined; `Undetermined(MappingUndetermined)` naming `A1` for `A1` over-budget and `H` out of type; `Undefined` at `H` for `H` and `P` both undefined; and `StepVerdict::Fault` for a swapped system with `A1` undefined (FSpec FR-377-AC-12, TC-315 step 9). | Test (TC-555) |
| FR-141-AC-11 | Fixture `Coin3`: `Coin` (FR-141-AC-4) with three concrete initial states: index 0 with all fields false and 0, index 1 with `face` 1 and index 2 with `tossed` true. `check_initial` on index 0 passes and on index 1 and 2 fails `InitialNotAbstract{initial: 1}` and `InitialNotAbstract{initial: 2}`. `check_step` of the lost-update `commitB` step of AC-1 with `ConcreteStep.position` 3 fails `AbstractStepRejected{position: 3, …}` with `abstract_successors` 1; `Coin`'s `toss` with `side` hidden from the initial state at index 0 passes with `abstract_successors` 2. | Test (TC-546) |
| FR-141-AC-13 | Over `RingIsQueue` whose concrete `Ring` and abstract `Queue` both have `chain: Sequence<Reference<_>>[0, 2]` and whose abstract `enq` also takes `rs: Sequence<Reference<Queue>>[0, 2]` with the postcondition `size(rs) = size(self.chain)`, the row `put -> enq(self.ring, x, self.ring.chain)` over ring `a` with `chain` `[b, a]` passes `put(1)` as the one abstract `enq(a, 1, [b, a])`, `rs` being the `Queue` references `b` and `a`, in that order; and with ring `c`, a `SubRing` no object row names, in the chain, the same step returns `Undetermined(MappingUndetermined)` naming the argument `rs` with `UnmappedType(SubRing)`. | Test (TC-546) |
| FR-141-AC-14 | Over the `twin` variant of `RingIsQueue` (`Queue` and `Cell` both mapped from `Ring`, with the `Cell` row written first), the row `put -> enq(self.ring, x)` passes `put(1)` as the one abstract `enq` applied to the `Queue` `r`, not the `Cell`, the receiver lifting against the row's target type, which here is the type that declares `enq`. | Test (TC-546) |
| FR-141-AC-15 | Over a protocol abstract subject using the `twin` variant of `RingIsQueue` (`Queue` and `Cell` both mapped from concrete `Ring`), a node row for `put` whose argument `self.ring` evaluates to `Reference<Ring>` passes with the argument lifted to the `Queue` reference when the node record's field is declared `Reference<Queue>` (and to the `Cell` when declared `Reference<Cell>`), by the node's declared field type and never by row order; it is a `StepVerdict::Fault` only for a declared type that no row, or no most-specific row, conforms to, a case S3 refuses at the argument before any step is decided (FSpec FR-375-AC-37, FR-375-AC-40), so the Fault is asserted at the row-choice function (FR-141-AC-17). | Test (TC-546) |
| FR-141-AC-12 | Over `Coin` (FR-141-AC-4) with the pre set `[side 1]` and the concrete `reveal` setting `face` 0, which no candidate completion allows, the step fails `NoAbstractMatch{position}`, not `AbstractStepRejected`. Over `Coin` with `function refused using v(x: Integer): Int[0, 1] pure { convert<Int[0, 1]>(x) }` checked under `CheckMode::Kernel` and `toss`'s postcondition `self.tossed and refused(1 - 2 * self.side) = 1`, refused (not undefined) for the `side` 1 completion while the `side` 0 completion is accepted, `check_step` returns `Undetermined(UndecidedSuccessor)`, and the accepted member is not passed alone. With `function remainder using v(x: Integer): Integer pure { 1 mod x }` checked under `CheckMode::Kernel` and the postcondition `self.tossed and remainder(self.side) = 0`, whose conjunction has no value for the `side` 0 completion (the zero divisor is inside `remainder`'s genuine checked body), `check_step` returns `Undefined` naming the clause (ADR-018 UE-6; FR-142-AC-9). An inline unproved `mod` in a postcondition refuses before evaluation under FR-495 and FR-952. FR-138-AC-8's undetermined `writes` update gives `Undetermined(MappingUndetermined)` naming the update. | Test (TC-546) |
| FR-141-AC-16 | Two rows from the concrete type `Ring`, `put -> enq(self.ring, x)` and `put2 -> enq(self.ring, x)`, where both rows map to the one abstract operation `enq`, inherited from its declaring type `Queue`, with the first row's target type the subtype `FastQueue` and the second's the subtype `SlowQueue`, are each admitted by S3 and each decided with its receiver lifted against its own row's target type; `check_step` never returns `Fault` for a row S3 admitted. A protocol node row whose argument is `self.ring` and whose node field is declared `Reference<Queue>` passes with the `Queue` lift under the `twin` variant and does not depend on the object rows' source order; swapping the object rows changes no verdict. | Test (TC-546) |
| FR-141-AC-17 | The `StepVerdict::Fault` of FR-141-AC-15 for a node-row argument whose declared type no object row conforms to, and the fault for a declared type to which two unrelated rows (`Queue` and `Cell`, neither more specific) both conform, are not reachable through `check_protocol_step` from checked source: S3 refuses each at the argument with `ill_typed`/`type-mismatch` (FSpec FR-375-AC-37 for the declared type no row conforms to, FSpec FR-375-AC-40 for the two unrelated rows), so no package carries such a node row, and the sealed `RefinementRead` cannot be built from a hand-written one. The two cases are therefore decided at the row-choice function, over a row set built directly in a unit test: it returns `Fault` for a declared type no row conforms to, `Fault` for two unrelated conforming rows, the more specific row for nested rows (`Queue`, `SubQueue`) in either source order, and never ranks unrelated rows. Over the `twin` variant, a node whose field is declared `Reference<Cell>` or `Reference<Queue>` lifts as FR-141-AC-15 states, and a node field declared with a type neither row conforms to, and one declared with a supertype of both rows, each refuse at S3 and reach no step decision. | Test (TC-546) |
| FR-141-AC-18 | The producer and checker independently key a product position by its concrete state key, history and canonically sorted abstract candidate keys, in that order. A protocol key includes the model, control, ordered queues and memory. A send changing only a queue distinguishes its post position from the pre position and prevents a loop closing on the model alone. | Test |

## Dependencies

- ADR-020 §2 RS-1 to RS-6, §4 AX-2 and AX-4, §6 RC-1; ADR-018 SM-1 and
  SM-4; ADR-027 PR-1.
- [FR-120](FR-120-simulate-a-checked-package-s-state-family.md) (the
  expansion calls), [FR-125](FR-125-read-a-model-subject-s-behaviours-as-temporal-traces.md)
  (terminal stutter), [FR-136](FR-136-check-a-refinement-s-step-rows.md),
  [FR-138](FR-138-check-and-compute-history-fields.md),
  [FR-140](FR-140-evaluate-the-refinement-mapping-at-a-state.md).

## References

- FSpec FR-377 (initial-state and step rules) and FSpec FR-378 (the
  candidate set); Linear STD-133.
