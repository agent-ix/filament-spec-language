---
id: FR-206
title: "Take the protocol step kinds, with structural moves folded and attempts atomic"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-024
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-027
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-114
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-120
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-205
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-218
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-052
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-053
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-170
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-171
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-426
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-822
    type: depends_on
---
# FR-206: Take the protocol step kinds, with structural moves folded and attempts atomic

## Description

The protocol system SHALL take the step kinds `attempt`, `event`, `send`,
`receive`, `recommend`, `duplicate`, `lose`, `fork`, `join`, `timeout`,
`finish`, `fence` and memory steps, each enabled and applied as FSpec FR-426 states
(ADR-027 ST-1 to ST-10, and ST-19 for `recommend`). The protocol system SHALL enable a `fence` step by its memory model's
fence rule alone and SHALL make it wait on nothing else (ADR-027 SE-5). The protocol system SHALL fold every structural
move into the step that causes it (ADR-027 FO-1, FO-2). The protocol
system SHALL apply each step atomically, an attempt as one FR-120
application (ADR-027 AT-1 to AT-3). FR-207, FR-208 and FR-209 cover the compensation,
replicated-role and activation steps (ST-11 to ST-15).

## Use case

A verification operator models two branches that each invoke an operation
on a shared cell and a join that waits for both. They need each branch's
attempt to mean exactly what the operation's contract says, a stuck branch
to wait rather than fail, and entering a sequence or choosing a case not to
add states that no behaviour distinguishes.

## Inputs

- A protocol state (FR-205) and the checked protocol clause (FR-218).
- The memory model's gate, observation and write (FR-215 `MemoryModel`),
  the identity under `Sc`.

## Outputs

- For each enabled step at a state: its kind, owner and successor state,
  with every created or moved thread settled.

## Behavior

- When a step occurs, the protocol system SHALL settle each thread the step
  moved or created by FSpec FR-426's structural moves until it reaches a
  rest point. A structural move SHALL never be a step and never a position.
- The protocol system SHALL give the steps of FSpec FR-426's step table,
  with its enabledness and effects, including `finish` only once every
  other thread of the instance has left `running` (ADR-027 ST-9).
- The protocol system SHALL apply each `attempt` through the same FR-120
  application function `ModelSystem` uses (FR-215), over the clauses the
  attempt's `contracts` select and the thread observation the memory model
  gives, writing the delta through the memory model.
- The protocol system SHALL read the memory model's gate, split, merge and
  internal steps only through the `MemoryModel` seam (FR-215), the identity
  under `Sc`.
- The protocol system SHALL bind each `send`'s binder to the sent payload and record a send record
  `{channel, payload, outcome, displaced}`, with `channel` in the channel's
  qualified name, as the step's result; the send record is not a binder value
  and not part of the state key, and its step carries it as `send_record` (ADR-027 ST-3, PS-7, PX-1).
- On an `unordered` channel with overflow `loss head` or `loss tail`, the
  protocol system SHALL order the queued entries by send occurrence, so `head`
  displaces the oldest sent entry still queued and `tail` the newest (ADR-027
  ST-3, PS-7; FSpec FR-465 "Queue"), and SHALL NOT refuse the channel as
  unsupported. `receive` still takes any entry of the channel (ADR-027 ST-4).
  Equal entries at different positions are distinct entries: `receive` and
  `lose` give one step per position, steps reaching the same post-state are
  one transition, and a copy `duplicate` adds counts as sent at that step
  (ADR-027 PS-7, ST-5).
- Under `outstanding cancel`, the protocol system SHALL make `cancelled`, in
  the join step, every branch thread still `running` together with every
  thread at or below it, and SHALL settle and remove every parallel
  instance those threads forked; none of them takes a further step
  (ADR-027 ST-7).
- At a state where the owning thread rests at the join of a
  `join predicate(f)`, the protocol system SHALL evaluate `f` through the one
  value evaluator that runs a checked function (FR-262), with one argument per
  distinct joined label in ascending UTF-8 byte order, `true` for a
  `completed` branch thread and `false` for a `running` one (FR-218,
  Predicate joins). The join is enabled when the result is `true` and the
  gate holds, and waits when it is `false`. A result that is the undefined
  value SHALL end the model check with a violation with cause
  `UndefinedEvaluation{where, cause}` (FSpec FR-426), `where` the join's
  position, which FR-127 settles as refuted; it is never read as `false` or
  as a disabled step. An evaluation that a resource limit stops SHALL stop
  the exploration with that limit's refusal, as any other evaluation the
  protocol system runs. The predicate's value is not stored in the state, so
  it is recomputed at every state where the join is reached.
- The protocol system SHALL enable a `recommend` step for each FR-120
  application of its operation whose effective precondition over the clauses
  its `contracts` select is true over the thread observation, whose record
  satisfies its constraint and where the gate holds, one step per
  application (ADR-027 ST-19; FSpec FR-426, FR-822). The step binds the binder to the
  recommendation record, computes no post-state and writes nothing through
  the memory model, and its transition carries the record
  `{node, role, actor, instance, operation, receiver, arguments}` as
  `recommendation`, so every behaviour, counterexample and replay that holds
  the step holds the record.
- The protocol system SHALL take every step of an action behind an
  observe-only boundary (FR-218 "Observe-only boundaries"), and every
  `recommend` step, to a successor whose model state and compensation
  registrations equal its predecessor's; such a step changes only its own
  thread's rest point and binder environment, a `receive` taking its one
  delivered entry and a `fork` or `join` its own parallel instance.
- When a run's request selects `boundary` `observe-only` (FSpec FR-822), the
  protocol system SHALL refuse the run before its first step at each action
  FR-218's observe-only refusals would refuse if every role and the whole
  `run` were written `observe`, with that refusal's code, cause, region and
  members.
- A thread whose rest point has no enabled step SHALL wait, and a
  `cancelled` thread SHALL take no step. The protocol system SHALL leave no
  thread between two positions inside an attempt.

### Record candidates for sends and events

- When generating a `send` payload or an `event`, `commit` or `effect`
  record, the protocol system SHALL read the leading conjuncts of its
  constraint in evaluation order. An eligible conjunct is a required
  Boolean field `binder.b` or `not binder.b`, an equality `binder.f = e`
  for a required Boolean, enumeration or bounded integer field, or an
  upper bound `binder.f <= e` for a required bounded integer field. The
  operand `e` is a scalar literal, an already bound scalar local, a
  required scalar field of an already bound record, or an admitted required
  scalar attribute of an already bound object in the step's observation.
  A missing value,
  unsupported expression or conversion that can fail on a candidate ends
  the leading sequence. Boolean literals may occur within that sequence.
- The protocol system SHALL intersect these restrictions with the declared
  field domains before constructing records. It SHALL evaluate the complete
  constraint for each constructed record, in the same observation and order
  as when enumerating the whole domain. The same rule applies to a waiting
  send's capacity check. With no reached resource limit, the survivors,
  their order, and the findings SHALL equal those of whole domain enumeration.
- The protocol system SHALL count each constructed record once against
  `max_candidates`, including a record the complete constraint rejects.
  A record excluded by the field restrictions SHALL consume no candidate.
  The source and admitted package routes SHALL use the same rule.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-206-AC-1 | ADR-027 §7 (`Fill`, `TwoPre: self.v = 0`): the reachable states are exactly s0 to s6 with the enabled steps of its table: `fork(Both)` at s0; `attempt(A)` to s2 and `attempt(B)` to s3 at s1; none at s2; `attempt(A)` to s4 at s3; `join(Both)` to s5 at s4; `finish` to s6 at s5; none at s6. Seven states and six transitions; no state has a thread inside a `sequence` between its children. | Test (TC-651) |
| FR-206-AC-2 | An attempt of `bump()` (frame `modifies self.v`, postcondition `self.v >= pre(self.v) + 1`, `v: Int[0, 3]`) from `c.v = 0` gives three `attempt` steps, to `v = 1`, `2` and `3`, each equal to the successors FR-120 gives the same application. An attempt whose `contracts` list omits a precondition clause is enabled where only that clause is false. An attempt whose binder constraint no record satisfies has no step and its thread waits. | Test (TC-651) |
| FR-206-AC-3 | Three branches each with one always-enabled attempt: `join any … outstanding cancel` is enabled after the first branch completes, and its step sets both other threads `cancelled`, which take no further step; `join any … outstanding continue` leaves them `running`, and each still takes its attempt; `join quorum(2) outstanding cancel` is not enabled after one completion and is after two; `join predicate(f) outstanding cancel` with `f` true exactly when branch `a` is `completed` is enabled after `a` completes and not after only `b` and `c`. | Test (TC-651) |
| FR-206-AC-4 | A `fifo` channel of capacity 1 under `block`: a second `send` is not enabled while the queue holds one entry. Under `reject` the second send is enabled, leaves the queue unchanged and its step records a send record with outcome `rejected`. Under delivery `at-least-once`, `duplicate` is enabled when capacity admits it and `lose` never is; under `at-most-once`, `lose` is enabled and `duplicate` never is. An `unordered` channel holding two distinct payloads gives two `receive` steps; a `fifo` channel gives one, for the head. | Test (TC-651) |
| FR-206-AC-5 | A `choice` whose guard reads an earlier binder, a `repeat` and a `check` add no step and no position. For `repeat R maximum 2 { attempt X }` with guard `true` and an `exhausted` control `attempt Z`, where `X` and `Z` are always enabled: the thread rests at `X`, takes `X`, rests at `X` again, takes `X` a second time, and then rests at `Z`; every behaviour takes `X` exactly twice, and `Z` is enabled in no state before the second `X`. With the `exhausted` control replaced by a following sibling `attempt W`, the thread rests at `W` after the second `X`. A `check` whose value is false leaves its thread resting there, with no enabled step for it, in every later state. An `await` with a timeout control gives `timeout(a)` at every state where its thread waits, and the matching event node's step settles the owner into `then`. For a `repeat` with no maximum and no invariant or variant whose guard is `true`, whose body is `attempt X` and whose `exhausted` control is `attempt Z`: the thread rests at `X` again after every `X`, and no reachable state has the thread resting at `Z`. | Test (TC-651) |
| FR-206-AC-6 | Two branches, `a` one always-enabled attempt and `b` a `sequence` of two always-enabled attempts, joined `any … outstanding continue`, then `finish` with constraint `true`: in a state where the root rests at `finish` and `b` is still `running`, `finish` is not enabled; once `b` completes, `finish` is enabled and its step marks the instance finished. | Test (TC-651) |
| FR-206-AC-7 | Over a `fifo` channel `ch` of capacity 2, each `send` binds its binder to the payload and records a send record `{channel, payload, outcome, displaced}` with `channel` in the qualified name. On an empty queue the outcome is `accepted` and `displaced` is none. With the queue holding `P1` then `P2`, `overflow reject` gives `rejected` and `overflow loss new` gives `lost`, each leaving the queue `[P1, P2]`; `overflow loss head` gives `accepted` with `displaced` `P1` and the queue `[P2, new]`; `overflow loss tail` gives `accepted` with `displaced` `P2` and the queue `[P1, new]`. | Test (TC-651) |
| FR-206-AC-8 | A thread resting at `fence F ordering seq_cst;` has one `fence` step, which changes no model state and moves the thread to its next sibling; under `sc` it is enabled in every state. Under `tso` the `seq_cst` fence is enabled exactly when its thread's buffer is empty, and an `acquire` fence is enabled in every state. Two branches that each hold a fence reach no deadlock under `sc` that the same protocol without the fences does not reach. | Test (TC-651) |
| FR-206-AC-9 | `parallel Outer { branch a attempt Fast; branch b sequence { parallel Inner { branch x attempt X1; branch y attempt Y1 } join any [x, y] outstanding continue; attempt After } } join any [a] outstanding cancel`, with every attempt always enabled: in a state where `a` has completed, `b` rests at `Inner`'s join and `x` and `y` are both `running`, the `join(Outer)` step makes `b`, `x` and `y` `cancelled`, settles and removes `Inner`'s instance, and in no later state does any of them take a step; `Y1` and `After` are enabled in no state after that join. | Test (TC-651) |
| FR-206-AC-10 | `run sequence Main { parallel P { branch left attempt A as (a); branch right attempt B } join all; effect E of Main::P::left::A as (e) { true } }`, with `A` and `B` always enabled: at the state after `join(P)`, `event(E)` is enabled and the root thread's environment holds `A`'s binder, added by the join. | Test (TC-651) |
| FR-206-AC-11 | Three branches `a`, `b` and `c`, each one always-enabled attempt, joined `join predicate(f) [c, a] outstanding cancel` with `function f using v(x: Boolean, y: Boolean): Boolean pure { x and not y }`: `f` receives `a`'s disposition first and `c`'s second, so `join(P)` is enabled in a state where `a` has completed and `c` is `running`, whatever `b` is, is not enabled where only `c` has completed, and is not enabled where both have; its step makes every branch thread still `running` `cancelled`. The same protocol written `[a, c]` reaches the same states and the same transitions. | Test (TC-651) |
| FR-206-AC-12 | Over an `unordered` channel `ch` of capacity 2 holding `P1` sent before `P2`, a third `send` of `P3` under `overflow loss head` is enabled, gives outcome `accepted` with `displaced` `P1`, and leaves `P2` and `P3` queued; under `overflow loss tail` it gives `accepted` with `displaced` `P2` and leaves `P1` and `P3` queued. In both, the protocol is explored rather than refused as unsupported, and each queued entry is still deliverable to a matching `receive`. The same sends made in the order `P2` then `P1` displace `P2` under `loss head` and `P1` under `loss tail`. With capacity 3 under `loss head` and the queue `[A, B, A]` in send order, the two `receive` steps of `A` reach the two states `[B, A]` and `[A, B]`. Under delivery `at-least-once`, capacity 3 and `loss tail`, with `P1` then `P2` queued, a `duplicate` of `P1` followed by a send of `P3` displaces the duplicate copy of `P1`, leaving `[P1, P2, P3]`; under `loss head` the same sequence displaces the original `P1`, leaving `[P2, P1, P3]`. | Test (TC-651) |
| FR-206-AC-13 | Over the FR-218-AC-45 role clause from an `M::Actor` with `ready = false`, the reachable graph has a `recommend` step at `Advise` whose transition carries a `recommendation` naming `Advise`, `Auditor` and `M::Actor::op` with its receiver and empty arguments, and every successor of a step at `Advise` or at the `receive` to `Auditor` has the predecessor's `semantic` key member and compensation registrations; an `attempt` by another role in the same clause, over an operation writing `ready`, reaches a state with `ready = true`. A run of a clause holding an `attempt` with `boundary` `observe-only` refuses before the first step with the FR-218-AC-46 refusal at the attempt, and a clause of `receive`, `check` and `recommend` only runs with every step keeping the model state. | Test (TC-2990) |
| FR-206-AC-14 | A send and a domain event with fields `part`, `workItems`, `ok` and `free`, constrained by `r.part = input.code and r.part <= seed.part and r.workItems <= 1 and r.ok and r.workItems != 0`, each construct four records when `input.code` is 1, `seed.part` is 2, `part` and `workItems` range over `0..3` and `ok` and `free` are Boolean. Two successors survive, in the order of whole domain enumeration. Each expansion completes at a candidate bound of four and stops at three, on both the source and admitted package routes. | Test |
| FR-206-AC-15 | When a constraint starts with a lookup that is undefined on candidates whose integer field is zero, a following equality on that field does not exclude those candidates. On source and package the expansion reports the same findings and retains the same successor order as whole domain enumeration. With the equality first and excluding zero, evaluation skips the lookup for those candidates and produces no finding. | Test |
| FR-206-AC-16 | The parts-saga example's `saga-deadlock-free` analyze request, with guarded messages and `PartId` ranging from 0 to 100,000, completes and reports `proved` at the published default limits. | Test |
| FR-206-AC-17 | With the queue for part 1 full under `overflow block`, a waiting send constrained to that part, work items 0 or 1 and `ok = true` completes its diagnosis at four constructed records and stops at three. It reports `full-queue` when a record satisfies the remaining predicate and `constraint` when the remaining predicate excludes all four. This holds for source and admitted package execution. | Test |

## Dependencies

- ADR-027 §2.1 FO-1 and FO-2, §1 PS-6, §2.2 ST-1 to ST-10, ST-19 and "Waiting", §2.3 AT-1
  to AT-3, §2.5 SE-5 (fences).
- [FR-120](FR-120-simulate-a-checked-package-s-state-family.md) (the one
  application rule), [FR-114](FR-114-bind-a-protocol-attempt-to-its-operation-frame.md)
  (an attempt's operation and contracts), FR-205 (state), FR-215 (memory
  model seam), FR-218 (checked constructs), FR-262 (the evaluator a predicate
  join's function runs on), FR-127 (the refuted settlement of an undefined
  evaluation).
- FSpec owns the step kinds, their enabledness and effects, folding and
  atomicity, and the untimed reading of `await` (ADR-027 QS-2): FSpec
  FR-426, over FR-052, FR-053, FR-170 and FR-171.

## References

- Owning ticket: Linear QSL-396. FSpec half: FSpec FR-426 (Linear STD-140).
