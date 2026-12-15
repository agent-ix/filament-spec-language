---
id: FR-578
title: "Serve a linked protocol's step view and refinement witness record"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-004
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/ADR-027
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-036
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-148
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-205
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-574
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-147
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-530
    type: references
  - target: ix://agent-ix/filament-specification/FR-351
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-352
    type: references
---
# FR-578: Serve a linked protocol's step view and refinement witness record

## Description

FSL SHALL serve, for a protocol clause of a linked package, an exact step
view and a refinement view under the same `fsl-eval` protocol transition
system, and one FSpec FR-351 record type for a decisive protocol refinement
counterexample. A protocol-level refinement or composition decided outside
FSL (filament-protocol FR-301, FR-302) reads its systems and writes its
witness through them. FSL decides no protocol refinement or composition
here; FR-147 and FR-530 are unchanged.

## Inputs

- The linked `CheckedPackageV2` and the `protocol_clause` node id.
- The protocol subject: the in-process checked package with the request's
  bindings, as realizability takes it (FR-571).
- The caller's state limit.
- For refinement, the checked channel IDs the caller makes visible.
- For lifting and replay, stem and cycle edge indices and the caller's
  `max_steps` (`usize`). The first edge of the combined walk supplies
  the initial state through its source index. Replay also takes the
  claimed concrete transitions and their split.
- For the witness: the claim's assessed root (FR-574), the deciding
  element's checked node id and the zero-based trace position.

## Outputs

`fsl_analyze::protocol_analysis::protocol_step_view` returns `fsl_replay::ProtocolStepView::Steps`, holding:

- the number of states, with each state named by its discovery index;
- the initial states;
- the final states: states with no step that a terminal declaration
  intends (FR-124 `Intended`); any other state with no step is a deadlock;
- every step, each with its source and target states, its `StepKind`, the
  checked node of its control where it has one, the checked node of its
  channel for a `send` or `receive`, its binder record in FR-181 typed
  canonical bytes, and the exact `fsl-eval` transition;
- the assumptions: FR-148's assumption set, the derived scheduler and
  memory fairness and the operation fairness of each directly required
  temporal clause.

Or it returns `ProtocolStepView::Unsupported`, listing the constructs that
keep the view from being exact, with no steps.

`protocol_refinement_view` returns an opaque graph over the admitted
subject. It exposes the state count, initial and final indices, assumptions
and ordered edges. An edge gives its source index, target index and label
only. Lifting returns the concrete transitions of the stem and one cycle,
with the split expressed as the number of stem transitions. Verification
checks that concrete walk against the same graph and admitted system.

`fsl_replay::RefinementWitness` is the FR-351 record of the protocol family:
the deciding node's canonical text, the assessed root's value path with no
steps, and the trace position, with no quantifier and no index. It is the
same record ADR-036 PA-24 writes on `native-run-result/2`, written by the
same writer, with its RFC 8785 bytes and a strict reader.

## Behavior

- Both views shall take every step from the `fsl-eval` protocol system's
  successors. The caller selects visibility and decides refinement or
  composition. The exact view retains concrete state keys and transitions.
- The view shall list the constructs `fsl-eval` steps only up to a bound
  or not at all, in this order: an `activation on each` clause, each
  replicated role in view order, then a construct the protocol system
  refuses with `unsupported_construct`. When any is listed, the view returns
  no steps.
- The view shall refuse, rather than truncate, a protocol whose
  exploration reaches more than the state limit, or whose state is cut by
  the memory or live-instance bound. It shall also refuse a protocol whose
  reached state has any undetermined finding (an undetermined invariant,
  contract or protocol expression, or a weak-access shape) or an
  undetermined terminal class, whatever other findings the state has.
- The view shall refuse a step whose control or channel the linked package
  does not hold under exactly one name.
- The witness reader shall refuse a record outside the protocol family's
  closed shape, and bytes that are not already canonical, rather than
  repair them (FSpec FR-351-AC-5).

### Refinement view

Apply the same linked-name checks, admission, unsupported constructs,
intended terminals, cuts and undetermined refusals as for the exact view,
including on hidden steps. A send or receive on a visible checked channel
has label `Send` or `Receive` with that channel ID. Every other edge has
label `Internal`. This observer reads no message, delivery or effect
identity. FR-148 assumptions and fairness rows pass through unchanged.

For SC, TSO and RA, identify states by full FR-205 cycle-key bytes under
that observer. Preserve the complete memory state. Discover initial states
then expand the first concrete state of each class in FIFO discovery order.
Keep one edge per successor in system order, including parallel edges and
internal self-loops. An already indexed key consumes no new state. Refuse
the first new key beyond the caller's limit with `StateLimit` naming that
limit. No stop returns a partial graph.

### Concrete paths

The supplied stem may be empty. Its end is the entry of a nonempty,
all-internal cycle. The indices must describe a connected walk from an
actual initial state back to that entry. A synthetic initial root belongs
to the consumer. Before expansion, check the sum of the stem and cycle
lengths without wrapping, and on replay also check the offered concrete
run length. A sum that overflows or a length greater than `max_steps`
refuses with `StepLimit { max_steps }`. Equality is allowed. Repeated visits
count as steps even when they add no states. This bound is independent of
graph size and the consumer's product-state limit.

Starting at the concrete initial state, expand the current concrete state
at every position. To lift, take the first successor with the requested
label and full target cycle key.

Replay from the actual initial state, expanding afresh at every step.
One enabled successor must match the offered transition identity and
all its evidence. Compare the presence and value of the send record,
memory component and finished recovery summary, and the presence and
FR-181 typed canonical bytes of the binder record under the admitted
system. Take the checked names, projected label, reached state and full
indexed target cycle key from that same successor. Any enabled alternative
matching the complete edge with its own evidence is valid. Compare the
full cycle keys at cycle entry and exit independently.

Within the bound, `InvalidPath` covers a non-initial start, disconnected
or out-of-range edges, an empty, visible or open cycle, a missing match
or a disabled concrete transition. Missing or altered evidence gives
`InvalidPath` even when the identity matches. Replay also returns `InvalidPath` when
the supplied run length differs from the edge count or its split differs
from the stem length, including a split outside the run. Propagate a
system stop as `Exploration(StepViewRefusal)`, including encoding and
expansion errors, cuts and undetermined results. No refusal yields a
partial walk or successful verification.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-578-AC-1 | For a protocol of sends, receives and a choice, every step of the view carries its kind; a checked node exactly when its transition names a control (the `finish` member for a `finish` step); a channel node exactly for a `send` or `receive`; and its own binder record, absent for a step with no record binder such as a `parallel` fork. The steps out of an initial state equal the `fsl-eval` system's successors of that state, in order, and two views of one subject are equal. | Test (TC-1422) |
| FR-578-AC-2 | The view's final states are non-empty for a protocol that finishes, no step leaves a final state, and the view's assumptions equal the protocol system's FR-148 assumption set. | Test (TC-1422) |
| FR-578-AC-3 | A protocol activated `on each`, a protocol with a replicated role, and a protocol whose step binder `fsl-eval` cannot enumerate each return `Unsupported` naming the clause, the role, or the `fsl-eval` construct, with no steps. | Test (TC-1422) |
| FR-578-AC-4 | A view whose state limit is one below the protocol's reachable state count is refused `StateLimit` naming the limit, and the same protocol at its reachable state count is a view. | Test (TC-1422) |
| FR-578-AC-5 | A refinement witness built for a node and trace position is the same record, on the wire, as the realizability FR-351 record for that node and position. Its bytes read back to an equal witness, carry the node's canonical text and the decimal position, and a different position is a different record. | Test (TC-1423) |
| FR-578-AC-6 | The witness reader refuses non-canonical spacing, a leading-zero trace position, an added `index` member, an absent `trace_position`, and a deciding element that is not a node id's canonical text. | Test (TC-1423) |
| FR-578-AC-7 | A protocol whose reached state has an undetermined finding is refused `Undetermined` naming the state; a protocol under `tso` whose store buffer the default memory bound cuts is refused `Cut`; and a protocol with two controls of one name is refused `UnnamedNode` naming the step's path. | Test (TC-1422) |
| FR-578-AC-8 | The refinement view matches the ordered projection of system successors under FR-205, with the same finality, assumptions and refusal checks as the exact view. TC-1422's narrow and spinning subjects yield 8 states with 10 edges and 11 states with 14 edges respectively at their state limits, and refuse with `StateLimit` one state below. | Test (TC-1422) |
| FR-578-AC-9 | Lifting the spinning subject's hidden `Pick` cycle after a stem containing one completed round yields a concrete send and receive of ordinal 1, with the supplied split and equal entry and exit cycle keys. | Test (TC-1422) |
| FR-578-AC-10 | Replay accepts the lifted walk of AC-9. Removing only the hidden ordinal-1 send record with `carrying(None)` preserves transition identity but gives `InvalidPath`, as does substituting the consumed ordinal-0 send. Neither lifting nor replay accepts an invalid or overlong path. | Test (TC-1422) |

## Dependencies

- ADR-027 TS-1: the one protocol transition system.
- [FR-148](FR-148-decide-steps-against-an-abstract-protocol.md): the protocol system wrapper and its assumption set.
- [FR-205](FR-205-define-the-protocol-subject-and-its-state-key.md) defines the shared cycle key.
- [FR-574](FR-574-carry-the-separating-witness-record-on-a-decisive-protocol-counterexample.md) and ADR-036 PA-24: the protocol family's FR-351 record.
- FSpec FR-351, FR-352.

## References

- filament-protocol FR-301 and FR-302 are the consumers.
- QSL-1961.
