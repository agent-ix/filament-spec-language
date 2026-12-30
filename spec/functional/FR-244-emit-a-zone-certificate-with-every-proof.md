---
id: FR-244
title: "Emit a zone certificate when requested for a zone-engine proof"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-026
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-026
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-013
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-239
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-240
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-149
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-430
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-331
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-418
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-181
    type: depends_on
  - target: ix://agent-ix/filament-contract-ir/FR-070
    type: depends_on
---
# FR-244: Emit a zone certificate when requested for a zone-engine proof

## Description

When an EN-6 request explicitly asks for proof evidence, every `Holds`
outcome of its zone search SHALL carry a zone certificate built from the
retained symbolic graph, which a small checker verifies without trusting the
search (ADR-026 CF-1, CF-2, CF-5). Without that request, the exact completed
search settles its semantic result without writing a certificate or invoking
the checker. A safety form
carries a reachability certificate; a liveness form and the
time-lock-freedom item add a component numbering with each component's
reason. Every certificate carries the obligation identity of the item it
proves. Every certificate whose claim quantifies over time-divergent
behaviours (a temporal form, the deadlock-freedom item, the time-lock-freedom
item and a refinement half) carries a witness that the subject admits a
time-divergent behaviour (ADR-026 TD-6). The certificate of a state-graph
item (`possible`, `always possible`, `unique path`, FSpec FR-712) certifies
the reachable timed graph, whose claim does not depend on time divergence,
and carries no such witness. A timed refinement's safety half (FR-430) is such a
proof: its `Holds` carries the same certificate over the refinement product.

## Use case

An assessor may request a certificate so a small independent checker can
validate the search evidence. Without requested evidence, the exact completed
search still settles the semantic result.

## Inputs

- The retained symbolic graph, the LU bounds and the scale factor of a
  completed FR-239 or FR-240 run with no violation.

## Outputs

```rust
pub struct ZoneCertificate {
    pub obligation: ObligationIdentity,         // ADR-013 O-09
    pub scale: BigInt,                          // FR-238
    pub lu_bounds: Vec<LuBounds>,               // per discrete state and clock
        pub nodes: Vec<CertNode>,                   // (state key, automaton state, canonical Dbm, locked: bool)
    pub edges: Vec<CertEdge>,                   // (node, transition identity, target node)
    pub initials: Vec<NodeIndex>,               // nonempty: one initial node per initial state, in the subject's order (FSpec FR-418)
    pub components: Option<Vec<CertComponent>>, // CF-2 forms only
    pub divergence: Option<Vec<DivergenceWitness>>, // time-lock-freedom item only
    pub admitted: Option<DivergenceWitness>,    // TD-6 vacuity witness: every certificate except a state-graph item's, which has none
    pub refinement: Option<RefinementPart>,     // refinement form only
    pub state_graph: Option<StateGraphPart>,    // `always possible` proof over a timed subject only (FR-852)
}

pub struct StateGraphPart {                     // FSpec FR-418 `state_graph`, FSpec FR-712
    pub form: StateGraphFormKind,               // `always-possible`
    pub ef_nodes: Vec<NodeIndex>,               // positions in `nodes` of the nodes whose whole zone lies in E(P), ascending
}

pub struct RefinementPart {                     // FR-430
    pub refinement_node: NodeId,                // the refinement node's id (FSpec FR-418)
    pub concrete_package: PackageId,
    pub abstract_package: PackageId,
    pub positions: Vec<CertifiedPosition>,      // FR-149's type, unchanged; nonempty
    pub taken: Vec<Option<Taken>>,              // FR-141's Taken, one per entry of `edges`, in order; None for every edge inside the locked region (between locked nodes); the failing edge into the locked entry node carries `Taken::Failing` (FSpec FR-418 `{type: "failing"}`)
}
```

## Behavior

- **Reachability part.** For a TT-1, TT-2 or TT-3 item that declares no
  fairness, or a deadlock-freedom item, the certificate SHALL list nodes, each a discrete
  state key, a claim-automaton state and a canonical DBM, and for each node
  and each transition identity enabled from it one edge to a named target
  node whose zone covers the successor under the aLU simulation with the
  listed LU bounds. It SHALL name, in `initials`, the node that covers each initial
  state's initial symbolic state; `initials` is never empty and the
  certificate has no `initial` member (FSpec FR-418). No listed node SHALL be bad (a rejecting automaton state, or a deadlocked
  valuation for the deadlock-freedom item) unless it is marked `locked`.
- **Locked nodes.** For each violating symbolic state FR-239 continued past
  because its violating points are time-locked, the certificate SHALL list
  the violating part `Z ∩ Bad` as its own node marked `locked`, with its
  edges, so the certificate's edges from it cover its forward closure.
- **Büchi part.** For a TT-4 item, a claim that declares a fairness,
  whatever its form (FR-239), and the time-lock-freedom item, the
  engine SHALL give each node a component index such that every edge goes
  to a node of equal or greater index, and give each component its reason: the
  acceptance set it lacks (the divergence set included), or a weak
  fairness constraint enabled at every valuation of every node in it and
  taken by no edge inside it. A strong fairness constraint SHALL state its
  reason by a nested numbering of the component with the nodes that enable
  it removed.
- **Divergence observer.** In a dense liveness product, the last clock's
  lower LU bound SHALL carry its scaled reset threshold (FR-240). The
  upper LU bound SHALL be at least that threshold.
- **Undefined positions.** A node past an undefined reading (FR-239) that
  refutes nothing, either under a declared fairness or, with none, where no
  time-divergent behaviour passes the reading, SHALL carry the reserved
  automaton state `4294967295`, which names no claim automaton state. It is
  in every automaton acceptance set, so the component reasons show that no
  admitted behaviour passes through the reading.
- **Divergence part.** For the time-lock-freedom item, each node SHALL name
  a path in the certificate to a divergent target: a quiescent node, or a
  component that does not fail for want of the divergence set.
- **Admitted part.** Every certificate other than a state-graph item's SHALL carry `admitted`: a path of
  certificate edges from the node that covers the initial symbolic state
  (in a refinement form, from any positioned `initials[i]`, so
  a time-locked initial state does not decide it) to a quiescent node or to a node of a component with a cycle of positive
  total delay, so the proof is not vacuous (ADR-026 TD-6, CF-1).
- **State-graph form.** The certificate of a `possible`, `always possible`
  or `unique path` item over a timed subject (FR-852, FSpec FR-712) SHALL
  certify the reachable timed graph: its reachability part covers every
  reachable symbolic state, and, for `always possible`, `state_graph.ef_nodes`
  lists the nodes whose whole zone lies in `E(P)`, the valuations with a run
  to a `P` state; a node only part of whose zone lies in `E(P)` is not listed.
  The listing is not a proof by itself: FR-245's checker recomputes `E(P)`
  (FSpec FR-712). It SHALL carry no `admitted` member. The engine emits it whether or not the reachable graph holds a quiescent node or a
  cycle of positive total delay. These forms read reachable states and
  discrete step sequences of the timed state graph, and FSpec FR-712 defines
  that graph by reachability alone: a state reached only through zero-delay
  steps is reachable, so a graph whose every infinite path is Zeno still
  decides the claim. ADR-026 TD-6's vacuity concern is that a claim over
  time-divergent behaviours holds vacuously when none exists; a state-graph
  claim does not quantify over those behaviours, so requiring the witness
  would refuse a sound proof without protecting any verdict. A certificate
  whose claim depends on time divergence keeps the witness.
- **Refinement form.** For the safety half of a refinement whose concrete
  model is timed (FR-430), the certificate SHALL be this same
  `ZoneCertificate` with `refinement` present and the reachability part read
  over the refinement product, with these and only these differences:
  - a node's second component (`CertNode.automaton_state`, a `usize`) is an
    index into `refinement.positions` (FR-149's `CertifiedPosition`:
    concrete state key, history values, sorted abstract states) in place of
    a claim-automaton state. When the abstract model is timed (FSpec FR-740) each position also carries `candidate_blocks`, one canonical clock-block key per abstract state in the same order, the abstract states and blocks sorted by (state key, block key), so two candidates of one abstract state with different clock blocks are two entries; the member is absent for an untimed abstract model (FSpec FR-418 "Refinement part"). The **locked region** is the `locked` node
    entered by a failing step and every node reached from it over
    certificate edges; each of its nodes carries the reserved index
    `positions.len()`, which names no position, and only the entry node
    carries the `locked` mark. A concrete initial state whose `check_initial`
    fails and whose initial symbolic state has no point with a time-divergent
    continuation (ADR-026 TV-1, FR-430 "A failing initial state") is also an
    entry node: its initial node is a `locked` node with the reserved index,
    and the locked region is that node and every node reached from it;
  - every edge is a discrete step (a delay is never an edge), and no node is
    bad by an automaton state: instead, `check_step` (FR-141) SHALL pass on
    every edge between two positioned nodes, the target's position and the
    edge's `Taken` being those `check_step` yields, and the only edge it may
    fail on is an edge into a `locked` entry node, the post-state of the
    failing step (FR-430);
  - the initial node of each concrete initial state (`initials`,
    one per state in index order; a safety half with one initial state lists
    one) carries the position `check_initial` yields for that state, or is a
    `locked` entry node when `check_initial` fails and the state is
    time-locked, each such node's zone covers that state's initial symbolic
    state (FR-245 `InitialMissing`), and no certificate edge may leave the locked
    region for a positioned node;
  - `refinement_node`, `concrete_package` and `abstract_package` SHALL be those
    of the item, as FR-149 requires of its certificate;
  - edges inside the locked region are concrete steps only, are not judged by
    `check_step` and carry `taken` `None`; the failing edge into the locked entry node, the undelayed failing edge of FSpec FR-740 (its `check_step` verdict is a failure at every point of the source zone, so no yielded `Taken` exists), carries `Taken::Failing`, serialized as `{type: "failing"}` and distinct from `None`. `taken` is serialized with the edges in canonical edge order, one entry per edge, `None` as an absent value, so equal runs give byte-equal bytes.
  The certificate has no other new member, and the obligation identity is
  the refinement item's.
- The certificate SHALL carry the obligation identity of the item, the
  structural identity that binds it to the exact subject and claim.
- The certificate SHALL be canonical: nodes in discovery order, edges in
  canonical transition order, so equal runs give byte-equal certificates.

For a source operation, the certificate codec SHALL use parameter declaration
order (FSpec FR-181). Only a direct `Clock` parameter binds a `clock_place`
(FSpec FR-418-AC-23). The writer and reader SHALL use inverse directions of
the checked operation's parameter map between this order and the evaluator's
data arguments followed by places. A `Reference<Clock>` remains a data
argument. Both the native and reference-bearing codecs preserve the original
object, field and ordered path. An operation URI identifies one original
declaration. Repeated inheritance of that declaration preserves its
signature. Distinct packages declaring the same URI make it ambiguous,
so the codec SHALL refuse it before binding arguments.

## Shared runtime

Zone search SHALL establish its reachability or liveness conditions before ordinary settlement. Certificate construction for independent checking and artifact publication follow the requested verification choices. See [FR-127-AC-22](./FR-127-settle-a-model-check-verdict-as-a-terminal-record.md).

## Acceptance Criteria

Certificate assertions below apply only when the request explicitly selects
evidence writing and/or checking as applicable.

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-244-AC-1 | `NoLateReply` over `Rpc` with `T = 4 ms`, run on the zone search, returns a certificate with a reachability part, no components, every edge's target zone covering its successor, an `admitted` path from the initial node to a quiescent node (`Idle`), and the item's obligation identity; FR-245 accepts it. | Test (TC-699) |
| FR-244-AC-2 | FR-240-AC-1's liveness proof returns a certificate with components in which every edge respects the numbering and each component names its reason; FR-240-AC-2's fair proof names `fair weak serve` as the reason of the component that holds the `idle` loop. | Test (TC-699) |
| FR-244-AC-3 | The time-lock-freedom item over the unmodified `Rpc` returns a certificate whose divergence part names, for every node, a path to a quiescent node. Two runs give byte-equal certificates. | Test (TC-699) |
| FR-244-AC-4 | Over a `Lock` model (one object with `phase: {A, B}` and a clock `x` never reset; `go` moves `A` to `B` with no guard; `time invariant when phase = B { x <= 1 ms }`; `ping`, enabled in `B`, changes no data field), `always holds(c.phase = A)` is proved, and its certificate lists the node `(B, x <= 1)` marked `locked`, with `ping` edges that stay in `B` and reach no quiescent node and no cycle of positive total delay. | Test (TC-699) |
| FR-244-AC-5 | The safety half of FR-430-AC-1's `TReq` refinement returns a certificate with `refinement` present, each node's second component an index into `positions`, every edge a discrete `send` step, an `admitted` path, and the refinement item's obligation identity; FR-245 accepts it. FR-430-AC-6's `Holds` certificate lists the post-state of `undo` as a `locked` node with no position, entered by the failing `undo` edge. Two runs give byte-equal certificates. | Test (TC-699) |
| FR-244-AC-6 | The certificate of FR-245-AC-9's `Init3` refinement has `initials` of length 3; the initial node of index 1 is a `locked` node with the reserved index and no position, the other two initial nodes carry positions, and two runs give byte-equal certificates. A refinement-form certificate of one initial state lists `initials` of length 1. | Test (TC-699) |
| FR-244-AC-7 | Over the Zeno-only variant of FR-852's `Rpc` subject (time invariant `x <= 0 ms` at every state, `reply` guarded by `x >= 0 ms`, so no positive delay is ever admissible and the only infinite path is the zero-delay `send`, `reply`, `reset` cycle), `possible Replied` and `always possible BackToIdle` each settle `proved` with a certificate that has no `admitted` member, whose reachability part covers the three reachable phases, and, for `BackToIdle`, a `state_graph` part listing the `EF P` zones; `temporal NoLateReply` over the same subject still settles `inconclusive` `NoAdmittedBehaviour` and emits no certificate. | Test (TC-3030) |
| FR-244-AC-8 | The certificate of a timed refinement whose `check_step` fails at every point of a source zone, the post-state being a time-locked entry node, writes that edge with `taken` `Taken::Failing` (`{type: "failing"}`) and every edge inside the locked region with `None`; the byte serialization of the two differs, and an emitter that writes `None` for the failing edge into the entry is a defect. Over a timed abstract model with a hidden field whose two candidates of one abstract state have different clock blocks, a position lists both with their blocks in `candidate_blocks`, sorted by (state key, block key); an untimed abstract model carries no `candidate_blocks`. | Test (TC-699) |
| FR-244-AC-9 | With parameters `Clock`, `Boolean`, `Reference<Clock>`, the place is first. With `Boolean`, `Clock`, `Reference<Clock>`, it is second. Reading restores the original evaluator arguments. Both codecs round-trip a direct field and a nested place with ordered slots `"2"`, `"0"`. The reader refuses data-first order and a place at either data parameter at the first mismatched argument. Two distinct packages supplying one operation URI refuse in either order. Repeated applications of one inherited declaration retain its signature. | Test |

## Dependencies

- ADR-026 §8.1 CF-1, CF-2, CF-5, TD-6; ADR-013 O-09.
- [FR-239](FR-239-check-a-timed-claim-by-symbolic-zone-search.md),
  [FR-240](FR-240-decide-timed-liveness-and-time-lock-freedom-on-the-symbolic-graph.md).

## References

- FSpec half: FSpec FR-418 (Linear STD-139) owns the zone certificate wire
  and its place in FSpec FR-331 (ADR-026 OV-12).
- S. Wimmer and J. von Mutius, 2020; S. Wimmer, F. Herbreteau and J. van de
  Pol, 2020 (ADR-026 References).
