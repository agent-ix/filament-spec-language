---
id: FR-245
title: "Check a zone certificate in the qualified core"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-026
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-026
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-013
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-014
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-098
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-235
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-238
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-244
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-120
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
# FR-245: Check a zone certificate in the qualified core

## Description

`fsl_replay::check_zone_certificate`, a layer-6 facade entry beside
`replay_model_trace`, SHALL verify a zone certificate with its own DBM code
in exact arithmetic, reading nothing from the search but the certificate
(ADR-026 CF-3, CF-4, CF-6). It is the in-core certificate checker through
which a zone-engine proof enters the qualified core. A checked zone proof
is certified after this checker accepts its certificate. Ordinary zone
execution under ADR-029 returns the native verdict without building or
checking the certificate and marks any proof uncertified.

## Use case

An assessor qualifies only the core. A zone-engine proof reaches a
qualified verdict because the core recompiles the package, recomputes
every successor of every certificate node and checks every coverage and
component reason itself.

## Inputs

```rust
pub fn check_zone_certificate(
    request: ReplayRequest<'_>,            // FR-098: package, byte provision, limits
    item: &ObligationIdentity,
    certificate: &ZoneCertificate,         // FR-244
    limits: CertificateCheckLimits,
    cancel: &Cancel,                       // FR-276
) -> Result<CertificateVerdict, CertificateRefusal>;

pub struct CertificateCheckLimits {
    pub max_certificate_edges: u64,   // default 16_777_216 (2^24)
    pub max_certificate_bytes: u64,   // default 1_073_741_824 (2^30)
}
```

## Outputs

- `CertificateVerdict::Accepted`, `Rejected(CertificateRejection)` naming
  the first failing rule and its node, edge, component, initial discrete
  state or member, or `Stopped(IncompleteCause, CertificateLimit)`.
- `CertificateRefusal` for a request that FR-098's package rules refuse.

The checker uses FR-338's `CertificateRejection{rule, at}` with FR-338's
`InitialMissing`, `SuccessorMissing`, `BadState`, `BackwardEdge` and
`WitnessFails`, FR-163's `Malformed` and its own `NonZenoMismatch` (written `non-zeno-mismatch`, FSpec FR-418). FR-338's `CertificateLocus` gains
`ZoneNode { node: u64 }`, `ZoneEdge { edge: u64, verdict: Option<FailedStep> }` and
`ZoneComponent { component: u64 }`, positions in `nodes` and `edges` and a
component index; `verdict` is FR-149's failing `check_step` verdict, held for
`StepFails` and absent for every other rule. The checker also uses FR-169's
`ModelState` for the initial discrete state's state key and FR-163's
`CertificateMember`. FSpec FR-331 writes them as its zone node, zone edge,
zone edge step (`{edge, verdict}`), zone component, State and certificate
member forms; the member `lu_bounds` is written `bounds`.

| Failure | `rule` | `at` |
| --- | --- | --- |
| A required member is absent: `components` for a CF-2 form, `divergence` for the time-lock-freedom item, `positions` or `refinement` for a refinement form, `admitted` for any item other than a state-graph item; or `admitted` is present on a state-graph item's certificate | `Malformed` | `CertificateMember` naming it |
| In a refinement form, for a concrete initial state `i`, `check_initial` yields another position than its initial node lists, or it passes and that node is marked `locked`, or it fails (as `InitialNotAbstract`) and that node is not a `locked` entry node with the reserved index `positions.len()` | `InitialMismatch` | `ZoneNode` of the initial node of `i` |
| In a refinement form, `check_step` fails (`Fails`, `Undefined` or `Undetermined`) on an edge whose target is not a `locked` entry node | `StepFails` | `ZoneEdge` of that edge, with the failing verdict as FR-149's locus carries it |
| In a refinement form, a passing edge's target position or `taken` differs from what `check_step` yields, or an edge leaves the locked region for a positioned node | `PostDiffers` | `ZoneEdge` of that edge |
| In a refinement form, the edge into a `locked` entry node does not carry `Taken::Failing`, or an edge carries `Taken::Failing` that `check_step` passes or whose target is not a `locked` entry node, or an edge inside the locked region does not carry `None` | `PostDiffers` | `ZoneEdge` of that edge |
| In a refinement form over a timed abstract model, `candidate_blocks` is absent, has another length than the position's abstract states, or is unsorted by (state key, block key); or it is present over an untimed abstract model | `Malformed` | `CertificateMember("positions")` |
| The certificate's LU bounds are below the bounds the checker computes | `Malformed` | `CertificateMember("bounds")` |
| No node of the initial discrete state covers the initial symbolic state; in a refinement form, `initials[i]` does not cover concrete initial state `i`'s symbolic state, for any `i` | `InitialMissing` | `ModelState` of that initial discrete state |
| A node has no listed edge for an enabled identity, or a successor is not covered by its edge's named target | `SuccessorMissing` | `ZoneNode` of that node |
| An edge binding a clock place has no matching recomputed successor | `SuccessorsDiffer` | `ZoneEdge` of that edge |
| A node is bad and not marked `locked`, or a `locked` node reaches (itself included) a quiescent node or a node of a component with a cycle of positive total delay | `BadState` | `ZoneNode` of that node |
| An edge goes to a node of smaller component index | `BackwardEdge` | `ZoneEdge` of that edge |
| A component's stated reason does not hold | `WitnessFails` | `ZoneComponent` of that component |
| A liveness-product proof certificate's `non_zeno` differs from the value the checker recomputes, is absent, or is present on a certificate of another item | `NonZenoMismatch` | `CertificateMember("non_zeno")` |
| A node's divergence path is absent or does not end at a divergent target, or the `admitted` path does not start at the initial node (in a refinement form, at a positioned `initials[i]`), follow certificate edges and end at a quiescent node or a node of a component with a cycle of positive total delay | `WitnessFails` | `ZoneNode` of that node; for `admitted`, its last node |

## Behavior

- The checker SHALL recompile and check the source package by FR-098's rules
  on the source route. The checker SHALL rebuild the subject's `ModelSystem`
  from that checked package or, on the package route, from the admitted package.
- **Derived items.** On both routes the checker SHALL compare the
  certificate's full obligation with the independently supplied obligation.
  It SHALL also compare the kind named by that obligation with the requested
  item, `DeadlockFreedom` or `TimeLockFreedom`. These kinds need no authored
  claim occurrence. The checker SHALL resolve the requested timed model in
  its own subject and apply the same terminal and divergence rules on both
  routes. A package subject requires no source provision for these checks.
- **Refinement form.** For a certificate with `refinement` present
  (FR-244 "Refinement form") the checker SHALL recompile and check both
  packages by FR-098's rules, and replace the claim
  automaton and its badness test by `check_step` (FR-141) on each edge, its
  own code, run on the positions the certificate lists. It SHALL:
  - run `check_initial` on each concrete initial state `i`, in index order,
    against its initial node (`initials[i]`, FR-244), and reject
    `InitialMismatch` at the `ZoneNode` of that node unless either
    `check_initial` passes with exactly that node's position and the node is
    not `locked`, or `check_initial` fails and that node is a `locked` entry
    node with the reserved index `positions.len()`. ADR-026 TV-1 governs per
    initial state, exactly as it governs an edge: a failing `check_initial`
    at a time-locked initial node is the failing step of the empty prefix
    and is accepted as an edge into a `locked` entry node is, and the
    `locked` node's soundness is the `BadState` rule's (no quiescent node and
    no positive-delay cycle reachable from it, the node itself included), so a failing `check_initial`
    at a node that is not marked `locked` is rejected, and a `locked` mark on
    an initial node whose forward closure is not time-locked is rejected
    `BadState`. Another initial state's failure never decides this one;
  - run `check_step` on every edge out of a positioned node, in node then
    edge order, before the DBM checks of that node, and reject `StepFails`
    for `Fails`, `Undefined` and `Undetermined` unless the
    target is a `locked` entry node, `PostDiffers` when the target's
    position or the edge's `taken` differs from the yield; the failing edge into a `locked` entry node SHALL carry `Taken::Failing` and every edge inside the locked region `None`, a mismatch being `PostDiffers`;
  - propagate a `StepVerdict::Stopped` from `check_step` as `Stopped` with its
    original common limit or resource stop, settling V-7 and never rejecting
    the certificate; a reached value or storage bound is not an
    `Undetermined` or `StepFails` result;
  - take the locked region (FR-244 "Refinement form") on concrete steps
    only. A node carrying the reserved index `positions.len()` that is not
    in the locked region, or a locked entry node whose `locked` mark is
    absent, is judged by the rules above: the edge entering it is judged
    by `check_step` and the mark's absence gives `StepFails` at that edge;
    an initial entry node has no entering edge, so its absent mark gives
    `InitialMismatch` at its `ZoneNode`.
  Every other check below applies unchanged.
- The checker SHALL recompute every successor of every node by every
  enabled transition identity with DBM code separate from EN-6's. In a
  liveness product, with a declared fairness or without, it SHALL take an
  undefined reading, and every step after it, into a node of FR-244's
  reserved automaton state, and count that node in every automaton
  acceptance set.
- The checker SHALL check each of the following:
  - the listed edges cover every enabled identity from each node;
  - every edge binding a clock place matches a recomputed successor,
    including the complete object, field and resolved slot path in the
    source state, even when other edges already cover all successors;
  - each successor is covered by its named target under the aLU simulation
    with the certificate's LU bounds;
  - the certificate's LU bounds are at least the bounds the checker
    computes from the recompiled model and the claim automaton, built by
    `fsl-eval`'s property-automaton translation (ADR-018 LA-5);
  - for a dense liveness product, the last clock's lower LU bound SHALL
    be at least the scale factor (one model-time unit), and its upper
    bound SHALL be at least its lower bound. The checker SHALL use that
    lower bound as the auxiliary divergence reset threshold when it
    independently computes successors and checks witness paths;
  - the initial symbolic state is covered by the named initial node; in a refinement form, each concrete initial state `i`'s symbolic state is covered by `initials[i]`;
    - no node is bad unless it is marked `locked`, and from each `locked`
    node no quiescent node and no node of a component with a cycle of
    positive total delay is reachable over certificate edges;
  - every edge respects the component numbering, and each component's
    stated reason holds;
  - for the time-lock-freedom item, each node's divergence path exists in
    the certificate and ends at a divergent target;
  - for a proof of an item decided on a liveness product, other than a
    TT-1 or TT-2 claim (FSpec FR-416 "Non-Zeno premise"), the certificate
    carries `non_zeno` (FSpec FR-418), and its value is the one the checker
    recomputes: `Assumed` exactly when some component of its own recomputed
    graph holds a cycle, a node of every acceptance set other than the
    divergence set and passes the fairness filter, else `NotRequired`; a
    certificate of any other item carries no `non_zeno`. A differing, absent
    or unexpected value is rejected `NonZenoMismatch` at
    `CertificateMember{non_zeno}`, checked after the nodes, so a proof's
    `non_zeno` is certified with its verdict (FR-235);
  - the `admitted` path starts at the initial node (in a refinement form, at any positioned `initials[i]`, so a locked `initials[0]` does not decide it), follows certificate
    edges, and ends at a quiescent node or at a node of a component with a
    cycle of positive total delay (ADR-026 TD-6). This check applies to
    every certificate except a state-graph item's. The cycle must support
    unbounded elapsed time along repeated nonempty whole laps from the zone
    its witness path actually reaches. One positive iteration and infinite
    repetition separately do not establish this. Several short laps may
    accumulate one scaled time unit; unbounded unreset clock drift is allowed.
- **State-graph form.** For the certificate of a `possible`,
  `always possible` or `unique path` item (FR-244 "State-graph form"; the
  item named by the obligation identity is a `claim`/`state_graph` node),
  the checker SHALL check the reachability part, and for `always possible`
  the `state_graph` part, and SHALL NOT require a time-divergent witness: it
  SHALL accept a certificate whose reachable graph holds no quiescent node
  and no cycle of positive total delay, a Zeno-only graph, when every other
  rule holds. The claim certifies the reachable timed graph and does not
  depend on time divergence (FSpec FR-712). An `admitted` member on such a
  certificate is rejected `Malformed`, so a state-graph certificate has one
  canonical form.
- The checker SHALL check the `Malformed` members first, then the initial
  coverage, then the nodes in node order, and SHALL return `Rejected` with
  the rule and locus the table above gives the first failure.
- The checker SHALL reject `Malformed` at its node a node zone that is not
  its own shortest-path closure, after the obligation refusal and the certificate
  budgets are applied. The edge budget counts edges only (AC-14, AC-15).
- The checker SHALL run under `CertificateCheckLimits` and FR-276's
  `Cancel` handle; reaching a certificate edge or byte limit SHALL return
  `Stopped` naming the limit, its value and its setting. A `check_step` value,
  storage or discrete search limit SHALL retain its common typed stop record.
  The caller's finite R5 deadline is delivered through `Cancel`; expiry SHALL
  return `Stopped` with the common stop record of cause `deadline` (FR-286),
  at whichever step of the check it is observed, and settle V-7.
- The checker's Kani harnesses SHALL prove its DBM operations free of
  overflow and in agreement with a reference implementation on bounded
  dimensions.
- **Verdict fit.** `Accepted` SHALL let the item settle
  `Proved{basis: ZoneCertified, certification: Certified}`; `Rejected` SHALL settle it
  `inconclusive`, `CertificateRejected`; `Stopped` SHALL settle it V-7
  (FR-235).
- The checker SHALL read no path, environment variable, clock or search
  output beyond the certificate, and SHALL give the same verdict for the
  same inputs.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-245-AC-1 | FR-244-AC-1, AC-2 and AC-3's certificates are each `Accepted`. | Test (TC-700) |
| FR-245-AC-2 | Each tampering is `Rejected`, naming the failing part: one node removed; one target zone shrunk so it no longer covers its successor; one LU bound lowered below the computed bound; one edge pointing to a node of smaller component index; one component reason naming a fairness constraint that an edge inside it takes; one node replaced by a bad node; the `admitted` path cut so it ends at a node that is neither quiescent nor in a component with a positive-delay cycle. | Test (TC-700) |
| FR-245-AC-3 | AC-1's certificate checked with `max_certificate_edges` 1 returns `Stopped` naming the limit and the value 1. | Test (TC-700) |
| FR-245-AC-4 | The Kani harnesses for the checker's `close`, `constrain`, `reset`, `up`, `includes` and aLU test pass for dimension at most 3 with bounds in `[-8, 8]`, proving no overflow and agreement with the reference implementation. | Test (TC-700) |
| FR-245-AC-5 | FR-244-AC-4's certificate is `Accepted`; the same certificate with the `locked` mark removed is `Rejected` `BadState` at the bad node; a certificate for the variant in which `ping` resets `x` that marks `(B, x <= 1)` `locked` is `Rejected` `BadState` at that `locked` node, from which the `ping` cycle of positive total delay is reachable. | Test (TC-700) |
| FR-245-AC-6 | The checker's DBM code is separate from EN-6's: no crate of layers K to 6, SV or R, and no tool crate other than `xtask` or `fsl-inspect`, names `fsl-analyze` in its normal, dev or build dependencies, so `fsl-replay`'s checker cannot call the engine's DBM (ADR-026 CF-6). `xtask` is ADR-011 §6.1 build tooling outside the stage DAG; FR-489-AC-5 requires its normal dependency on `fsl-analyze` solely to assemble the production provider snapshot for the qualification CLI. `fsl-inspect` is layer P and legitimately depends on `fsl-analyze` to render its retained state-graph results. | Test (TC-700) |
| FR-245-AC-7 | Rejection rules and loci for AC-2's tamperings: the node removed rejects `SuccessorMissing` at the `ZoneNode` whose edge named it; the shrunk target, `SuccessorMissing` at the edge's source node; the lowered LU bound, `Malformed` at `CertificateMember("bounds")`; the backward edge, `BackwardEdge` at its `ZoneEdge`; the wrong component reason, `WitnessFails` at its `ZoneComponent`; the bad node, `BadState` at its `ZoneNode`; the cut `admitted` path, `WitnessFails` at its last node. A CF-2 certificate without `components` rejects `Malformed` at `CertificateMember("components")` before any successor is recomputed, and one whose initial node does not cover the initial symbolic state rejects `InitialMissing` at the `ModelState` of the initial discrete state. Each rejection is written with FSpec FR-331's rule spelling at its zone node, zone edge, zone edge step, zone component, State or certificate member form; a `StepFails` rejection is written at the zone edge step `{edge, verdict}`, `verdict` the failing `check_step` verdict. | Test (TC-1197) |
| FR-245-AC-8 | FR-244-AC-5's certificates are each `Accepted`. The refinement certificate of FR-430-AC-6 with the `locked` mark removed from the post-state of `undo` is `Rejected` `StepFails` at the `ZoneEdge` of the `undo` edge, written as the zone edge step `{edge, verdict}` with the failing verdict; the `TReq` certificate with `positions` removed is `Rejected` `Malformed` at `CertificateMember("positions")` before any successor is recomputed; FR-430-AC-7's refinement (abstract initial `sent` true, so the half is `Violated`) with a forged certificate whose initial node lists the abstract state `sent` false (and carries no `locked` mark) is `Rejected` `InitialMismatch` at the initial `ZoneNode`; the `TReq` certificate with one edge's target position replaced, or one `taken` changed to `Stutter`, is `Rejected` `PostDiffers` at that `ZoneEdge`; the `HeavyEnq` refinement certificate checked with its required value above `value.integer_bits` stops with the common `StopRecord` at the first `check_step`, never `Rejected`; expiry of the finite caller deadline while checking returns `Stopped` with the common stop record of cause `deadline`, never `Rejected`; AC-7's `Undetermined` variants return `Undecided` from the engine and have no certificate to check. | Test (TC-700) |
| FR-245-AC-9 | Fixture `Init3`: abstract `Req` (`r.sent`, initial `false`; `send` sets it) refined by timed `TInit` (`time dense`; `r` with `sent: Bool`, `k: Int[0, 2]`, with three declared initial states by this fixture's own declaration, indices 0, 1, 2 having `k` 0, 1, 2, and initial `sent` `false` for `k` 0 and 2 and `true` for `k` 1; clock `x`; `send` with guard `x >= 1`, precondition `not self.sent and self.k <> 1`; time invariant `when self.k = 1 { x <= 0 }`; step map `send -> send`; mapping `sent -> sent`). Index 1 fails `check_initial` (`InitialNotAbstract{initial: 1}`) and is time-locked; indices 0 and 2 pass and diverge. EN-6 returns `Holds`; the certificate's `initials` has three nodes, index 1 a `locked` entry node with the reserved index, and the checker returns `Accepted` (`Proved`). Rejections, each at the initial `ZoneNode` of the named index: the `locked` mark removed from index 1, or added to index 0, is `InitialMismatch`; `initials[2]` replaced by a node that does not cover index 2's symbolic state is `InitialMissing` at that state's `ModelState`. In the variant fixture `Init3L` the invariant becomes `when self.k = 0 { x <= 0 }`, the `send` precondition `self.k <> 0` and initial `sent` `true` for `k` 0 and `false` for `k` 1 and 2, so index 0 is the locked one: the certificate is `Accepted` with `admitted` starting at `initials[1]`, and `admitted` starting at `initials[0]` is `WitnessFails`. The variant without the time invariant returns `Violated` from EN-6 with `InitialNotAbstract{initial: 1}` and an empty prefix; a forged `Holds` certificate marking its initial node `locked` is `BadState` at that node (a `locked` node reaches itself). Rejections use FSpec FR-331's rule spelling. | Test (TC-700) |
| FR-245-AC-10 | The certificates of FR-240-AC-1's response proof over `Rpc` with `T = 4 ms` and of its `reply` self-loop variant carry `non_zeno` `NotRequired` and `Assumed` and are `Accepted`; either with the value swapped or removed, and the time-lock-freedom certificate of `Rpc` given a `non_zeno`, is `Rejected` with `NonZenoMismatch` at `CertificateMember{non_zeno}`. | Test (TC-3021) |
| FR-245-AC-11 | FR-244-AC-7's `Replied` and `BackToIdle` certificates over the Zeno-only `Rpc` variant, whose reachable graph holds no quiescent node and no cycle of positive total delay, are each `Accepted`, and the items settle `certified`; either certificate given an `admitted` member is `Rejected` `Malformed` at `CertificateMember("admitted")`; FR-244-AC-1's `NoLateReply` certificate with `admitted` removed is `Rejected` `Malformed` at `CertificateMember("admitted")`. | Test (TC-3030) |
| FR-245-AC-12 | The refinement certificate of FR-430-AC-6 with the `taken` of the edge into the locked entry node changed from `Taken::Failing` to `None` is `Rejected` `PostDiffers` at that `ZoneEdge`; the same edge restored and an edge inside the locked region given `Taken::Failing` is `Rejected` `PostDiffers` at that edge; a `Taken::Failing` on a passing edge is `Rejected` `PostDiffers`; the unmodified certificate is `Accepted`. Over a timed abstract model, the certificate with `candidate_blocks` removed, of another length, or unsorted is `Rejected` `Malformed` at `CertificateMember("positions")`, and the same member over an untimed abstract model is `Rejected` the same way. | Test (TC-700) |
| FR-245-AC-13 | A `ZoneCertificate` over FR-239-AC-11's subject whose `phase = 1` node is not marked `locked` is rejected `BadState` at that node (ADR-018 UE-6). With that node `locked` and no time-divergent continuation from it, the checker reads it as AC-7's time-locked variant does and accepts it. | Test (TC-710) |
| FR-245-AC-14 | A stored zone is canonical exactly when it is its own shortest-path closure: a hand-closed matrix is, the same matrix with an implied bound missing or loosened is not, and a matrix of the wrong cell count is not. A certificate whose last node zone is stored unclosed is `Rejected` `Malformed` at that node. Checked for another item's obligation it is refused as that item's stale obligation, and with `max_certificate_edges` 1 or `max_certificate_bytes` 1 it stops at that limit, not as malformed. | Test |
| FR-245-AC-15 | An honest certificate checked with `max_certificate_edges` equal to exactly its edge count is `Accepted`. | Test |
| FR-245-AC-16 | For a shared source refinement, the checker admits the byte provisions and checks the abstract identity and equality rows against the admitted tables before opening either model. A foreign, missing, duplicate or contradictory join, an unknown node or a mismatched occurrence refuses the request. The checker accepts a swap of two valid source-record keys that the bytes cannot distinguish. Both models use the checker’s own checked declarations, including the untimed side of a mixed timed and untimed package. | Test |
| FR-245-AC-17 | On both the source and admitted package routes, a deadlock-freedom certificate over FR-239-AC-17's reachable terminal state is rejected `BadState` when a terminal declaration is undefined and none intends the state. An unknown declaration with no true sibling refuses `Undecided`. If terminal-predicate evaluation reaches its caller-owned value or storage bound, the checker returns `Stopped` with the originating typed stop record; it does not convert the stop to `NativeConstruction` or a certificate rejection. The corresponding intended-terminal control is accepted. | Test |
| FR-245-AC-18 | Before exploring any state-graph form, the checker applies FR-125's instance admission order to its own subject: RequiresBound, NoInitialState, conflicting identity, then NoInstance. A claim without an `over` parameter still refuses `Vacuous(NoInitialState)` for an empty initial list. An honest certificate cannot replace an empty request scope. State-graph certificates retain AC-11's exemption from divergence. | Test |
| FR-245-AC-19 | On both routes, with no source provision on the package route, the checker accepts a time-lock-freedom certificate with valid divergence witnesses. Removing `divergence` rejects it as `Malformed` at that member. Keeping the certificate and expected obligation equal but requesting the other derived kind refuses `IdentityMismatch` naming both kinds. A different expected obligation refuses `ObligationMismatch`. Requesting an absent timed model refuses `TimedSubject(NoTimedModel)`. | Test |
| FR-245-AC-20 | After reading the nested certificate of FR-244-AC-9, substituting the owner or changing slot `"2"` to `"0"` rejects `SuccessorsDiffer` at the changed edge. Appending the stale edge while leaving every original edge intact rejects at the appended edge. Bindings are checked in node order and then outgoing edge order. If an earlier node lacks successor coverage, `SuccessorMissing` at that node precedes a later node's stale binding. | Test |

## Dependencies

- ADR-026 §8.1 CF-1, CF-3, CF-4, CF-6, TD-6; ADR-011 §6.1 (layer 6) and E11; ADR-013
  O-09 and O-16; ADR-014 B-5.
- [FR-098](FR-098-execute-a-replay-request.md),
  [FR-235](FR-235-settle-a-timed-verdict-as-a-terminal-record.md),
  [FR-238](FR-238-represent-zones-as-difference-bound-matrices.md),
  [FR-244](FR-244-emit-a-zone-certificate-with-every-proof.md).

## References

- The qualified core and its certificate checkers: ADR-029 CB-2 and RU-2,
  Linear QSL-390.
- FSpec half: FSpec FR-418 (Linear STD-139) owns the certificate wire
  (ADR-026 OV-12).
- Muntac, a verified certificate checker for timed automata, 2025 (ADR-026
  References).
