---
id: FR-170
title: "Replay state-graph evidence through ModelSystem"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-020
    type: implements
  - target: ix://agent-ix/filament-spec-language/US-010
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-013
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-018
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-022
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-070
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-072
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-098
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-101
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-120
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-128
    type: depends_on
---
# FR-170: Replay state-graph evidence through ModelSystem

## Description

FSL SHALL replay state-graph evidence through `fsl-replay`'s replay facade
(FR-098, ADR-029 CB-2) at ADR-011 E9: `fsl_replay::replay_model_graph` takes FR-098's
request with the subject's inputs and a `GraphEvidenceEnvelope` carried by
`ReplaySource::ModelGraph` (ADR-022 GX-1). The envelope's checked claim
occurrence and obligation identity select the claim; the request has no
generic replay target for this source arm. It re-executes
each recorded path through FR-120's `ModelSystem` with FR-101 `replay` and
evaluates the claim's predicates on the replayed states (ADR-022 GX-2 to
GX-4). For a trap it explores the trap's forward closure again, so it trusts
no engine claim about what the trap reaches. Replay needs no model checker,
no sampler and no solver.

## Use case

An auditor with the source and the initial snapshots replays a `proved`
`possible` claim: each witness path re-executes and ends where the target
holds. They replay a `refuted` `always possible` claim: the path to the trap
re-executes, and a fresh exploration from the trap finds no target state.
Evidence edited by hand, or produced by an engine that disagrees with the
evaluator, does not count.

## Inputs

- FR-098's request: package reference, byte provision (the subject's
  initial snapshot documents by their `identity`) and limits, with the subject's
  universes.
- A `GraphEvidenceEnvelope` whose obligation identity binds the model
  subject, the claim kind, its predicates and the `over` parameter, and no
  instance (FSpec FR-475; the envelope names its instance separately), and whose checked claim occurrence selects the
  declaration after recompilation. The envelope carries that identity as the
  claim triple (checked claim node, no model, ordinal) and a subject part,
  an `ItemObligation<SubjectIdentity>`: the subject's identity projection
  (FR-336), the claim's authored occurrence and the item's reductions (FSpec
  FR-393). It has no generic replay target or nested
  backend/input transcript source:

```rust
pub struct ModelPath {
    pub initial: u32,                   // index into the subject's initial states
    pub steps: Vec<ModelStep>,          // FR-128: transition identity, post-state key
}

pub struct ModelLasso {
    pub path: ModelPath,                // stem and loop, FR-128's step shape
    pub loop_entry: u32,                // index of the loop's first state in `path`
}

pub enum WitnessSource {
    Sampled(SampleProvenance),          // FR-166 phase 0
    Explored,                           // FR-168 canonical graph search
    Unrolled { depth: u64 },             // FR-181 bounded product exploration
}

pub enum WitnessPath {
    Path(ModelPath),                    // state-graph possible or event-position HP-5
    Lasso(ModelLasso),                  // infinite-trace HP-5 (FR-181)
}

pub enum TrapClosure {
    StateGraph,                         // the forward closure in the model's state graph
    Product,                            // one initial state's part of an HP-5 product (FR-181)
}

pub enum GraphEvidence {
    Witness { paths: Vec<(WitnessPath, WitnessSource)>, over: Option<OverBinding> },
    Trap { stem: ModelPath, closure: TrapClosure, over: Option<OverBinding> },
    PathPair { stem: ModelPath, first: Vec<ModelStep>, second: Vec<ModelStep>,
               over: Option<OverBinding> },
    Undefined { stem: ModelPath, undefined: UndefinedEvaluation,
                over: Option<OverBinding> },
}
```

- `GraphEvidenceEnvelope` carries the package and proving-run metadata with
  its typed `GraphEvidence` payload.

## Outputs

- An FR-072 replay result on the `ModelGraph` arm carrying the evaluated
  predicate values, as FR-128 carries its evaluated value; or a typed
  `ReplayRefusal` with no partial result.
- For a `StateGraph` trap, the replay result also carries the closure exploration's
  node count and, when the closure holds a target node, the first such
  node in FR-101 canonical breadth-first order of that exploration, as its
  `filament.simulation.state-key/v1` state key.

## Behavior

### Common

- A `ModelGraph` request SHALL carry no generic replay target, function
  arguments, request occurrence key or observed `over` member. The executor
  SHALL resolve the state-graph or single-existential claim by the envelope's
  claim node and occurrence key.
- The executor SHALL recompile and check the package, resolve the claim
  by its `claim_node` and `occurrence_key`, and build the subject's
  `ModelSystem` by FR-128's rules and in FR-128's order, with FR-128's
  refusals.
- The executor SHALL re-execute each `ModelPath` from its indexed initial
  state with FR-101 `replay`, refusing as FR-128 refuses on an `initial`
  index outside the subject, a step that is not enabled, or a post-state
  key that differs from the recomputed one. Each step SHALL generate the
  candidates of the transition it names alone.
- The executor SHALL evaluate predicates under the evidence's `over`
  binding through the one clause evaluator (FR-107).

- If a state-graph claim's envelope has a subject part that names another
  claim occurrence or kind, or initial states, universes or domain packages
  other than the replayed subject's, a universe's key order included, then
  the executor SHALL refuse the envelope naming `obligation_identity` and
  settle no result. Proof bounds are no replay input, so replay does not
  compare them.
- If a single-existential clause's envelope has a subject part that names
  another clause occurrence, a kind other than the one the replay resolved for
  the clause (`Authored`), or initial states, universes or domain packages
  other than the replayed subject's, then the executor SHALL refuse the
  envelope naming `obligation_identity` and settle no result. The kind is what
  replay resolved, never an input.
- The envelope's family payload is FSpec FR-393's `graph-evidence` document in
  its RFC 8785 encoding. The executor SHALL read it against the subject it
  rebuilt (the claim's object parameters, the initial states and whether the
  subject is timed, none taken from the producer) and SHALL refuse a document
  that breaks a rule of FR-393 "Validation" naming the offending member as
  `invalid_runtime_input` with cause `invalid-value`, before any replay runs.
  An undefined cause is read as its catalogued reason, and two causes agree
  when their reasons do.

### Event-position single-existential replay

For HP-5 the executor SHALL select the replay rule from the resolved clause's
temporal profile. Under event-position false-extension, standalone replay of
each instance SHALL use FR-173's closed finite executions (FSpec FR-393-AC-9
and FR-394-AC-10).

- The executor SHALL check the envelope against the full subject. It SHALL
  read state keys and operations and expand successors only for the model
  selected by the checked quantifier's alias.
- A witness SHALL carry one `Explored` path per initial state in index order,
  with no `loop_entry`. The typed checker SHALL enforce the same provenance
  as the wire reader. After the common step checks, each path SHALL end at
  the body's horizon or at an earlier terminal state. An open prefix or a
  path beyond the horizon SHALL refuse `HyperShape`. The executor SHALL
  evaluate the whole body on each execution with false extension, without
  stuttering or checking fairness. All true SHALL reproduce the witness.
  A false body SHALL settle `inconclusive`, `Verdicts` only after all paths
  pass the common step and closure checks. A refusal on a later path SHALL
  take precedence over an earlier disagreement.
- For a `Product` trap with an empty stem the executor SHALL independently
  search from its indexed initial state, keeping distinct histories even
  when they reach the same state. Only a complete search in which every
  closed execution fails the body SHALL reproduce the trap. A satisfying
  execution SHALL settle `inconclusive`, `Verdicts`. An undefined or refused
  guard SHALL leave the check inconclusive.
- The trap search SHALL count one state per prefix including the root and
  one transition per traversed edge against the request's limits. Exhaustion
  SHALL return `Stopped` naming the reached limit. Cancellation SHALL refuse
  `Cancelled` with the original cause and settle no result.

#### Examples for AC-12

- With initial versions 0 and 1 and horizon 1, the trap for target 0
  reproduces at initial index 1. Changing only its index to 0 gives a verdict
  disagreement. The witness paths 0 → 1 and 1 → 2 for target 1 disagree
  with target 2. A forged second path's post-state still refuses `PostState`.
- With histories 0 → 1 → 0 and 0 → 2 → 0, the trap for target 3 reproduces
  and the same trap for either intermediate value disagrees.
- With a terminal vault V and an enabled vault N, the empty path for
  `eventually [0, 2] holds(true)` reproduces for V and refuses `HyperShape`
  for N. The trap for V with `false` visits only the root and reproduces.
  Omitting N's universe from the envelope refuses `obligation_identity`.

### Witness

- If the `Witness` arm does not hold exactly one path per initial state of
  the subject, then the executor SHALL refuse
  `invalid_runtime_input`/`invalid-value`.
- The executor SHALL replay each path from its recorded steps for every
  admitted source. A `Sampled` path SHALL replay without running the sampler,
  and an `Unrolled` lasso SHALL replay by its recorded steps without
  re-running the bounded product exploration.
- A `WitnessPath::Lasso` SHALL replay by FR-128's step, loop and fairness
  rules, as FR-181 states, so an unfair lasso refuses
  `invalid_runtime_input`/`invalid-value` and FR-169 settles it V-6
  `ReplayRefused`, as FR-127 settles an unfair counterexample lasso. The
  rest of this section is for a state-graph `possible` witness.
- The executor SHALL evaluate the target at each path's last state. True at
  every last state SHALL settle `reproduced-with-evaluated-witness`; false
  at one SHALL settle `inconclusive`, `Verdicts`.

### Trap

- An infinite-trace `TrapClosure::Product` trap SHALL replay as FR-181 states.
  The rest of this section is for `TrapClosure::StateGraph`.
- The executor SHALL re-execute the stem and evaluate `from` (for
  `always possible` and `unique path`) at its last state; a `possible` trap
  SHALL have an empty stem. A `from` that is false there SHALL settle
  `inconclusive`, `Verdicts`.
- The executor SHALL then explore the forward closure of the stem's last
  state with FR-101 `explore_request`, that state as the only initial state,
  unreduced, under the request's limits, evaluating the target at every
  node: `possible`'s and `always possible`'s target, or `unique path`'s `to`.
- Exploration that completes with no target node SHALL settle
  `reproduced-with-evaluated-witness`. A target node SHALL settle
  `inconclusive`, `Verdicts`, and the replay result SHALL name the first
  target node the exploration reaches. This replay is the trap's whole
  closure check: a trap carries no certificate, and no certificate
  checker's rule settles it (FR-282). A node of the closure where the target
  evaluates `Undefined` SHALL settle `inconclusive`, `Verdicts`: the engine
  would have reported it as `Undefined` evidence (FSpec FR-391), not as a
  trap. Exploration a limit stops SHALL return the replay result stopped, naming
  the limit, its value and its setting, which FR-169 settles V-7
  `incomplete`, `LimitReached` (ADR-018 V-7).

### Path pair

- The executor SHALL re-execute the stem, evaluate `from` at its last
  state, and re-execute `first` and `second` from that state.
- It SHALL check that each sequence ends at a state where `to` holds, that
  `to` is false at every earlier state of each, and that the two sequences
  differ. All checks true SHALL settle `reproduced-with-evaluated-witness`;
  any false SHALL settle `inconclusive`, `Verdicts`.

### Undefined

- The executor SHALL re-execute the stem and evaluate the claim's
  predicates at each of its states in order (ADR-018 UE-5). When the first
  undefined evaluation is at the stem's last state, of the predicate
  `where.predicate` names, at the expression `where.locus` names, with an
  undefined cause equal to the payload's, the executor SHALL settle
  `reproduced-with-evaluated-witness`, with the `UndefinedEvaluation` as
  the value; otherwise `inconclusive`, `Verdicts`.
- When `where` names a subject's expression (FR-168), the executor SHALL
  re-execute the stem and evaluate at its last state the expression
  `where.locus` names: the guard of the transition `where.transition` names,
  enabled-tested there; the `terminal when` predicate, when no transition is
  enabled there and FR-124 classifies the state undefined; or the state
  constraint whose clause `where.locus` names, resolved in the recompiled
  package, which the executor reads from the locus and never from the
  request. An `Undefined` value with the payload's cause SHALL settle
  `reproduced-with-evaluated-witness`;
  any other value, or an undefined evaluation at an earlier state of the
  stem, SHALL settle `inconclusive`, `Verdicts`. For a state constraint the
  executor SHALL also evaluate the constraint at every earlier state of the
  stem, and a constraint false at one (a boundary state, which the engine
  never expands) SHALL settle `inconclusive`, `Verdicts`.

### Timed subject

These rules bind a replay of a state-graph claim from source and from package
bytes alike. Each refusal is `stale_dependency`/`content-mismatch` and settles
no result.

- The executor SHALL take a timed reading exactly when the subject is timed:
  evidence over a timed subject read without its clocks, or a timed reading or
  zone certificate over an untimed subject, SHALL refuse.
- A zone reading SHALL carry the envelope's zone certificate (FR-245), which
  the executor checks.
- When a `digital-clocks` reading's timed subject has a strict clock
  constraint in a guard or a time invariant, the
  executor SHALL refuse before reading any evidence form. The source and
  package routes SHALL apply the same closed-subject admission (FR-243,
  FR-1051): a closed subject passes that admission on both routes, and its
  evidence is replayed under the remaining rules of this requirement.

### Engine independence

- Evidence found under a reduction SHALL be concretised before it is
  enveloped, so no evidence carries a canonical state, a permutation or a
  reduction.
- Replay SHALL read no path, environment variable, clock or search
  location, and SHALL give the same result for the same request and
  envelope.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-170-AC-1 | ADR-022 §7.1's `ReachesTwo` witnesses replay to `reproduced-with-evaluated-witness`, for a `Sampled` witness and an `Explored` one alike, with no sampler in the replay request. | Test (TC-595) |
| FR-170-AC-2 | `ReachesThree`'s trap replays by exploring 9 nodes and reproduces; §7.2's `CanStillWin` trap re-executes `play, lose`, explores the closure `{Lost}`, and reproduces. §7.3's path pair reproduces. | Test (TC-595) |
| FR-170-AC-3 | Disagreements settle `inconclusive`, `Verdicts`: a `ReachesTwo` witness truncated to end at `(1, 0)`; a `CanStillWin` trap whose stem ends at `Mid` (its closure reaches `Won`); a path pair whose two sequences are equal; the `CanStillWin` trap in an envelope for its `from (x.phase != Lost)` variant, both claims in one unit (the stem's last state fails `from`). | Test (TC-595) |
| FR-170-AC-4 | A `ModelGraph` request has no generic replay target and resolves the claim from its envelope identity. Refusals settle no result: a witness step replaced by a transition that is not enabled; a witness with no path for one of two initial states; an `initial` index of 1 over a one-snapshot subject. `ReachesThree`'s trap replayed with `max_states` 2 returns the replay result stopped at `max_states`, value 2. Replaying one envelope twice gives equal results. | Test (TC-595) |
| FR-170-AC-5 | FR-168-AC-5's `Undefined` evidence replays to `reproduced-with-evaluated-witness`; the same stem with its last step removed settles `inconclusive`, `Verdicts`, and so does the evidence with `where.locus` naming another expression, with the same cause. Over the same subject, `always possible PDiv using v over (c: Config::ConfigVersion) from (c.versionNumber >= 1) { quotient(2 - c.versionNumber) = 2 }` for `c = a`, calling FR-168-AC-5's `quotient`, a claim with two predicates, returns `Undefined` evidence with the same stem whose `where.predicate` names the body; it replays to `reproduced-with-evaluated-witness`, and the same evidence with `where.predicate` naming the `from` predicate `c.versionNumber >= 1`, same cause, settles `inconclusive`, `Verdicts`. | Test (TC-612) |
| FR-170-AC-6 | A `Witness` arm holding a `WitnessPath::Lasso` over §7.1's subject whose loop is `upd(a)` from `(2, 0)` back to `(2, 0)`, for `possible c.versionNumber = 2`, replays the loop by FR-128's rules; the same lasso with its loop entry moved so the loop does not close refuses as FR-128 refuses. An infinite-trace `Trap` with `TrapClosure::Product` is routed to FR-181's product replay and never explored as a state-graph closure. | Test (TC-595) |
| FR-170-AC-7 | FR-168-AC-11's guard evidence, FR-168-AC-12's terminal-predicate evidence and FR-168-AC-13's state-constraint evidence each replay to `reproduced-with-evaluated-witness`, and FR-168-AC-13's evidence does so through a request that selects `Half` and through one that selects no constraint, since the replay reads `Half` from `where.locus`; the guard evidence with `where.transition` naming another transition, or with its stem's last step removed, settles `inconclusive`, `Verdicts`. FR-168-AC-13's evidence with its stem's last step removed, which ends at `va = 1` where `Half` is defined, and with its cause changed to another reason, each settle `inconclusive`, `Verdicts`. | Test (TC-612) |
| FR-170-AC-8 | Over ADR-022 §7.2's game model, `CanStillWin`'s trap at `Lost` replays by exploring its forward closure `{Lost}`, which holds no target node, reports node count 1, reproduces, and FR-169 settles it `refuted`, `closed-scope` (V-10) with no certificate checked. The same trap with its stem ending at `Mid`, whose forward closure reaches `Won`, settles `inconclusive`, `Verdicts`, and its replay result names `Won`'s state key as the first target node. | Test (TC-595) |
| FR-170-AC-9 | Over a timed subject, a state-graph replay with no timed reading, and a zone reading whose envelope carries no zone certificate, each refuse `stale_dependency`/`content-mismatch`, from source and from package bytes. | Test (TC-595) |
| FR-170-AC-10 | On both source and package routes, a `digital-clocks` reading over a closed timed subject reproduces a hand-true empty witness and a hand-false empty trap. A strict clock constraint in a guard or time invariant refuses `stale_dependency`/`content-mismatch` before any evidence form is read and settles no result. | Test (TC-595) |
| FR-170-AC-11 | The envelope of a state-graph claim carries a subject part holding the subject's identity projection, the claim's occurrence and the item's reductions; two envelopes with equal evidence whose subjects differ only in a universe's key order have different identities (FSpec FR-393-AC-4). Replay of an envelope whose subject part names another claim kind, another universe order or other initial states than the replayed subject refuses naming `obligation_identity` and settles no result, whether the envelope is a state-graph claim's or a single-existential clause's. | Test (TC-595) |
| FR-170-AC-12 | For event-position `exists trace a of Config { eventually [0, 2] holds(c.versionNumber @ a = 2) }` with one initial version 0 and one increment per step, standalone replay reproduces the analyzer's explored path 0, 1, 2. For target 3 it reproduces the empty-stem trap. Exchanging the arms between these bodies settles each inconclusive with `Verdicts`. For target 1 the path 0, 1 reproduces if 1 is terminal and refuses `HyperShape` if still open, as does 0, 1, 2 at horizon 1. Adding a loop entry fails the evidence read. Sampled and unrolled sources refuse at `/paths/0/source/type` on the wire and with `HyperShape` on typed input. A disabled step and a forged post-state refuse `NotEnabled` and `PostState` respectively. The trap fits three states and two transitions. Setting either limit to one stops at that limit. Cancellation preserves its cause and gives no result. The examples under “Event-position single-existential replay” give the stated settlements and refusals for multiple initial states, histories and models. | Test |
| FR-170-AC-13 | From a state with 13 enabled transitions, each with one generated candidate, the expansion by one of them gives the successor the full expansion gives for it and fits a `max_candidates` of 14, the 13 argument vectors and one candidate, where the full expansion stops at that limit. | Test (TC-595) |

## Dependencies

- ADR-022 §5 GX-1 to GX-5; §6 GR-2 to GR-4 (concrete evidence under
  reductions); ADR-018 §5 CX-2 and CX-3; ADR-013 O-25 to O-27.
- [FR-098](FR-098-execute-a-replay-request.md),
  [FR-070](FR-070-implement-typed-counterexample-witness-envelope.md),
  [FR-072](FR-072-implement-typed-replay-result.md),
  [FR-101](FR-101-explore-finite-models-with-canonical-order-and-the-fspec-sampler.md)
  (`replay`, `explore_request`),
  [FR-120](FR-120-simulate-a-checked-package-s-state-family.md),
  [FR-128](FR-128-replay-a-model-counterexample.md) (shared refusals and
  `ModelStep`).
- FSpec owns the `GraphEvidence` wire and its replay rules, and exhaustive
  exploration from a recorded state (ADR-022 QS-5, QS-6).

## References

- ADR-022. FSpec half: FSpec FR-393 and FR-394 (Linear STD-135; ADR-022
  QS-5, QS-6).
