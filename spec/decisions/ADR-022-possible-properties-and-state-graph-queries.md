---
id: ADR-022
title: "Possible properties and state-graph queries over a model"
type: ADR
relationships:
  - target: ix://agent-ix/filament-spec-language/ADR-013
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-014
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-016
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-018
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-101
    type: relates_to
  - target: ix://agent-ix/filament-spec-language/FR-120
    type: relates_to
  - target: ix://agent-ix/filament-specification/FR-161
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-181
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-243
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-290
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-331
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-360
    type: depends_on
---
# ADR-022: Possible properties and state-graph queries over a model

## Context

ADR-018 gives a temporal claim over a model subject a verdict over every
behaviour. Its semantics is the trace evaluator (ADR-018 SM-1): a formula is
true or false on one behaviour, and the model satisfies it when every
admitted behaviour does (SM-5). That is linear time.

Three kinds of statement an author wants to make about a model are not
statements about each behaviour:

- **P is possible.** Some behaviour from the start reaches a state where `P`
  holds. Example: the game can be won. In CTL this is `EF P`.
- **P is always still possible.** From every reachable state, some
  continuation reaches `P`. Example: the replicas can always still converge.
  In CTL this is `AG EF P`.
- **Questions about the whole state graph.** Example: from every start state
  there is exactly one way to finish.

Each needs a quantifier over paths that branch from a state, which SM-1 has
no place for: the truth of `EF P` at a state depends on the paths leaving it,
and one trace holds one of them. TLA+ states none of these natively; TLC
checks them only through tricks such as negating an invariant to obtain a
trace.

What FSL already has that bears on them:

- **The explored graph.** FSpec FR-181's exhaustive mode explores a model's
  successor relation breadth-first in canonical order, coalescing equal state
  keys. FR-101 implements it; FR-120's `ModelSystem` supplies the successor
  relation of a checked state model. ADR-018 EN-1 runs on it and retains every
  explored edge (ADR-018 §3), so the whole reachable state graph is in memory
  after its first phase. EN-1 runs under `ModelCheckLimits`, whose members
  are ADR-014 B-5 budgets of FSL's own provider that the caller sets (ADR-018
  IV-6).
- **Sampling.** FR-101 `sample` draws seeded random walks from the same
  successor relation, and a sampled trace replays through `ModelSystem`. A
  sampled trace is identified by `SampleProvenance{seed, trace, sampler}`
  (ADR-014 TR-1).
- **Replay.** A model trace replays through FR-101 `replay` with post-state
  key checks (ADR-018 CX-3).
- **Object-graph reachability.** FSpec V1-TYPE-024's `reaches` is traversal
  of typed relationships inside one state. It reads one state's object graph,
  never the model's state graph, and the names this record adds are distinct
  from it.

"FSpec FR-nnn" names a filament-specification requirement; a bare FR id is an FSL
requirement. "FSpec FR-360" is the infinite-trace result disposition
vocabulary, as in ADR-018. Item ids `SG-`, `GM-`, `GE-`, `GV-`,
`GX-`, `GR-`, `DS-`, `QS-` and `RU-` are local to this record. Other artifacts cite
them as `ADR-022 GM-3`. Items of ADR-018 are cited as `ADR-018 SM-3`.

## Decision

### 1. State-graph claims: a property family beside temporal claims

| ID | Rule |
| --- | --- |
| SG-1 | **`possible`.** `possible Name using v over (x: T) { P }` states that from every initial state of the subject some finite path reaches a state where `P` holds. `P` is a state predicate (GM-3). This is CTL `EF P` at every initial state. |
| SG-2 | **`always possible`.** `always possible Name using v over (x: T) from (Q) { P }` states that from every reachable state where `Q` holds some finite path reaches a state where `P` holds. `from (Q)` is optional; without it `Q` is `true`. This is CTL `AG (Q implies EF P)`. |
| SG-3 | **`unique path`.** `unique path Name using v over (x: T) from (X) to (Y)` states that from every reachable state where `X` holds there is exactly one path to `Y` (GM-5). It is the first state-graph query: a property of the graph's path structure with no CTL counterpart. |
| SG-4 | **A family of its own.** SG-1 to SG-3 are **state-graph claims**, a property family separate from temporal claims. A state-graph claim has no temporal profile, no clock, no activation and no admitted temporal operator in its predicates: S1 recognises a temporal operator wherever FSpec's `graph-predicate` admits one and S3 refuses it, while a placement `graph-predicate` does not admit is an S1 `invalid_syntax`. Its form (SG-1, SG-2 or SG-3) is computed by S3 and recorded beside its requirement record, as ADR-018 §1 records a temporal form. S3 records it as `Requirements{kind: temporal-satisfaction, extent: Unbounded{domains}}`, with `domains` naming the claim, so it routes on the existing kind (ADR-014 §6), and each candidate's arm reads the form. |
| SG-5 | **Spelling.** The keywords `possible`, `always possible`, `unique path`, `from` and `to` are illustrative; FSpec's shared grammar owns them (QS-1). The `over` binding is ADR-018 QS-5's: one claim instance per object of the universe, made at request time (FSL FR-125), not at S3. `over` is optional in all three forms. |

`P`, `Q`, `X` and `Y` are Boolean state clauses under the unit's value
profile, as an invariant body is. A claim with no `over` parameter has one
instance. S1 reads each predicate through FSpec's `graph-predicate`. A temporal operator it recognises (an operand of `and`, `or`, `implies` or a binary temporal operator, a unary operator, a group, an `if` branch or a `let` body, in a body, `from` or `to`) parses and S3 refuses it at the first such operator in source order (`expression-form`, SG-4). A temporal operator in an `if` condition, a `let` binding or an operand of a primary, a fairness constraint outside the start of a body, and a second binary temporal operator in one `graph-relation` are `invalid_syntax` at S1.

**Why a family and not CTL operators in the temporal grammar.** Every
temporal formula has a truth value on one trace, which replay, monitors and
every engine share (ADR-018 SM-1, SM-7). A path quantifier inside a temporal
formula would end that: the formula would have no value on a trace, and a
mixed formula is CTL*, which needs its own evaluator and costs more to check.
A separate family keeps SM-1 exact for every temporal claim and gives each
state-graph form a fixed graph algorithm that is linear in the graph's size
(§3). A further form joins the family as a new SG row with its own algorithm
and evidence shape.

### 2. Semantics over the explored state graph

| ID | Rule |
| --- | --- |
| GM-1 | **The state graph.** The state graph of a model subject (ADR-018 SM-2) has a node for each state reachable from an initial state and an edge `s -t-> s'` for each FR-120 successor: transition identity `t`, post-state `s'`. It has no terminal stutter step (ADR-018 SM-4): a terminal state is a node with no outgoing edge. Universes and `ProofBound`s define the subject and so the graph; a verdict holds for exactly its subject (ADR-018 §1 "Scope"). |
| GM-2 | **Every reachable state.** "Reachable" means reachable from an initial state of the subject by edges of GM-1. A state outside a universe, or outside a `ProofBound`, is outside the subject. A state constraint (ADR-021 SC-1) and the run limits are method parameters: they decide which states EN-1 expands, never which states are reachable (GM-6). |
| GM-3 | **State predicates.** A predicate of a state-graph claim is evaluated at a node through the one clause evaluator (ADR-016 FE-3) over the node's synthesized state observation (ADR-016 ID-10) with the `over` parameter bound. It reads the state alone. S3 refuses a predicate that reads an operation anchor or a pre-state, `unsupported_construct`/`expression-form`, located at the read, so a predicate's truth at a node does not depend on the edge that reached it. Where the bound object does not exist at a node, the predicate reads as ADR-018 QS-5 states for temporal atoms. |
| GM-4 | **Truth of SG-1 and SG-2.** `E(P)` is the set of nodes from which some path of zero or more edges reaches a node where `P` holds: the least fixpoint `Z = P ∪ pre(Z)`, with `pre(Z)` the nodes that have an edge into `Z`. SG-1 holds when every initial state is in `E(P)`. SG-2 holds when every reachable node where `Q` holds is in `E(P)`. A node where `P` holds is in `E(P)` by the empty path, so a terminal state satisfies SG-2 at itself exactly when `P` or `not Q` holds there. |
| GM-5 | **Paths and SG-3.** A path from a node `x` to `Y` is a finite edge sequence from `x` whose last node satisfies `Y` and no earlier node does. When `x` satisfies `Y` the empty path is its only path. Two paths are distinct when their edge sequences differ, an edge being (source, transition identity, post-state). SG-3 holds when every reachable node where `X` holds has exactly one path to `Y`. A cycle on a path from `x` to `Y` gives `x` unboundedly many paths. |
| GM-6 | **Open nodes.** A node EN-1 has not fully expanded is **open**: a node at `max_depth` (ADR-018 §3), a boundary state of a state constraint (ADR-021 SC-2), a node whose expansion evaluated a contract conjunction undecided (ADR-018 V-6 `UndecidedSuccessor`), and every discovered node not expanded when a run limit stopped the run. Its outgoing edges are not known. Every other node is **closed**: its outgoing edges are exactly its FR-120 successors. Decisive evidence (GV-2) reads only facts that open nodes cannot change. |
| GM-7 | **Fairness plays no part.** S3 refuses a fairness constraint on a state-graph claim, `unsupported_construct`/`expression-form`. Weak and strong fairness of operations are machine-closed (ADR-018 §4, ADR-019 SF-7): every finite path from an initial state extends to a fair behaviour. So every reachable node lies on a fair behaviour, and every finite path to `P` is a prefix of one. Fairness therefore changes no state-graph verdict, and admitting it would only add a premise with no effect. |
| GM-8 | **Terminal states and deadlocks.** A terminal state, intended or not (ADR-018 DL-1, DL-2), is a node with no outgoing edge and reads by GM-4 and GM-5 like any node. A reachable terminal state where `Q` holds and `P` does not refutes SG-2. The model's `terminal` declaration changes no state-graph verdict, as it changes no temporal verdict (ADR-018 DL-6). The derived deadlock-freedom item (ADR-018 DL-3) is added for each distinct model subject among a request's temporal and state-graph items, so a request whose only claims are state-graph claims still reports its subject's deadlocks. |

### 3. Engines and algorithms

| ID | Engine | Forms and verdicts |
| --- | --- | --- |
| GE-1 | **EN-1, explicit-state** (ADR-018 §3), in `fsl-analyze`'s `model_check` (ADR-029 layer A). A state-graph claim needs no property automaton: EN-1 explores the subject's `TransitionSystem` directly, retains every edge, and labels each node with the truth of the claim's predicates under each instance's binding. One exploration serves every state-graph item, every instance and the deadlock-freedom item of one subject under one method. | SG-1, SG-2, SG-3. GV-1 to GV-7 |
| GE-2 | **EN-1 phase 0, witness sampling, on by default.** Before exploration, for an SG-1 item, EN-1 draws `witness_samples` random walks per initial state with FR-101 `sample_request`. A walk takes at most `max_walk_steps` steps, a B-5 budget in `ModelCheckLimits` that the caller sets, with a published default of 4,096, and never more than the search horizon `max_depth`, which is a method parameter and not a limit (FR-101) and which the result records. A walk that reaches either ceiling decides nothing and the run goes on; the terminal record counts the walks `max_walk_steps` stopped, naming the budget, its value and the request member that raises it. Walk `r` from initial state `i` is the FR-101 sampled trace with the request's seed and trace index `i × witness_samples + r`, so each walk has its own `SampleProvenance`. A walk that reaches a node where `P` holds is a witness for its initial state, and it stops there. A walk that revisits a state SHALL also stop when every outgoing edge from every state it has visited has been taken; a repeated state alone is insufficient. An edge is identified by its source state, transition identity and destination state, in FR-101 successor order. A closed walk with no witness decides nothing and is not counted as stopped by `max_walk_steps`. Exploration (GE-1) still runs to completion for the item, because a `proved` needs every reachable node checked for an undefined evaluation of `P` (GV-7, RU-5); phase 1 skips the witness search for each initial state that already has a sampled witness and finds the rest. Zero walks reaching `P` decides nothing. `witness_samples` is a member of `ModelCheckLimits`, a B-5 budget the caller sets, with a published default of 64; 0 turns phase 0 off. The seed is a request member with the published default 0 (FSpec FR-392); the run's seed is recorded in its terminal record either way. | SG-1. GV-1 |
| GE-3 | **EN-2, SMT unrolling** (ADR-018 §3), when the SMT backend exists. For SG-1 it searches for a path of at most `k` steps from each initial state to `P`. A path found is a witness, but EN-2 does not explore every reachable state, so its witnesses settle V-6 `WellDefinednessUnchecked` (GV-1, RU-5); none for some initial state settles V-5. | SG-1 only. An SG-2 or SG-3 item routed to it settles `unsupported` (ADR-014 §6 step 4) |
| GE-4 | **EN-8, Kani bounded model checking** (ADR-018 §3) | Uses the code-bound product for SG-1 to SG-3. A reproduced closed target-free trap gives V-10, a reproduced distinguishing path pair or undefined evaluation gives V-4, and a rejected replay gives V-6. A completed search without a decisive violation gives V-5. Stops give V-7. |

**Code-bound state-graph checks.** When SG-1 through SG-3 are bound to Rust,
their predicates and path observations are goals in ADR-018's one FR-839
product. Retain the checked initial census, reachable vertices, distinct
directed edges and open frontier. For a trap, record a path to the required
vertex and a target-free forward closure. Establish closure by enumerating
all admitted outgoing alternatives for each asserted closed vertex or by a
checked exhaustive successor certificate. A repeated vertex or a sampled
absence of an edge supplies no closure evidence. GX-1 and GX-3 describe the
model graph evidence and its checks. For a code claim, ADR-018's shared
typed confirmation (FSpec FR-839-AC-4 and FR-197/841) reconstructs the
candidate from the same proof artifact and replays it against the original
resolved Rust source snapshot. Confirm target exclusion and closure on the
actual Runtime graph for a trap, retaining each actual state and successor
even when distinct implementation states have the same model image. For
SG-3 reproduce both distinct first-hit paths in Runtime. For undefinedness
reproduce the exact predicate, position and cause on its Runtime path
(GV-7). A separate model witness or closure
cannot authenticate any of these code refutations.

An SG-1 target path, SG-2 witness for an instance or SG-3 single first-hit
path is retained with `BoundReached` once replay confirms it from that same
artifact and Runtime state (FSpec FR-839-AC-7). An SG-1 path is evidence only
for its recorded initial state and bounded search, with source
`Unrolled{depth: k}`. These paths supply no code-claim proof. The native
EN-1 graph and existing model-subject witness verdicts retain their
semantics. An open frontier without a decisive violation, or completion with none through
`k`, gives `BoundReached` in the code search. Admission refusal, unavailable
tool, resource or cancellation stop, and replay disagreement keep their
existing typed results. A completed bounded code search cannot establish
`proved` or supply the separate model theorem required for FR-488 transfer.

**Qualification (Planned, IR-1462).** Reproduce a closed target-free trap,
two distinct first-hit paths, and an undefined predicate evaluation. Mutate
the trap by omitting an enabled outgoing edge, the path pair by duplicating
an edge sequence, and the evaluation by changing its position. Replay must
reject the resulting false evidence. Also retain an open-frontier control
that reaches the bound without settling a refutation.

**Phase 1 algorithms.** After exploration, each runs in time linear in the
retained graph's nodes and edges.

- **SG-1 and SG-2: backward reachability.** A breadth-first search backwards
  over retained edges from every node where `P` holds and every open node
  computes `E⁺`, the nodes that reach `P` or an open node, with each node's
  distance `d` to the nearest such node. The closed nodes outside `E⁺` are
  **traps**: every node reachable from a trap is closed and none satisfies
  `P`. With no open node, `E⁺` is GM-4's `E(P)`. A second backward search
  from the `P` nodes alone gives each node its distance `d_P` to the nearest
  `P` node; an explored witness descends `d_P`, so it always ends at a `P`
  node, also on a run with open nodes. A node where `P` evaluates undefined
  is not a `P` node; it is refuting evidence itself (GV-7).
- **SG-3: path counting.** Let `H` be the retained graph restricted to the
  nodes that reach a `Y` node or an open node, with every edge out of a `Y`
  node removed. Decompose `H` into SCCs and count paths to `Y` per node in
  reverse topological order of the condensation, saturating at 2: a `Y` node
  counts 1; a node in a non-trivial SCC of `H`, or with a self-loop, counts 2;
  any other node counts the saturated sum over its edges in `H`. A node is
  **known** when no open node is reachable from it in `H`. A node with no path
  to `Y` or to an open node counts 0 and is a trap for `Y`.

**Determinism.** EN-1's verdict and evidence are a function of the subject,
the claim, the limits and the seed (ADR-018 §3 "Determinism"). A request that
names no seed runs under the published default seed, so phase 0 on by default
keeps every run reproducible: the walks are FR-101 counter-based samples
named by their `SampleProvenance`, and phase 1 is canonical. Whether an SG-1
item is `proved` never depends on `witness_samples` or the seed: `proved`
needs a completed exploration with no open node and no undefined evaluation
of `P` (GV-1, GV-7), and on such a run every initial state in `E(P)` has an
explored witness, so phase 0 changes only each witness's source. A completed
exploration that refutes the item refutes it whatever phase 0 found. Phase 0
changes the result only of a run that ends with open nodes or that a limit
stops: there a sampled witness for every initial state settles V-6
`WellDefinednessUnchecked` (GV-1) where the same run without it may settle
V-5 or V-7, unless phase 1 finds explored witnesses for every initial state.
All three are non-proofs.

**Canonical evidence.** Edges out of a
node are ordered by their transition identity's canonical bytes (FSpec
FR-181), then by the post-state's state-key bytes.

- An SG-1 witness from initial state `i` found in phase 1 is the shortest path
  from `i` to `P`: at each node, the first edge in canonical order whose
  target has `d_P` one less.
- A trap is the first trap node in FSpec FR-181 canonical breadth-first discovery
  order (where `Q` holds, for SG-2; where `X` holds, for SG-3), and its stem
  is the canonical breadth-first path to it.
- An SG-3 path pair from node `x` is the shortest path to `Y`, ties broken by
  canonical edge order, and the shortest path that first deviates from it:
  over every position of the first path and every other edge out of that
  position's node into `H`, the prefix, that edge, then the shortest path on;
  the least of these by length, then canonical edge order. Shortest-then-
  canonical order is a well-order on paths, so both exist whenever `x` counts
  2.

**Placement in negotiation.** EN-1's provider manifest advertises the
state-graph forms it decides beside its temporal forms. CG `negotiate_*`
routes a state-graph item to a candidate whose arm discharges its form, as
ADR-018 §3 states for temporal forms. S6a, the trace monitor, evaluates no
state-graph claim: a state-graph claim has no truth on one trace.

### 4. Verdicts

Every verdict is one FSpec FR-360 label with one FSpec FR-243 basis, carried
by an existing `TerminalValue` variant. Two verdict kinds join ADR-018's
V-1 to V-8.

| ID | Rule |
| --- | --- |
| GV-1 | **V-9 Witnessed; V-1 under an admitted reduction.** Every initial state has a witness path to `P`. On an unreduced run, each path replays (GX-2), and SG-1 settles `proved`, basis `decisive-witness`, `TerminalValue::Proved{basis: Witness{sources}, certification}`, O-16 success, `Certified` once the GC-2 checker accepts its certificate (GC-3), only when exploration completed with no open node and found no reachable node where `P` evaluates undefined (GV-7): well-definedness is a property of every reachable state, so a witness alone does not establish it. Under a reduction admitted by GR-1, when every initial state has a witness and the reduced run completed with no open node and found no undefined evaluation, SG-1 returns `StateGraphOutcome::HoldsReduced{reductions, witnesses: Some(paths)}` and settles V-1, `proved`, basis `closed-scope`, `Proved{basis: Reduced{reductions}, certification: Uncertified}` (ADR-021 RV-1, GC-4). It retains one concrete path and its source per initial state; FR-169 replays each path before settlement, and the result's well-definedness conclusion depends on the reduced exploration. When every initial state has a witness but the run ended with open nodes or a limit stopped it, the item settles V-6, `inconclusive`, `unsettled`, cause `WellDefinednessUnchecked{sources}`: witness found, well-definedness unchecked. That cause names each witness's source, and each witness replays (GX-2) before it is reported. `ProofBasis` gains `Witness{sources}`, which `TerminalValue::category` maps to success. `sources` names, per initial state, how its witness was found: `Sampled(SampleProvenance)`, the phase 0 walk with its seed and trace index (GE-2); or `Explored`, the canonical shortest path of phase 1. An EN-2 path (GE-3) has source `Unrolled{depth}`, which only `WellDefinednessUnchecked{sources}` carries. |
| GV-2 | **V-10 Refuted by trap.** A trap node is reachable where the form requires reaching `P` (or `Y`): an initial state for SG-1, a node where `Q` holds for SG-2, a node where `X` holds for SG-3. The forward closure of the trap is closed and holds no target node, so its decision scope is complete. The item settles `refuted`, basis `closed-scope`, `TerminalValue::Refuted`, O-16 violation, with a trap counterexample (GX-1) that replays (GX-3). A trap found before a run stops settles the item. |
| GV-3 | **V-4 for SG-3 with too many paths.** A known node where `X` holds counts 2. SG-3 settles `refuted`, basis `decisive-counterexample`, `TerminalValue::Refuted` (ADR-018 V-4), with a path-pair counterexample (GX-1): two distinct paths are enough, whatever the rest of the graph holds. |
| GV-4 | **V-1 for SG-2 and SG-3.** Exploration completed with no open node, and every reachable node where `Q` holds is in `E(P)` (SG-2), or every reachable node where `X` holds counts exactly 1 (SG-3). In an unreduced run the item returns `Holds` and settles `proved`, basis `closed-scope`, `Proved{basis: Exhaustive, certification: Certified}` (ADR-018 V-1) once the GC-2 checker accepts its certificate. When GR-1 admits a reduction, SG-2 returns `StateGraphOutcome::HoldsReduced{reductions, witnesses: None}` and settles `Proved{basis: Reduced{reductions}, certification: Uncertified}` (ADR-021 RV-1, GC-4); under the current table this is symmetry, because POR does not preserve SG-2 and neither reduction preserves SG-3. SG-1 with a witness for every initial state follows GV-1 and returns `Witnessed` unreduced or `HoldsReduced` with concrete witness paths under a reduction. |
| GV-5 | **No decisive evidence.** When the run ends with no GV-1 to GV-4 result, ADR-018's map applies: a run a limit stopped settles V-7 `Incomplete`; a completed run with open nodes settles V-6 with `UndecidedSuccessor` when an undecided expansion is among them, else V-6 `ConstraintReached` (ADR-021 RV-4) when a boundary state is, else V-5 `BoundReached{depth: max_depth}`, or V-7 under POR (ADR-021 RV-5). A subject with no initial state settles V-6 `NoInitialState`. Amended by FR-125 and FR-169: a claim with zero instances settles V-6 `NoInstance` before any state is explored (wire cause `no-instance`, FSpec FR-331). A selected reduction GR-1 does not admit settles V-6 `ReductionNotPreserving` (ADR-021 RV-2). |
| GV-6 | **Replay disagreement.** Evidence that fails its replay check settles V-6 `ReplayParity`, as ADR-018 SM-7 states for counterexamples. A witness proof also answers to replay: no `proved` from a witness reaches an item before GX-2 reproduces it. |
| GV-7 | **Undefined evaluation.** ADR-018 UE-1 to UE-6 apply. When a predicate of the claim (`P`, `Q`, `X` or `Y`) evaluates undefined at an explored node, the item settles `refuted`, V-4, basis `decisive-counterexample`, with cause `UndefinedEvaluation{where, cause}`, whose `where` and `cause` are FSpec FR-391's: the predicate, the node's state key and the locus of the expression with no value, and the catalogued reason. Its evidence is the canonical breadth-first path to the first such node in discovery order. An undefined evaluation settles the item in place of a witness or a V-1 proof, even when every initial state has a sampled witness; between refuting evidence, the first in discovery order settles it, and a node that is both undefined and a trap or a count-2 node settles as undefined (FSpec FR-391). Because `proved` waits for a completed exploration (GV-1), an undefined evaluation at any reachable node is always found before an SG-1 item settles `proved`. |

**Settlement method.** Every state-graph result states how it was settled,
in its `ProofBasis` and in its FR-331 terminal record's method: V-9 by
`Witness{sources}`, per initial state sampled (with seed and trace index) or
explored; V-1 by exhaustive exploration (`Exhaustive`, or
`Reduced` with its reductions); every `proved` with ADR-018 PC-1's label,
`Certified` once the GC-2 checker accepts its certificate, `Uncertified`
for a reduced proof (GC-4); V-10 and V-4 by exploration, with the evidence
(GX-1) that replays; V-5 to V-7 with the limits the run used; V-6 `WellDefinednessUnchecked`
with each witness's source, `Unrolled` included, and the limits. Every
record states the search horizon `max_depth` the run used as a method
parameter beside the limits, and the seed and `witness_samples`, as FSpec
FR-392 records them. The verdict does not depend on
the method: a sampled and an explored witness give the same `proved`.

**Certificates.** A state-graph `proved` counts as qualified evidence only
once a checker in the qualified core accepts the certificate the engine
returns with it, as ADR-018 PC-1 to PC-5 state for temporal proofs.

| ID | Rule |
| --- | --- |
| GC-1 | **Certificate.** With V-9 or V-1 from an unreduced exploration, EN-1 returns a `StateGraphCertificate`: the explored model states as sorted `filament.simulation.state-key/v1` state keys (canonical byte strings); for SG-1 and SG-2, each state's distance `d` to the nearest `P` node, for every state from which `P` is reachable; for SG-3, each node of `H` with its path count and its position in a reverse topological order of `H`. |
| GC-2 | **Check.** `check_state_graph`, a layer-6 entry in `fsl-replay` beside ADR-018 PC-5's checkers, recompiles the package, re-admits the subject and recomputes with its own code. It accepts when: every initial state is in the closure and every successor of a closure state is in it (ADR-018 PC-3's closure rule, with no automaton component); no claim predicate is undefined at a closure state; for SG-1 every initial state, and for SG-2 every state where `Q` holds, has a rank, a rank 0 state satisfies `P`, and a rank `d > 0` state has a successor ranked `d - 1`; for SG-3 every edge of `H` goes to an earlier node in the order, a `Y` node counts 1, every other node counts the sum of its `H` successors saturated at 2, and every node where `X` holds counts 1. The closure holds every reachable state, so an accepted certificate also establishes well-definedness (RU-5). |
| GC-3 | **Verdict path.** The certificate leaves S6c over ADR-018's E11 with its result, and the item settles `proved`, `Certified` only after the checker accepts. A rejection settles `inconclusive`, `CertificateRejected{rule, at}` (ADR-018 PC-2); a check a limit stops settles V-7, naming the limit. |
| GC-4 | **Uncertified proofs.** A V-1 under a reduction has no core certificate checker: it settles `proved`, labelled `Uncertified` (ADR-018 PC-1, RU-6). Trap and path-pair refutations need no certificate: replay re-establishes them (GX-3, GX-4). |

V-5 for a state-graph claim means: the search completed to depth `k` and
found neither a witness for every initial state nor a trap. It is
`inconclusive`, so a depth-limited search never reads as proof or as
refutation. The one new `InconclusiveCause` is `WellDefinednessUnchecked`
(GV-1).

A state-graph claim has no infinite-trace profile, and FSpec FR-360 names its
vocabulary for infinite-trace results. The five labels and their FR-241,
FR-242 and FR-243 combinations fit state-graph results unchanged, so FSpec
extends that vocabulary's scope to state-graph claims (QS-4).

### 5. Evidence and replay

| ID | Rule |
| --- | --- |
| GX-1 | **Shapes.** A `ModelPath` is an initial-state index and a sequence of steps, each step its FSpec FR-181 transition identity and its post-state's `filament.simulation.state-key/v1` state key, as ADR-018 CX-2 writes a step. `GraphEvidence` has four arms: `Witness{paths}`, one witness per initial state carrying its source (`Sampled(SampleProvenance)`, `Explored` or `Unrolled{depth}`, GV-1), each a `WitnessPath::Path`, a `ModelPath` ending at a node where `P` holds, or, for an ADR-023 HP-5 claim, a `WitnessPath::Lasso`, a model lasso in ADR-018 CX-2's step shape with its loop entry; `Trap{stem, closure}`, a `ModelPath` ending at the trap node, with `closure` `StateGraph` for a state-graph trap and `Product` for an HP-5 product trap, so replay knows which closure to re-explore; `PathPair{stem, first, second}`, a stem ending at a node where `X` holds and two distinct step sequences from it, each ending at its first `Y` node; `Undefined{stem, undefined}`, a stem ending at the node where a predicate evaluated undefined, with its `UndefinedEvaluation` (GV-7). Every arm carries the `over` binding of its instance. It travels in `WitnessEnvelope<GraphEvidence>` with a new `ReplaySource::ModelGraph` arm, and the envelope's obligation identity binds the subject and the claim. |
| GX-2 | **Witness replay.** E9 replay recompiles the package (FR-098), re-admits the subject's initial states and universes from the byte provision, and re-executes each path through `ModelSystem` with FR-101 `replay`, refusing as ADR-018 CX-3 refuses on a transition that is not enabled. It then evaluates `P` at each path's last node. `P` true at every last node settles `reproduced-with-evaluated-witness`, and the item then settles by GV-1: V-9 when the run completed with no open node, otherwise V-6 `WellDefinednessUnchecked`. `P` false at one is a disagreement (GV-6). |
| GX-3 | **Trap replay.** Replay re-executes the stem as GX-2 does and evaluates `Q` (SG-2) or `X` (SG-3) at its last node. It then explores the forward closure of that node with FR-101 `explore`, the node as the only initial state, unreduced, under the request's limits, evaluating the target predicate at each node. Exploration that a limit stops returns the replay result stopped, naming the limit, and the item settles V-7 `incomplete`, `LimitReached` (ADR-018 V-7). Replay re-establishes the unreachability half by exploring it again, so it trusts no engine claim about the closure. |
| GX-4 | **Path-pair replay.** Replay re-executes the stem, evaluates `X` at its last node, re-executes both step sequences from that node, and checks that each ends at a node where `Y` holds, that `Y` is false at every earlier node of each, and that the two sequences differ. Agreement settles the item `refuted`; any failed check is a disagreement (GV-6). An `Undefined` arm replays by ADR-018 UE-5: replay re-executes the stem and evaluates the claim's predicates at each node of it in order; the first undefined evaluation at the stem's last node, with an equal cause, settles the item `refuted`, and anything else is a disagreement (GV-6). |
| GX-5 | **Engine independence.** Witnesses from phase 0, phase 1 and EN-2 are the same `ModelPath` and replay the same way; the source changes no replay step. A sampled witness replays from its recorded steps, without re-running the sampler. A reduced search concretises its evidence as ADR-021 EI-6 concretises a counterexample, so no evidence carries a canonical state, a permutation or a reduction. |

### 6. Interactions with the sibling records

| ID | Rule |
| --- | --- |
| GR-1 | **Reductions (ADR-021).** A state-graph claim admits each reduction exactly where its row below reads "yes", which extends ADR-021 PT-2. "No" settles the item before expansion, V-6 `ReductionNotPreserving`. |
| GR-2 | **Symmetry.** The predicates `P`, `Q`, `X` and `Y` join the clauses ADR-021 SYM-3 requires to be identity-transparent. Under an admitted declaration (ADR-021 SYM-5) the quotient graph is bisimilar to the subject on symmetric predicates, and bisimulation preserves `EF` and `AG EF` (Emerson and Sistla; Clarke, Emerson, Jha and Sistla). An instance's binding is handled as ADR-021 SYM-6 states. A quotient node stands for many nodes and a quotient edge for many edges, so path counts are not preserved. |
| GR-3 | **Partial-order reduction.** With every transition that writes a location `P` reads made visible (ADR-021 POR-5), the reduced graph holds, for every behaviour, a stutter-equivalent behaviour on the visible atoms; a path that reaches a `P` node has a representative that reaches one, and every reduced path is a path of the subject, so SG-1 is preserved. Whether `P` is undefined at a node is a function of `P`'s reads, so a reachable node where `P` is undefined has a representative in the reduced graph where it is undefined, and a completed reduced exploration rules out an undefined evaluation as GV-1 requires. `AG EF` is a branching property: a node the reduction omits can be a trap, and a reduced node can reach `P` only through omitted nodes. Branching-time reduction needs a further ample-set condition that ADR-021 does not build, so SG-2 is not preserved. Pruned interleavings are distinct paths, so SG-3 is not preserved. |
| GR-4 | **State constraints.** Boundary states are open (GM-6). A witness through expanded states, or ending at a boundary state where `P` holds, is a path of the subject; the nodes past a boundary state are unexplored, so a witnessed SG-1 item on a run that reached a boundary state settles V-6 `WellDefinednessUnchecked` (GV-1). A trap's closure holds no open node, so it lies wholly inside the expanded graph and is a trap of the subject. A proof needs no open node. |
| GR-5 | **Strong fairness (ADR-019).** GM-7 refuses every fairness constraint on a state-graph claim, so the fairness kind plays no part. |
| GR-6 | **Refinement (ADR-020).** Refinement is inclusion of behaviours. A state-graph claim of the abstract model reads which paths exist, and the concrete model may have fewer, so a state-graph claim is outside ADR-020 CO-3's transfer fragment and is checked on the concrete subject directly. |

| Form | Symmetry (admitted, ADR-021 SYM-5) | POR (ADR-021 POR-6) | State constraint |
| --- | --- | --- | --- |
| SG-1 possible | yes | yes, with `P`'s reads visible | witness real, settling `WellDefinednessUnchecked` when a boundary state is reached; trap real (its closure holds no boundary state); otherwise `ConstraintReached` |
| SG-2 always possible | yes | no: branching property | trap real; proof only when no boundary state is reached |
| SG-3 unique path | no: the quotient merges paths | no: prunes distinct paths | path pair real; trap real; proof only when no boundary state is reached |

Under POR, an SG-1 trap replays by exploring the unreduced closure (GX-3), so
an SG-1 refutation costs replay the subject's full reachable graph from that
initial state. Under symmetry the same holds for the concrete closure. A
witness found by a reduced search is concrete (GX-5), so its proof basis is
`Witness`, never `Reduced`, as ADR-021 RV-7 states for refutations.

### 7. Worked examples

All state counts below are hand enumeration; no FSL engine produced them.

#### 7.1 `possible`: ConfigVersion

The subject is ADR-018 §6's modified ConfigVersion unit, whose
`attemptUpdate` advances `versionNumber` modulo 3, with universe
`config_history = {a, b}` and one initial snapshot with both at version 0.
States are `(va, vb)`; `upd(a)` is `attemptUpdate` with receiver `a`.

```text
possible ReachesTwo using v over (c: Config::ConfigVersion) {
  c.versionNumber = 2
}
possible ReachesThree using v over (c: Config::ConfigVersion) {
  c.versionNumber = 3
}
```

**Graph.** 9 nodes, 18 edges, every node closed. Each node has the two
successors `upd(a)` and `upd(b)`.

**`ReachesTwo`.** Instance `c = a`: the nodes with `va = 2` have `d = 0`,
`va = 1` have `d = 1`, `va = 0` have `d = 2`. The canonical witness from
`(0, 0)` takes `upd(a)` (first in canonical order, to `d = 1`) twice:
`(0, 0) -upd(a)-> (1, 0) -upd(a)-> (2, 0)`. Instance `c = b` is the same with
`upd(b)`. Each instance settles `proved`, `decisive-witness`,
`Proved{basis: Witness{sources}, certification: Certified}` (V-9), once GC-2's checker accepts its certificate, after GX-2 replays two steps and evaluates
`c.versionNumber = 2` true at the last node. With phase 0 on, as by
default, a walk from `(0, 0)` that reaches `va = 2` is the instance's
witness, with source `Sampled` and that walk's seed and trace index, and the
instance settles once exploration has checked all 9 nodes; the walk may be
longer than the explored witness; with `witness_samples` 0 the source is
`Explored`. The verdict is `proved` either way.

**Well-definedness (RU-5).** The target `2 div (2 - c.versionNumber) = 2` for
`c = a`, under the subject's integer-division law, holds at `(1, 0)`, and a sampled walk from `(0, 0)` finds that
witness. Exploration still runs and reaches `(2, 0)`, where the division has
no value, so the item settles `refuted`, cause `UndefinedEvaluation` at
`(2, 0)` (GV-7), not `proved`. `ReachesTwo` under `max_states` 2 gets its
sampled witnesses, but the exploration stops after two nodes, so it settles
`inconclusive`, `WellDefinednessUnchecked`; with `witness_samples` 0 the same
run settles V-7 `failed`, naming `max_states`.

**`ReachesThree`.** `versionNumber` ranges over `Int[0, 1000]`, but the post
clause keeps it in `{0, 1, 2}`, so no node satisfies `P`. `E⁺` is empty and
the initial state `(0, 0)` is a trap. Each instance settles `refuted`,
`closed-scope` (V-10), with `Trap{stem}` whose stem is the initial state and
no step. GX-3 explores the closure of `(0, 0)`, all 9 nodes, and finds no
node with `versionNumber = 3`.

The derived deadlock-freedom item settles `proved` (V-1), as in ADR-018 §6.

#### 7.2 `always possible`: a game that can be lost

Object type `Game` with `phase: Phase`, an enum `{Start, Mid, Won, Lost}`;
population `games`, universe `{g}`, initial phase `Start`. Operations, each
with frame `modifies [phase]`, no parameters and no result: `play` (pre
`phase = Start`, post `phase = Mid`), `win` (pre `phase = Mid`, post
`phase = Won`) and `lose` (pre `phase = Mid`, post `phase = Lost`).

```text
always possible CanStillWin using v over (x: G::Game) {
  x.phase = Won
}
```

**Graph.** 4 nodes, 3 edges: `Start -play-> Mid`, `Mid -lose-> Lost`,
`Mid -win-> Won`. Canonical discovery order is `Start`, `Mid`, `Lost`, `Won`,
since `G::Game::lose` precedes `G::Game::win` in transition-identity order.

**Verdict.** `E(P) = {Won, Mid, Start}`. `Lost` is outside it, closed, and
terminal, so it is a trap. The item settles `refuted`, `closed-scope`
(V-10), with `Trap{stem}`: the initial state, `play`, `lose`. GX-3 replays
the two steps, then explores the closure of `Lost`, which is `{Lost}`, and
finds `phase = Won` false there.

The unit declares no `terminal` declaration, so the deadlock-freedom item is
refuted at `Lost`, the first terminal state in discovery order, with the same
two-step prefix. A `terminal when` predicate that holds where the phase is
`Won` or `Lost` settles the deadlock-freedom item `proved` and leaves
`CanStillWin` refuted (GM-8).

**With `from`.** `always possible CanStillWin using v over (x: G::Game) from
(x.phase != Lost) { x.phase = Won }`: the nodes where `Q` holds are `Start`,
`Mid` and `Won`, all in `E(P)`, and every node is closed. The item settles
`proved`, `closed-scope`, `Proved{basis: Exhaustive, certification: Certified}` (V-1), over 4 nodes, once GC-2 accepts its ranks `Won` 0, `Mid` 1, `Start` 2.

**With a restart.** Adding `restart` (pre `phase = Lost`, post
`phase = Start`) adds the edge `Lost -restart-> Start`; `E(P)` is all 4
nodes and the claim without `from` settles `proved` (V-1).

#### 7.3 `unique path`: two steps in either order

Object type `Job` with `a`, `b` and `done`, all `Boolean`; population `jobs`,
universe `{j}`, initial state all false. Operations: `stepA` (pre `not a`,
post `a`, frame `[a]`), `stepB` (pre `not b`, post `b`, frame `[b]`) and
`finish` (pre `a and b and not done`, post `done`, frame `[done]`). States
are `(a, b, done)` written with `t` and `f`.

```text
unique path InOneWay using v over (j: M::Job)
  from (not j.a and not j.b) to (j.done)
```

**Graph.** 5 nodes, 5 edges: `fff -stepA-> tff`, `fff -stepB-> ftf`,
`tff -stepB-> ttf`, `ftf -stepA-> ttf`, `ttf -finish-> ttt`. The only node
where `X` holds is `fff`.

**Counts.** `H` is the whole graph and has no cycle. `ttt` counts 1, `ttf` 1,
`tff` 1, `ftf` 1, and `fff` the saturated sum 2. The item settles `refuted`,
`decisive-counterexample` (V-4), with `PathPair`: empty stem; first path
`stepA, stepB, finish`, the shortest with `stepA` first in canonical order;
second path `stepB, stepA, finish`, the deviation at position 0. GX-4 replays
both and checks `done` is false before each last node.

**Sequenced.** With `stepB`'s precondition `a and not b`, the graph is 4 nodes
and 3 edges, `fff`, `tff`, `ttf`, `ttt`, and `fff` counts 1. The item settles
`proved`, `closed-scope`, `Proved{basis: Exhaustive, certification: Certified}` (V-1), once GC-2 accepts its counts.

In both models `ttt` is terminal, so the deadlock-freedom item is refuted at
`ttt` unless the package declares `terminal when` for the model a predicate that holds there.

### 8. Downstream impact and sequencing

**Stage DAG (ADR-011 §1).** No stage or edge is added. State-graph items run
in ADR-018's S6c. A V-1 proof, a bound reached, an undecided run or a stopped
run settles the item's terminal record there. Every result that carries
evidence (V-9, V-10, V-4) leaves S6c over ADR-018's E11 as a typed witness,
reaches S8 through E9, and settles its terminal record only after replay,
as an EN-1 counterexample does.

| ID | Repository | Change |
| --- | --- | --- |
| DS-1 | FSL | S3: the three claim forms (SG-1 to SG-3) and their form record, the state-only predicate check (GM-3), the fairness refusal (GM-7). The request writer: the deadlock-freedom item for subjects of state-graph items (GM-8). Layer A `fsl-analyze`, `model_check`: node labelling, phase 0 sampling (GE-2), backward reachability, path counting, open-node tracking (GM-6), canonical evidence (§3), the GR-1 rows in the pre-check. `fsl-replay`: `ProofBasis::Witness`, `GraphEvidence`, `ReplaySource::ModelGraph` and its result arm with GX-2 to GX-4. The EN-1 manifest's state-graph forms. |
| DS-2 | CG | The EN-1 `negotiate_*` arm reads the state-graph form; an SMT arm discharges SG-1 only. `Proved{basis: Witness{sources}, certification: Certified}` in the outcome map, once `check_state_graph` accepts the certificate. |
| DS-3 | IR | SG-1 path search in the SMT encoding (GE-3), after IR admits state nodes (ADR-018 DS-3). |
| DS-4 | Driver | Runs a state-graph item routed to EN-1 in process and runs E9 for its evidence. |
| DS-5 | FSpec | §9. |

**Sequencing.**

1. **Specification.** This record, then FSpec (§9), then the FSL compiler
   requirements.
2. **Prerequisite.** ADR-018 EN-1 with edge retention (its steps 2 and 3).
3. **SG-1 and SG-2 on EN-1.** Backward reachability, traps, witnesses and
   their replay. §7.1 and §7.2 are the first conformance vectors.
4. **SG-3 on EN-1.** Path counting and the path pair. §7.3 is its vector.
5. **Phase 0 sampling.** Independent of steps 3 and 4 once SG-1 replay
   exists.
6. **SG-1 on EN-2.** When the SMT backend exists and IR admits state nodes (ADR-018 DS-3).

### 9. What FSpec must specify

| ID | Item | Where |
| --- | --- | --- |
| QS-1 | The state-graph claim family in the shared grammar: `possible`, `always possible … from`, `unique path … from … to`, with keywords distinct from `reaches` (V1-TYPE-024); refusal of a temporal operator, an anchor or pre-state read, or a fairness constraint inside one | FSpec FR-390 |
| QS-2 | Semantics over a model subject: the state graph with no stutter step (GM-1), reachability (GM-2), state-only predicates (GM-3), the fixpoint `E(P)` and the truth of SG-1 and SG-2 (GM-4), paths and SG-3 (GM-5), the `over` binding (ADR-018 QS-5), and why fairness is not admitted (GM-7) | FSpec FR-390 |
| QS-3 | Open and closed nodes (GM-6) and which evidence is decisive in a partial exploration: a witness, a trap with a closed closure, a path pair through known nodes | FSpec FR-391 |
| QS-4 | Verdicts: V-9 (`proved`, `decisive-witness`) and V-10 (`refuted`, `closed-scope`), V-4 for a path pair, V-1 for SG-2 and SG-3, V-5 to V-7 as GV-5 states, V-8 for a form no candidate discharges (GE-3), and the `WellDefinednessUnchecked` inconclusive cause with its rule that `proved` waits for a completed exploration (GV-1, RU-5); extend FSpec FR-360's scope from infinite-trace results to state-graph results, with its five labels unchanged | FSpec FR-391, FR-360, FR-331 |
| QS-5 | The `GraphEvidence` wire (GX-1), with lasso witnesses and the trap's closure kind, its replay rules (GX-2 to GX-4), and the state-graph certificate as an accepted certificate kind with ADR-018 PC-1's label (GC-1 to GC-4), including trap replay as an exhaustive exploration from a recorded state | FSpec FR-393 and FR-394; FR-331 |
| QS-6 | FSpec FR-181: exhaustive exploration from a given state (the trap closure, GX-3) and the explored graph's edges as the subject of state-graph claims; FSpec FR-181-AC-5's replay covers witness paths | FSpec FR-181 |
| QS-7 | Request members: `witness_samples` in `ModelCheckLimits` with its published default 64, `max_walk_steps` with its published default 4,096, the seed with its published default 0, the search horizon recorded as a method parameter, and the settlement method in the terminal record (GE-2, GV-1); the typed `state_graph_forms` provider-manifest member (FSpec FR-331) and a negotiation that routes a form only to candidates advertising that exact FR-390 form (FSL FR-075; FSpec FR-290) | FSpec FR-392, FR-331, FR-290; FSL FR-075 |
| QS-8 | The deadlock-freedom item is added for subjects of state-graph items too (GM-8) | ADR-018 QS-12's FR |
| QS-9 | The GR-1 rows in the preservation table of ADR-021 QS-5 | FSpec FR-385 |
| QS-10 | Conformance vectors, each with expected verdict kind and evidence that must replay (validity is checked, not the exact evidence): (a) §7.1, `ReachesTwo` witnessed and `ReachesThree` refuted by a trap at the initial state; (b) §7.2, the trap at `Lost`, the `from` variant proved, the restart variant proved, and the deadlock-freedom item with and without `terminal when`; (c) §7.3, the path pair and the sequenced variant; (d) a cycle on a path to `Y`, refuted with a path pair; (e) a partial run: a trap found with `max_depth` reached elsewhere settles V-10, and a run with no trap and open nodes settles V-5; (f) replay disagreements: a witness whose last node fails `P`, a trap whose closure reaches the target, a path pair whose paths are equal | new TCs |

### 10. Rulings on the draft's questions

The owner ruled on the four questions the draft left open, on
well-definedness and on uncertified proofs, on 2026-10-01.

| ID | Question | Ruling | Rationale | Where it lands |
| --- | --- | --- | --- | --- |
| RU-1 | Initial-state quantifier for `possible` | **Every initial state**, the CTL reading | Every other verdict in ADR-018 and here quantifies over every initial state, and CTL reads a model that way. An author who means one start lists that one initial snapshot in the subject | SG-1, GM-4; a witness per initial state (GV-1, GX-1) |
| RU-2 | `from (Q)` on `always possible` | **Kept** | It states "recovery is possible from every non-lost state", and it costs nothing in the algorithm: the trap search reads `Q` at the candidate node | SG-2, GM-4, GV-2; §7.2 |
| RU-3 | How `unique path` counts | **Per `X` node** | Each reachable `X` node has exactly one path to `Y`; a refutation names the one node that fails, with a path pair or a trap from it | SG-3, GM-5, GV-2, GV-3 |
| RU-4 | Phase 0 default | **On by default**, `witness_samples` with a published default of 64, settable to 0. The result states how it was settled: a sampled witness with its seed and trace index, or exploration | Sampling is cheap and finds many witnesses before exploration does. Naming the method in the result keeps a sampled witness visible as one, and the verdict is the same either way. The seed has a published default, so a run with phase 0 on is reproducible | GE-2, §3 "Determinism", GV-1 "Settlement method", GX-1 |
| RU-5 | Whether a witness settles `possible` before exploration completes | **No.** A `possible` item, and any witness-settled state-graph item, settles `proved` only after exploration has ruled out a reachable undefined evaluation of the claim. A run that a limit stops, or that ends with open nodes, with a witness for every initial state settles `inconclusive`, `WellDefinednessUnchecked`: witness found, well-definedness unchecked. **Cost:** sampling speeds up finding witnesses and gives a budget-limited run a witness to report; it does not speed up the proof, which always costs a full exploration | Well-definedness is a property of every reachable state (ADR-018 UE-1 to UE-6), so a witness path cannot establish it, and a `proved` that an undefined evaluation elsewhere would refute is a false proof. The verdict then never depends on `witness_samples` | GE-2, GE-3, §3 "Determinism", GV-1, GV-7, "Settlement method" |
| RU-6 | How a proof without a core certificate checker settles | **`proved`, labelled `Uncertified`** (owner, 2026-10-01), never `inconclusive`. The state-graph certificate (GC-1) is checked in the core; a reduced proof has none | ADR-018 PC-1; the label goes per engine as its checker lands | GC-1 to GC-4 |

## Consequences

- An author states that something is possible, always still possible, or
  reachable in exactly one way, and gets `proved` or `refuted` from FSL's own
  explicit-state engine over a finite subject.
- Temporal claims keep one semantics, the trace evaluator; state-graph claims
  have a graph semantics of their own and never enter a temporal formula.
- Each form costs one pass over the retained graph after exploration, and one
  exploration serves every state-graph item of a subject.
- Every `proved` from a witness and every `refuted` replays without the engine
  that found it. A trap's unreachability is re-established by a fresh
  exploration of its closure, which costs replay the size of that closure.
- A partial exploration still refutes an item when its evidence is decisive:
  a trap with a closed closure refutes `possible` and `always possible`, and
  an undefined evaluation refutes any form, whatever else remains open. A
  `proved` from a witness waits for a completed exploration (RU-5), so
  sampling makes witnesses cheaper to find but never makes a proof cheaper;
  on a partial exploration a witness settles `inconclusive`,
  `WellDefinednessUnchecked`.

## Amendments made with this record

- ADR-018 §1: `ProofBasis` gains `Witness` and `InconclusiveCause` gains
  `WellDefinednessUnchecked` (GV-1, RU-5); the verdict kinds V-9 and V-10
  are this record's (GV-1, GV-2). §10 DL-3: the deadlock-freedom item is added for subjects of
  state-graph items too (GM-8).
- ADR-014 §6 item 4: a candidate's arm also decides whether it discharges a
  state-graph form (SG-4).

## Amendments to make on acceptance

- **ADR-021** (when accepted): PT-2 gains the three rows of §6; SYM-3's list
  of evaluated clauses gains the state-graph predicates (GR-2).
- **ADR-020** (when accepted): CO-3 notes that state-graph claims do not
  transfer and are checked on the concrete subject (GR-6).
- **ADR-013** O-16 and the `TerminalValue` row: `ProofBasis::Witness` maps to
  success; `InconclusiveCause::WellDefinednessUnchecked` maps to
  inconclusive.
- **ADR-011** §6.1 as laid out by ADR-029: layer A `fsl-analyze`'s
  `model_check` gains state-graph checking; `fsl-replay` gains the
  model-graph replay arm, `ProofBasis::Witness` and the state-graph verdict
  map.
- **FSpec FR-181**: QS-6.
- `spec/spec.md`: index row.

## Alternatives Considered

- **CTL operators inside temporal formulas.** Rejected (§1). A formula would
  lose its truth value on one trace, and every replay, monitor and engine
  that answers to ADR-018 SM-1 would need a second semantics. Mixed CTL and
  LTL is CTL*, whose checking costs more.
- **A general CTL fragment as its own family** (`EX`, `EU`, `AF`, `AU` and
  nesting). Not chosen. `EF` and `AG EF` cover the stated needs; each further
  operator adds an evidence shape and a replay rule. A later form joins the
  family as its own SG row.
- **`possible` by negating an invariant**, as TLC users do: check
  `always holds(not P)` and read its counterexample as the witness. Rejected.
  The claim would read as the opposite of what the author means, its
  `refuted` would mean success, and it cannot express `AG EF`.
- **Witness sampling as the only engine**, as in Quint's witnesses mode.
  Rejected. Sampling proves `possible` and decides nothing else; GE-2 keeps
  it as a fast first phase.
- **Witness sampling off by default.** Rejected (RU-4). Sampling is cheap,
  settles many `possible` items before any exhaustive exploration, and states
  in the result that it did.
- **`possible` from some initial state.** Not chosen. Every other verdict in
  ADR-018 and here quantifies over every initial state, and CTL reads a model
  that way. An author who means one start lists that one initial snapshot in
  the subject.
- **Fairness on state-graph claims.** Rejected (GM-7). Machine closure makes
  it change no verdict.
- **The trap's closure in the evidence**, as a list of state keys.
  Rejected. Replay must explore the closure to check it, and exploring it
  needs no list.
- **`decisive-counterexample` for a trap.** Not chosen. A trap's verdict rests
  on its whole closure being explored, which is FSpec FR-243's `closed-scope`.
- **Path counts beyond one** (`at most n`, `exactly n`). Not chosen for the
  first query. A refutation of "exactly `n`" by too few paths when `n > 1`
  has no finite counterexample short of the whole closure.

## References

- Owning ticket: Linear QSL-369. Built on ADR-018 (Linear QSL-366).
  Interacts with ADR-019 (Linear QSL-365), ADR-020 (Linear QSL-367) and
  ADR-021 (Linear QSL-368). FSpec FR-390 to FR-394 carry §9 (Linear
  STD-135).
- Later research, outside this record: Linear RES-40 (a planner whose plan
  is a `possible` witness, and a runtime monitor that asks whether recovery
  is still possible from the live state).
- H. Wayne, on properties TLA+ cannot express natively: `EF` and `AG EF`.
- Quint's `--witnesses` option: sampled witnesses for reachability.
- E. M. Clarke, O. Grumberg and D. Peled, *Model Checking*, MIT Press, 1999:
  CTL fixpoint checking, linear in the state graph.
- E. A. Emerson and A. P. Sistla, "Symmetry and model checking", Formal
  Methods in System Design, 1996; E. M. Clarke, E. A. Emerson, S. Jha and
  A. P. Sistla, "Symmetry reductions in model checking", CAV 1998: symmetry
  preserves CTL* over symmetric atoms.
- R. Gerth, R. Kuiper, D. Peled and W. Penczek, "A partial order approach to
  branching time logic model checking", Information and Computation, 1999:
  the further ample-set condition branching properties need.
