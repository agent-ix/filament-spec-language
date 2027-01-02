---
id: FR-126
title: "Check a temporal clause over every behaviour of a model (explicit-state)"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-015
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-016
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-018
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-075
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-101
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-120
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-123
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-124
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-125
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-142
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-143
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-144
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-167
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-169
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-170
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-176
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-177
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-178
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-179
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-181
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-182
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-183
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-215
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-217
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/NFR-139
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-621
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-361
    type: depends_on
---
# FR-126: Check a temporal clause over every behaviour of a model (explicit-state)

## Description

The `model_check` module of the `fsl-analyze` crate, layer A above the
qualified core (ADR-018 LA-1), SHALL decide a temporal item over a model
subject by exploring the product of the subject's state graph with the
item's property automaton (ADR-018 EN-1). It runs at stage S6c over edge E10
(ADR-011 §1, as amended by ADR-018). The product is a FR-101
`TransitionSystem` explored breadth-first by EN-1's own graph exploration,
in FR-101's canonical successor order and with FR-101's state keys, which
retains every product edge it explores (ADR-018 EN-1). A safety form needs the first
phase only. A liveness form adds a second phase that decomposes the
retained graph into strongly connected components (SCCs) and looks for a
fair accepting cycle. The engine returns a `ModelCheckOutcome`
(`fsl-replay`, ADR-018 LA-3) that FR-127 settles. When proof evidence is
explicitly requested, it may carry a certificate for FR-338's or FR-339's
core checker (ADR-018 PC-3, PC-4).

This requirement also governs the state budget of the direct protocol
reachable-state search, `ProtocolSystem::reachable`, in `fsl-eval`; that
search enumerates protocol states without a property automaton.

## Use case

A verification operator requests a liveness claim with weak fairness over a
small model. The engine examines every reachable product state and either
proves the claim over that subject, or returns the canonical lasso that
violates it under the stated fairness, or says which limit it reached, with
the limit's value and the FR-255 setting that raises it. Two runs with the
same subject, clause and limits give the same outcome and the same
counterexample.

## Inputs

```rust
pub struct ModelCheckRequest<'a> {
    pub subject: CheckSubject<'a>,
    pub item: ModelCheckItem<'a>,
    pub max_depth: Option<usize>,           // the search horizon k
    pub max_live_instances: Option<u64>,    // FR-209: method bound
    pub workers: usize,                     // Own worker rule and FR-255: `model_check.workers`, default 1
    pub fingerprint: Option<FingerprintOptions>, // None is exact state-key identity
    pub spill_memory_ceiling_bytes: Option<u64>,   // None keeps frontier and seen set in memory
    pub max_store_buffer: Option<u64>,      // FR-225: method bound
    pub max_messages: Option<u64>,          // FR-225: method bound
    pub limits: ModelCheckLimits,
    pub smt_encoding: SmtEncodingLimits,    // FR-315: the SMT encoding limits, `smt_encoding.*`
    pub smt_run: SmtRunLimits,              // FR-315: the SMT solver run limits, `smt.*`
}

pub struct FingerprintOptions {
    pub bits: FingerprintBits,
    pub seed: FingerprintSeed,
}
pub enum FingerprintBits { Bits64, Bits128 }
pub struct FingerprintSeed([u8; 32]); // request form: 64 lowercase hexadecimal digits

pub enum CheckSubject<'a> {
    Model(ModelSubject<'a>),                // FR-125
    Protocol(ProtocolSubject<'a>),          // FR-205; checked as FR-215 states
}

pub enum ModelCheckItem<'a> {
    Clause(&'a CheckedTemporalClause),      // FR-123, with its PropertyForm
    DeadlockFreedom,                        // FR-124
}

pub struct ModelCheckLimits {
    pub limits: Limits,                     // FR-101: max_states, max_transitions
    pub max_automaton_states: u64,
}

pub fn check_model(
    request: ModelCheckRequest<'_>,
    cancel: &Cancel,                        // ADR-029 FR-276
) -> Result<ModelCheckOutcome, ModelCheckRefusal>;
```

The fingerprint and spill options apply to every exact state-key exploration
in this model-checking lane, independent of item kind and request adapter. Each
adapter carries both options into every underlying state or product search; it
does not silently fall back to exact in-memory search for a route or an alias.

The request adapter passes the paired `EvidenceMode` separately to the engine (FR-127). `Off` is the default; `Checked`
requests both evidence construction/emission and independent checking where
the selected route supports them. The request does not expose separate
check-only or write-only switches. Mathematical conditions for the answer,
concrete witness construction, candidate order, and search bounds are the
same in both modes.

| Search route | Request and forwarding | Clean inexact completion owner | Requested replay and settlement owner |
| --- | --- | --- | --- |
| Model clauses, invariants and derived deadlock freedom (FR-126) | `ModelCheckRequest` to `check_model` | FR-127 | FR-128 replay, then FR-127 |
| Protocol model checking (FR-215) | `ProtocolCheckRequest` to `check_protocol`, which forwards the options into the protocol transition search | `settle_protocol_check` using FR-127's terminal semantics | FR-217 replay, then `settle_protocol_check` |
| Shared state-graph exploration and derived deadlock checking (FR-167) | `StateGraphRequest` into the shared subject exploration before per-item decisions | FR-169 using FR-127's inexact cause | FR-170 replay, then FR-169 |
| Universal, forall-exists, projection-aligned and step-relation hyperproperties (FR-176 through FR-179) | The route's `ModelCheckRequest` forwards the options through each subject pre-check into its `HyperCheckRequest`, witness-set or relation search | FR-182 using FR-127's terminal semantics | FR-183 replay, then FR-182 |
| Single-existential hyperproperties (FR-181, HP-5) | `SingleExistentialRequest` forwards the options to each instance's product search | FR-169 using FR-127's inexact cause | FR-170 replay, then FR-169 |
| Refinement safety and liveness products (FR-142, FR-143) | `RefinementCheckRequest` forwards the options to its concrete-state and refinement-product search | FR-144 using FR-127's terminal semantics | FR-145 replay, then FR-144 |

The named settlement owners retain the same FSpec `inconclusive` /
`fingerprint-collision-bound` result for a clean inexact completion. A replayed
candidate uses that route's ordinary evidence and verdict mapping. These routes
all preserve the requested width, seed and spill ceiling through their request
adapters; none may translate a completed fingerprint search into exhaustive
proof, refutation, or a state-graph trap solely because no candidate was found.

`max_states`, `max_transitions` and `max_automaton_states` are
caller-raisable ADR-014 B-5 budgets of FSL's own provider (ADR-018 §1,
IV-6), raised by the settings `model_check.max_states`,
`model_check.max_transitions` and `model_check.max_automaton_states`
(FR-255's engine table). `ModelCheckLimits::default()` takes `limits` as FR-101's
`Limits::default()` (`max_states` 10,000,000, `max_transitions`
100,000,000) and publishes `max_automaton_states` 1,048,576 (2^20). A request
raises any of them; reaching one settles `incomplete`,
`LimitReached{limit, value, setting}` (V-7, FR-127, FSpec FR-331), and
every terminal record states the values used and whether one was reached.
`ModelCheckOutcome`, `ModelCheckLimits` and `ModelCheckLimit` are
`fsl-replay` types (ADR-018 LA-5). `max_depth` is the search horizon `k`
of a bounded search, a request member beside the limits and never one of
them: a run that completes it settles V-5, and the result states
the `k` it used. `None` sets no horizon. `max_live_instances` is a method bound, a request member beside
`max_depth` and never one of the limits: a bound on the explored state space
of a protocol subject that every result states. FR-209 specifies its
meaning, its published default and the `InstanceBoundReached` outcome it
settles, and FR-215 specifies how this engine checks a protocol subject.
`max_store_buffer` and `max_messages` are method bounds of the same kind
for a subject with a weak `parallel`; FR-225 specifies their meaning, their
published defaults and the `MemoryBoundReached` outcome they settle.
The behaviour below is stated for a model subject. The subject's caller
evaluation bounds and `ExpansionLimits` travel in the `ModelSubject` (FR-125).

`fingerprint` is absent for exact state-key identity and is present for opt-in
inexact exploration. The reader refuses any width other than 64 or 128 before
constructing the subject or exploring a state. The caller supplies a 32-byte
seed sampled uniformly and encoded as 64 lowercase
hexadecimal digits. For each full canonical state-key byte string `k`, the
engine computes HMAC-SHA-256 keyed by that seed and uses the first `b` output
bits, where `b` is the selected width. Equal requests and seeds therefore
select the same fingerprints and exploration order.

For a discrete liveness product the canonical input pairs the model state
with the complete reached remainder, including phase, signed assertions,
past memory, and reached acceptance. Only the opt-in route feeds that input
to the HMAC writer. The shared discovery store receives the selected digest.
Exact liveness compares the model key and the typed remainder directly.

Let `fingerprint_key_inputs` count every fingerprint-key input occurrence in
the run: initial state keys and successor candidates, including repeated
occurrences. This count `N` conservatively bounds the number `q` of distinct adaptive queries
(`q <= N`), because candidates discovered later can depend on earlier
fingerprints. For a uniformly sampled seed, the collision probability is
bounded by `min(1, N(N - 1) / 2^(b + 1) + Adv^prf_HMAC-SHA-256(q,t))`, where
the first term is the birthday bound for a uniform random function and
`Adv^prf_HMAC-SHA-256(q,t)` is the distinguishing advantage for at most `q`
adaptive queries and the run's work bound `t`. The bound is over seed
selection, not a claim that an arbitrary fixed seed has a random outcome.
Counting every occurrence keeps the reported `N` sound without requiring the
inexact store to distinguish exact keys after a collision. This is a
collision-risk bound, not a proof certificate.

`spill_memory_ceiling_bytes` is absent for the in-memory strategy and, when
present, is a positive caller-selected ceiling for the resident frontier and
seen-set stores, including their indexes and buffers. The engine spills those
stores as needed; it preserves FR-101's canonical breadth-first discovery and
budget order when reading them back. The ceiling does not change the model,
item, limits, successors or answer. Its `0` value is refused before
exploration. FR-139 permits only the run-scoped scratch writes and cleanup
specified there.

`ModelCheckRefusal` holds FR-106's `AdmissionFailure` from building the
subject's `ModelSystem`, FR-101's `NotSimulated::RequiresBound`, or
`CaptureRead { clause, capture }` (FR-337 "Capture observation"), the
clause's checked `holds` condition reading a capture that is not keyable,
whose unbounded values admit no finite product key. A condition that reads
only keyable captures is decided, each obligation evaluated and keyed with
its capture vector (FR-338 "Capture vectors and bound instances").

`ModelCheckRefusal` also has `SpillStorage { store, operation, category,
segment }` when spill storage creation, reading, writing, flushing, integrity
checking, closing or cleanup fails. `store` is `frontier` or `seen-set`;
`operation` is `create`, `read`, `write`, `flush`, `verify`, `close` or
`remove`; `category` is `permission-denied`, `no-space`, `invalid-data` or
`other`; `segment` is the run-local segment ordinal when one exists. The
refusal contains no path or platform-specific error text. It returns before
any terminal record or certificate is produced. It is not a model verdict.
A positive ceiling reached when exploration cannot continue within it even
after spilling returns `Stopped { cause: ResourceExhausted, limit:
Some(ReachedLimit { limit: SpillMemoryBytes, value: ceiling_bytes }) }`;
FR-127 settles it `incomplete` with setting
`model_check.spill_memory_ceiling_bytes`. A zero or malformed ceiling is
refused before exploration.

## Outputs

`ModelCheckOutcome` is one of:

- `Holds { basis: ProofBasis::Exhaustive, certificate: Option<ProofCertificate> }`:
  every reachable product state was examined and no violation or fair
  accepting cycle exists (V-1). A certificate is present only when
  proof material was requested; otherwise it is `None`. When present,
  `ProofCertificate` is
  `Closure(ClosureCertificate)` for a safety item and
  `Component(ComponentCertificate)` for a TP-4 item (ADR-018 PC-3, PC-4);
- `Violated(TemporalCounterexample)`: the canonical counterexample (§
  "Counterexamples"), which is independently replayed only when `EvidenceMode::Checked` is
  requested (FR-128) (V-4),
  including one whose `kind` is `UndefinedEvaluation{where, cause}`;
- `BoundReached { depth }`: the run completed its search horizon
  `max_depth`, `depth` being that horizon, with no counterexample (V-5);
- `Undecided(InconclusiveCause)`: `UndecidedSuccessor`, `NoInitialState` or `NoInstance`
  (V-6);
- `Stopped { cause: IncompleteCause, limit: Option<ReachedLimit>, evaluation_stop: Option<StopRecord> }`: a model-check bound, evaluator bound or cancellation stopped the run before it completed its method (all settle V-7, `incomplete`, FR-127). `ReachedLimit{limit: ModelCheckLimit, value: u64}` names a model-check or expansion limit and its configured value. `ModelCheckLimit` is `MaxStates`, `MaxTransitions` or `MaxAutomatonStates` (members of `ModelCheckLimits`), `SpillMemoryBytes` for `spill_memory_ceiling_bytes`, or `MaxCandidates` from `ExpansionLimits`. Evaluation stops use FR-286's common `StopRecord`; it identifies the reached value, search, live-frame, storage or deadline bound, carries its setting and bound, and contains no kernel counter or charge point. Each model-check limit has exactly one FR-255 setting that raises it,
  which FR-127 writes in the record: `model_check.max_states`,
  `model_check.max_transitions` and `model_check.max_automaton_states` for
  the three `ModelCheckLimits` members, `model_check.spill_memory_ceiling_bytes`
  for `SpillMemoryBytes`, and `expansion.max_candidates` for `MaxCandidates`.
  Evaluation stops retain the setting carried by the common `StopRecord`;
  model-check and candidate bounds retain their named settings. Cancellation
  has `limit: None`.
- `FingerprintComplete { fingerprint_bits, fingerprint_seed,
  fingerprint_key_inputs }`: the inexact search completed without finding
  route evidence that can settle the item: a counterexample, witness, trap or
  other decisive candidate. It carries the selected width, exact 32-byte seed
  and the count of all canonical-key input occurrences, including repeats. It
  carries no proof basis or certificate and is never `Holds`. The collision
  risk bound is calculated from these fields under the HMAC-SHA-256 PRF model
  specified above. FR-127 settles it `inconclusive` with the FSpec FR-331
  cause `fingerprint-collision-bound`, retaining its width, seed and input
  count. It has no proof basis or certificate.

Each variant carries the run's statistics: product states, product edges,
automaton states and the depth reached.

In fingerprint mode, a reproduced counterexample is returned as the ordinary
`Violated(TemporalCounterexample)` and follows FR-128's exact replay path. A
completed run with no candidate violation is an inexact completion carrying
the fingerprint width, seed and `fingerprint_key_inputs`; it has no proof
certificate and cannot be represented as `Holds`. FR-127 maps it to an
`inconclusive` terminal record with FSpec FR-331 cause
`fingerprint-collision-bound`, carrying the selected width, seed and input
count and no proof basis or certificate.

For spilled runs, a counterexample, certificate, statistics and settlement are
byte-equal to an in-memory run with the same request, except that the optional
fingerprint mode's inexact completion carries its seed and candidate count.
Spilling never changes canonical order, state identity or result bytes.

## Behavior

### Direct protocol reachable-state search

`ProtocolSystem::reachable` SHALL require a caller-supplied `max_states`
budget, admit each distinct canonical state at most once including initial
states, and before admitting a state beyond that budget return
`ReachRefusal::Limit(Limit::States(max_states))` with no partial successful
graph, independently of worker count.

The call takes `reachable(worker_limit, max_states)`, where `worker_limit`
is a nonzero worker count and `max_states` is a `usize`. Every caller supplies
the budget explicitly; this API has no default state budget. `Limit` is the
existing `fsl_eval::simulation::frontier::Limit` type. State equality is
equality of the full canonical state key under the supplied protocol
system's key policy; a second occurrence of an admitted key consumes no
additional state budget. An empty frontier completes the search successfully
when the number of distinct admitted states is at most `max_states`,
including exactly the budget. With a nonempty initial set and `max_states`
zero, the first distinct initial state causes the limit refusal.

### Pre-check

- Before any expansion, the engine SHALL classify every root of the subject
  (FR-120 `domains()` under the subject's universes). If a root is
  unbounded, then the engine SHALL return
  `ModelCheckRefusal::RequiresBound` with FR-101's `RequiresBound` and
  explore no state.
- After that classification and before any expansion, the engine SHALL
  return `ModelCheckRefusal::CaptureRead` for a clause some `holds`
  condition of which reads a capture that is not keyable (FR-337 "Capture
  observation"), under every profile, property form and activation (`on
  origin` included), exploring no state, and naming the first such capture in
  source order. A clause whose conditions read only keyable captures is
  explored: each live obligation is evaluated under its own capture vector
  and its automaton key carries that vector and, over a protocol subject, its
  bound protocol instance (FR-338 "Capture vectors and bound instances"). An admission
  failure or `RequiresBound` is returned instead when it applies, because the
  system is built, and the domains classified, first.

### Property automaton

- The translation SHALL construct canonical structural states by
  [FR-338](FR-338-check-an-en-1-closure-certificate.md)'s closed state
  algebra and encode them as its `AutomatonStateKey` octets. This is the
  normative basis for the translator's public state identity, including
  TP-4 states used by the component checker. A graph's local numbering
  SHALL NOT substitute for it. The letter update SHALL occur on every
  protocol position; interval distance SHALL advance only on ADR-027
  PB-3 counted steps (terminal stutter included). FR-338 defines upper
  distance-region closure and the IV-2 shift of open-upper until/release.
  For protocol future intervals it SHALL also perform FR-338's
  checker-owned non-progress acceptance construction; first-phase closure
  alone SHALL NOT certify a pending finite eventuality on an admitted
  zero-counted lasso. This derived verification obligation preserves the
  checked source form and its actual fairness set. A violation uses the
  existing lasso evidence when proof material is requested; requested
  independent certification of closure requires the core acceptance check in addition to
  bad-prefix closure. FR-338's typed
  Stopped result is propagated through FR-127 as Incomplete with the
  actual limit/value/setting or cancellation source; it is never converted
  to an accepted closure or CertificateRejected.

- For a `BoundedMltl` (TP-2) clause the engine SHALL build a deterministic
  finite monitor over positions, for activation `on origin` and for
  activation `on each` (ADR-018 TP-2).
- For a clause of any property form (TP-1 to TP-4) whose `on each`
  activation has a `when` condition, the engine SHALL read the condition through the letter seam for
  the instance at every position the monitor reads, before it reads the
  clause's atoms, and the clause SHALL activate at the positions where it is
  true. A guarded activation starts only at an activation position: a model
  position or an infinite-trace terminal stutter position, which reads the
  condition on the real last model state's letter. A terminal
  false-extension position is not one: it reads no condition and adds no
  activation, whatever the guard term (a constant `true` guard included)
  (FR-338 "Guarded `on each` activation"). A condition with no value at a position the monitor reads SHALL end
  the run with `kind: UndefinedEvaluation` located at the activation, as an
  undefined atom does (UE-1); it is never read as false. A partial-order run
  SHALL include the condition's footprint in the atoms'. When
  proof material is requested, a TP-1, TP-2 or TP-3 clause's `Holds` SHALL
  carry the `ClosureCertificate` of every explored product state, and a TP-4
  clause's `Holds` the `ComponentCertificate` (§ "Certificates"), keyed by
  FR-338's guarded activation (`"each-when"`); FR-127 settles it `proved`
  when FR-338's, respectively FR-339's, checker accepts it. S4 emits a guarded clause's
  node with its trigger and guard term (FR-337 "`on each` activation at
  S4"), so the checker resolves the clause root in the recompiled package.
  A request whose clause root the recompiled package does not hold is
  refused by that checker and settles `failed`.
- When proof material is requested, an infinite-trace TP-1 or TP-3 clause
  with an unguarded `on each` activation over a model subject SHALL carry the
  `ClosureCertificate` of every explored product state in its `Holds`, keyed
  as FR-338 "Unguarded `on each` TP-1 and TP-3 clause" states; FR-127 settles
  it `proved` when the checker accepts it. A TP-3 clause over a protocol subject
  carries the certificate FR-338 "TP-3
  clause over a protocol subject" states, and a clause with a future interval
  is `Holds` only when no fair zero-distance cycle keeps its debt open.
- For a `ReachableInvariant` (TP-1) or `Safety` (TP-3) clause and for a
  `DeadlockFreedom` item, the engine SHALL build a deterministic bad-prefix
  monitor: the automaton of the formula itself, trimmed to the states from
  which some infinite run is accepting, then determinized by subset
  construction, whose one rejecting state, the empty subset, is reached
  exactly when the prefix read is a bad prefix (ADR-018 SM-6).
- For a `Liveness` (TP-4) clause the engine SHALL build a generalized Büchi
  automaton for the negation of the formula. For a TP-4 clause with a
  guarded `on each` activation it SHALL build FR-338's guarded automaton
  ("Guarded TP-4 clause"): a waiting phase that reads every letter and may
  select one activation at an activation position whose condition
  reads true, an active phase that runs the negated formula from that
  position, and an activation acceptance set of the active states, so an
  infinitely waiting run is never accepting.
- The engine SHALL track past subformulas as automaton state, so the
  product needs no unrolling.
- The engine SHALL translate each interval operator under infinite-trace by
  ADR-018 IV-3's counter construction: for each occurrence it keeps the
  occurrence's open obligations, merged into one that subsumes them. For
  lower bound 0 over an operand with no interval operator the occurrence
  keeps one counter with `b + 1` values; a past interval operator with
  lower bound 0 keeps one counter of positions since its operand last held,
  saturating past `b` (the ages `0..=b` and one saturated value, `b + 2` values); an `[a,*]` occurrence keeps a shift counter with
  `a + 1` values, then the unbounded operator's states; any other
  occurrence keeps a set of offsets in `[0, b]`.
- The engine SHALL materialize automaton states as the product exploration
  reaches them, counting distinct automaton states with checked arithmetic.
  If the count would exceed `max_automaton_states`, then the engine SHALL
  stop and return `Stopped{cause: ResourceExhausted, limit:
  Some({MaxAutomatonStates, value})}`.
- For a `DeadlockFreedom` item the engine SHALL use the monitor of `always
  holds(not deadlocked)`, where `deadlocked` is FR-124's classification.

### First phase

- The product SHALL be a `TransitionSystem` whose state is (model state,
  automaton state) and whose key is (FR-101 state key, automaton state
  index), where the index is storage local to that explored graph and
  the corresponding property key is FR-338's complete canonical structural
  state. Its initial states SHALL be each subject initial state paired with
  each automaton state in the automaton's set of successors of its initial
  state on position 0; a deterministic monitor has one, a generalized Büchi
  automaton may have several (ADR-018 §6's `(0, 0, q0)` and `(0, 0, q1)`).
- The engine SHALL explore the product breadth-first in FR-101's
  canonical successor order, keyed by FR-101's state keys, and retain
  every explored product edge.
- For each position the claim reads (FR-125), the engine SHALL read the
  position's letter when it creates the product state for that position,
  before it steps the automaton on it.
- If an atom of the letter evaluates `Undefined`, then the engine SHALL end
  the first phase with a violation whose counterexample has `kind:
  UndefinedEvaluation{where, cause}` (ADR-018 UE-1, UE-2), for every
  property form and for a `DeadlockFreedom` item whose `terminal when`
  predicate evaluates `Undefined` at a terminal state.
- When the exploration reaches the monitor's rejecting state, the engine
  SHALL end the first phase with a violation.
- The engine SHALL end the first phase at the first product state in
  FR-101 canonical breadth-first order whose letter is undefined or whose
  monitor state rejects. An undefined position SHALL rank like any other
  violation: the shortest prefix first, then canonical transition order
  (ADR-018 UE-4).
- When a model state's FR-120 expansion gives no successor and FR-124
  classifies it as deadlocked, the engine SHALL end a `DeadlockFreedom`
  item's first phase with a violation (ADR-018 DL-7).
- Under a bounded profile, at a terminal model state the engine SHALL close
  a TP-2 monitor by the profile's closed-boundary rule: it reads the
  remaining positions of the horizon with every atomic predicate false and
  every constant unchanged (FSpec FR-091), and the item is violated when
  that closure reaches the rejecting state.
- Under infinite-trace, a terminal model state SHALL contribute one terminal
  stutter edge from each of its product states (FR-125).
- If an expansion records `ContractUndetermined` with an `Undefined`
  evaluation (an undefined precondition guard or postcondition
  conjunction, FR-120), then the engine SHALL end the first phase with a
  violation whose counterexample has `kind: UndefinedEvaluation{where,
  cause}`, `where` at the expanded state's position (ADR-018 UE-6).
- If an expansion records `ContractUndetermined` with only `Refused`
  evaluations, then the engine SHALL return
  `Undecided(UndecidedSuccessor)`.
- When the subject has no initial state, the engine SHALL return
  `Undecided(NoInitialState)`.
- If an expansion stops because a clause evaluation reaches a caller value,
  search or storage bound, or because it reaches `max_candidates`, then the
  engine SHALL return `Stopped{cause: ResourceExhausted}` with the common
  `evaluation_stop` record for the evaluator bound, or the configured
  `MaxCandidates` limit for that expansion bound.
- If the evaluation of a letter atom, of an `on each` activation's `when`
  condition or of a `terminal when` predicate returns a stopped outcome, then
  the engine SHALL preserve its common `StopRecord` in `evaluation_stop`.
  The position's letter is then not known, so the run reports no violation
  and no proof.
- When the exploration reaches `max_states` or `max_transitions`, the
  engine SHALL return `Stopped{cause: ResourceExhausted, limit:
  Some({MaxStates | MaxTransitions, value})}`. When the `Cancel` handle is
  cancelled, checked at each bounded evaluation checkpoint (ADR-029 FR-276),
  the engine SHALL return `Stopped{cause: Cancelled, limit: None}`.
- The engine SHALL take the worker count of FR-101 "Workers" from
  `workers`, setting `model_check.workers`.
- Every positive worker count SHALL preserve values, errors, verdicts,
  findings and canonical result order. Search-bound results retain their
  specified bound and canonical frontier. Route-local capacity and
  cancellation outcomes may differ; no route must reproduce another route's
  stop record or observation position.
- The engine SHALL refuse `workers` 0 with `ModelCheckRefusal::Workers`,
  catalog code `invalid_runtime_input`/`invalid-value`, before any check.
  It SHALL accept `workers` above 1 for every claim kind and engine of this
  requirement, over every subject.
- The engine SHALL apply each route's search bounds (`max_states`,
  `max_transitions`, `max_automaton_states` and `max_candidates`) at its
  canonical search boundary. Route-local capacity and caller cancellation
  need not match another worker count's observation position.
- The engine SHALL NOT make `workers` a member of the certificate, the
  record or the obligation identity.
- With `max_depth = Some(k)`, the engine SHALL expand every product state at
  depth below `k` and retain its edges. When it reaches depth `k` with no
  first-phase violation, a safety item SHALL return `BoundReached{depth:
  k}`, and a TP-4 item SHALL run the second phase over the retained graph
  and return `Violated` when a candidate passes, `BoundReached{depth: k}`
  otherwise.
- When a safety item's (TP-1, TP-2, TP-3, deadlock-freedom) first phase
  completes with an empty frontier and no violation, the engine SHALL
  return `Holds{basis: Exhaustive}`. When proof material is requested, it
  also carries a `ClosureCertificate` holding every explored product state:
  its model state's state key (the canonical byte string of the state) and
  its automaton state's canonical key (ADR-018 PC-3).

### Second phase (TP-4)

- The engine SHALL run the second phase only when the first phase ended
  with no violation.
- The engine SHALL decompose the retained product graph into SCCs,
  ordered by least vertex index and never in hash-map iteration order.
- The engine SHALL treat an SCC as a candidate when it is non-trivial (it
  has an edge) and holds a state of every acceptance set of the
  generalized Büchi automaton.
- **Fairness filter.** The engine SHALL pass a candidate when, for every
  constraint of the clause's fairness set, it holds an edge whose
  transition identity belongs to the constraint, or a state where the
  constraint is not enabled (ADR-018 FA-4). A transition identity is
  enabled at a state when FR-120's successor relation gives it a successor
  there; a `Whole` constraint is enabled when any of its identities is; the
  stutter edge belongs to no constraint and enables none.
- The filter SHALL be one function over an SCC and the fairness set, with
  one rule per `FairnessKind` (ADR-018 FA-5).
- When a candidate passes, the engine SHALL return `Violated` with the
  canonical lasso. When the first phase completed with an empty frontier
  and no candidate passes, the engine SHALL return `Holds{basis:
  Exhaustive}`.

### Bindings and ranking

**Which binding the item reports.** These two rules hold for every clause
item, safety (TP-1 to TP-3) and TP-4 alike.

- The item SHALL be refuted by the first refuted binding of the clause's
  `over` parameter in FR-125's canonical instance order (population, then
  universe list order) (FR-621 "Items over several claim instances", FSpec
  FR-361), also when an earlier binding is undecided, reached a bound, reached
  a constraint or ended on a per-binding limit (`max_candidates`,
  `max_automaton_states`). A refutation the run found SHALL NOT be replaced by
  an earlier binding's outcome that is not a refutation. The counterexample
  SHALL name the reported binding. A run-level end (the bullets of "TP-4
  items") is not a per-binding end.
- Depth, state order and lasso length SHALL rank findings within one
  binding only, never findings of different bindings.

**Safety items.** A safety item's search covers its bindings together, each
with its own monitor state. When it reaches a violation of one
binding, the engine SHALL look for a violation of the bindings before it
under what remains of the run's limits, and SHALL report the violation it
holds when it finds none, whether that search proves them or ends without
deciding them.

**TP-4 items.** Where a rule of "Pre-check", "First phase", "Second phase
(TP-4)" or "Model-only pass (TP-4)" says the engine returns an outcome from a
product, that is the outcome of that product's binding. The pre-check
outcomes, which precede every product, are the item's.

- The engine SHALL explore one product for each binding, taking the bindings
  in canonical instance order, and SHALL complete the required phases of one
  binding before it decides the next. For a binding, the engine SHALL return
  its first-phase violation if one is found; when the first phase completes
  without a violation, it SHALL run the second phase for that binding and
  return its lasso violation if one is found. Within a binding, the engine
  SHALL retain the first phase's canonical breadth-first finding and the
  second phase's canonical lasso selection, including its shortest
  stem-and-loop witness.
- The engine SHALL decide no binding after a refuted one.
- When a binding ends undecided, at a bound, or on `max_candidates` or
  `max_automaton_states`, the engine SHALL decide the next binding. This
  covers `Undecided(UndecidedSuccessor)`, `BoundReached` at `max_depth` and
  every outcome that reports a method bound or a constraint reached. Each
  such limit applies to one binding: each binding's product has its own
  depth horizon and its own automaton-state count, and `max_candidates`
  counts one expansion (FR-120). An expansion that stops with no named limit
  also ends that binding only. A binding's own bound-limited, message-limited,
  instance-limited and constraint-boundary states settle that binding only
  (ADR-025 MB-4 within a binding), and another binding's refutation SHALL be
  reported past them.
- The run-level ends are exactly `max_states`, `max_transitions`, caller
  evaluation bounds, `analysis.retained_bytes` (FR-255) and cancellation; the
  digital-clock route (FR-243) adds its subject-level `model_check.max_clocks`.
  When one stops a binding, the engine SHALL decide no later binding. After an
  earlier binding that is not proved, a run-level end other than cancellation
  gives the outcome of the first such binding, and gives the stopped
  binding's own outcome only when no earlier binding is not proved.
- When no binding is refuted, the engine SHALL return a proof only when
  every binding is proved, and otherwise the outcome of the first binding in
  canonical order that is not proved. A binding the run did not decide is
  not proved. A run cancelled before it refutes a binding SHALL return
  `Stopped{cause: Cancelled, limit: None}` (FR-276), whatever an earlier
  binding's outcome.
- The run's `max_states` and `max_transitions` SHALL be shared by every
  binding; the run's `automaton_states` SHALL be the largest count of any one
  binding; the run's `product_states` SHALL be the sum over bindings.

### Model-only pass (TP-4)

- Where the negation automaton has no move on a position's letter, the
  engine SHALL NOT create a product state for that position.
- The engine SHALL still read the letters and the contract conjunctions of
  that model state and of every model state reached from it that no product
  state covers, in a model-only pass (ADR-018 UE-1, UE-6).
- The engine SHALL rank the pass's findings with the same binding's product
  findings using the first-phase canonical breadth-first order; a product
  finding wins a tie at equal depth. The engine SHALL finish this binding's
  model-only pass before it decides a later binding.
- If the pass reads an undefined letter or contract conjunction, then the
  engine SHALL end the first phase with the `UndefinedEvaluation` violation.
- If the pass reads a refused contract conjunction, then the engine SHALL
  return `Undecided(UndecidedSuccessor)`.
- The pass SHALL charge each state it creates to `max_states` and each edge
  it follows to `max_transitions`, and exhausting either SHALL settle
  `Stopped{ResourceExhausted, {MaxStates | MaxTransitions, value}}`: an
  uncharged pass would be unbounded.
- The engine SHALL count a state of the pass in no product-state or
  product-edge total, so ADR-018 §6's example reports 15 product states per
  bound instance whatever the pass reads.
- With `max_depth = Some(k)` the pass SHALL read positions to depth `k` and no
  further.

### Liveness proofs and guarded liveness clauses

- The engine SHALL decide a TP-4 clause with a guarded `on each` activation
  through both phases over the guarded automaton: a second-phase candidate
  SHALL hold a state of the activation set, as of every other acceptance
  set, before the fairness filter runs. A strong constraint is decided by
  FR-130.
- When proof material is requested, a TP-4 item SHALL carry the
  `ComponentCertificate` that FR-339's checker accepts. When the first phase
  completed with an empty frontier and the second phase finds no fair
  accepting cycle, the engine SHALL return `Holds{basis: Exhaustive}`. A run
  stopped by `max_depth` is unaffected and returns `BoundReached`.

### Counterexamples

- The canonical stem SHALL be the first path in FR-101 canonical
  breadth-first order to the first passing SCC.
- The canonical loop SHALL be ADR-018 CX-5's greedy walk over the passing
  SCC `C` from its entry state `e`, the stem's last state. The obligations
  are one state of each acceptance set and each fairness obligation of
  `C`; a weak constraint's obligation is discharged by an edge of `C` that
  takes it or by a state of `C` where it is disabled. Starting at `e`, with
  the obligations `e` discharges removed, the walk repeatedly appends the
  path, inside `C`, to the nearest state or edge that discharges an open
  obligation (nearest by edge count; among the nearest candidates, the one whose path from the current state has the
  lexicographically smallest sequence of edge ordinals in canonical transition order, a state obligation
  competing with an edge obligation on the same footing) and removes every obligation that path
  discharges. With none open, it appends the shortest path inside `C` back
  to `e`, ties broken by canonical transition order, or the shortest cycle
  through `e` when the loop would otherwise be empty.
- A safety counterexample SHALL be the canonical path to the first violating
  product state. An undefined-evaluation counterexample SHALL be the
  canonical path to the first product state whose letter is undefined, for
  every property form; its `where` SHALL be that state's position and its
  `cause` the `UndefinedRecord` FR-125 returns there (ADR-018 UE-3). A deadlock counterexample SHALL be the canonical path to
  the first deadlocked state (ADR-018 DL-4).
- The counterexample SHALL be a `TemporalCounterexample` over the model
  subject: the index of its initial state in `subject.initial`; its steps in
  the `CounterexampleSteps::Model` arm (FR-128), each step as its FR-120
  transition identity and its post-state's
  `filament.simulation.state-key/v1` state key, which selects the step's
  successor among the post-states of its transition identity; the loop
  entry, when there is a loop; the terminal stutter marker, when the loop
  is the stutter step, and on a formula counterexample of a safety clause
  whose last position is the terminal stutter step, which the prefix does
  not list and the length counts; the `over` binding; the fairness set; and `kind`:
  `Formula`, `Deadlock` for a deadlock-freedom violation, or
  `UndefinedEvaluation{where, cause}`.
- Its length SHALL be its number of transitions, stem and loop together.
- For a TP-4 clause with a guarded `on each` activation, the counterexample
  SHALL be the canonical lasso of the guarded product, whose stem's product
  states change from waiting to active at the selected activation. FR-128
  replays it with the condition read through the same letter seam; the
  lasso is a refutation when the formula is false from some position of it
  whose condition reads true.

### Certificates

- For a TP-4 item that holds, the engine SHALL return a
  `ComponentCertificate`: the `ClosureCertificate` of every explored product
  state, and the second phase's SCCs in topological order, each with the
  first witness that holds for it in the order `Trivial`,
  `MissingAcceptance{set}` (the lowest such set), `UnfairWeak{constraint}`
  (the first such constraint in FR-339's resolved-constraint order: FR-123's
  order over a model subject, FR-339 "Protocol subjects" over a protocol
  subject), `UnfairStrong{constraints, sub}`
  (FR-130), and, for an `ra` subject, `UnfairVisibility{constraints, sub}` (ADR-025 MF-2), whose `constraints` index the visibility pairs resolved per (thread, location) (FR-339) (ADR-018 PC-4).
  When strong constraints and visibility pairs both fail on one component,
  its witness is the `UnfairStrong`, and the failing pairs that still load
  an edge among the remaining states are stated as one `UnfairVisibility`
  over those states, the only member of the `UnfairStrong`'s `sub`.
- The certificate SHALL be a function of the subject, the item and the
  limits, and SHALL list every sequence in the following order, so two runs
  over the same inputs produce equal certificates:
  - **Closure states.** The closure's `states` SHALL be ascending by
    `ProductStateRef`: the `model_state` key octets, then the
    `automaton_state` octets, ascending unsigned lexicographic (FR-338's
    locus order), with no duplicate.
  - **Bindings.** Every component of one `over` binding's product SHALL
    precede every component of a later binding's, the bindings in FR-125's
    canonical instance order. No edge joins two bindings' products, so this
    order is topological.
  - **Components within a binding.** A component's vertex index is the least
    FR-101 canonical breadth-first index, in its binding's product, of any of
    its states. The components SHALL be listed one at a time: next is the
    component with the least vertex index among those not yet listed whose
    every predecessor component (one with an edge into it) is already
    listed. The order is topological, and it is the least-vertex order
    whenever that order is itself topological.
  - **States within a component.** A component's `states` SHALL be
    ascending by `ProductStateRef`, as the closure's are, so its first
    listed state is its least.
  - **Refinements.** A `sub` SHALL list the components of the refined
    subgraph (the states at which no listed strong constraint is enabled,
    or the component's states without the edges that load a listed pair)
    by the same component rule over that subgraph, with the vertex indices
    of the binding's product, each with the first witness that holds for
    it in the witness order above.
  - **Constraint lists.** `UnfairStrong.constraints` and
    `UnfairVisibility.constraints` SHALL be ascending by resolved
    constraint index (FR-339), with no duplicate, and SHALL list every
    failing member: every strong constraint enabled at some state of the
    component and taken by no edge inside it, or every visibility pair
    loaded and never taken inside it.

### Expansions shared by claims

- The claims of one analyze request, on the source route or over a selected
  package, that read the same model from the same
  initial states, under the same limits and proof bounds, SHALL generate the
  same semantic results and canonical result order. Implementations may share
  expansions. Each claim applies its own search bounds, and expansions beyond
  optional retained capacity may be performed independently.

### Determinism

- The outcome and the counterexample SHALL be functions of the subject, the
  item and the limits.
- A fingerprint run SHALL additionally be a function of its width and seed;
  a spilled run SHALL be a function of its memory ceiling only for whether it
  spills, not for its discovery order or result.

## Shared runtime

Temporal positions SHALL retain the concrete row, binding, residual, fairness, horizon and required history. Every initial and successor alternative is emitted in semantic order before duplicate resolution. See [FR-1097-AC-11](./FR-1097-define-exact-product-row-visitors-and-lifetimes.md).

## Acceptance Criteria

Evidence-specific assertions below use `EvidenceMode::Checked`; the remaining
assertions use the default options and expect the semantic outcome without
certificate construction, evidence writing, or independent checking.

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-126-AC-1 | ADR-018 §6: over the example unit (`attemptUpdate` framed `modifies self.versionNumber`, FR-154) and the subject's `max_candidates` 1,000,000, with universe `{a, b}` and both versions 0, `always eventually holds(c.versionNumber = 2)` under a weak `each` constraint on `attemptUpdate` returns `Holds{Exhaustive}` with 30 product states, the 15-state product of each of the two bound instances; under a weak constraint with no granularity it returns `Violated` with an empty stem and the three-step loop of one receiver, which takes the other instance through versions 0, 1, 2 and back to 0, bound to `a`, the first binding in canonical order, since both bindings give length 3 (`(0,0) -upd(b)-> (0,1) -upd(b)-> (0,2) -upd(b)-> (0,0)`), length 3. Over the shipped unit (`VersionAdvances`) with the same receiver-scoped frame, under the weak `each` constraint it returns `Violated` with loop `(0,0) -upd(a)-> (0,0) -upd(b)-> (0,0)`, each step returning `false`. | Test (TC-521) |
| FR-126-AC-2 | `eventually[0,5] holds(c.versionNumber = 2)` under event-position false-extension, `on origin` (TP-2), over the example subject returns `Violated` with a five-step finite prefix bound to `a` (both bindings give five steps), on which its version is never 2. `always holds(c.versionNumber <= 1000)` (TP-1) returns `Holds{Exhaustive}`. Over the `Counter` subject (FR-124-AC-1, no `terminal` declaration), `eventually[0,3] holds(c.value = 3)` under event-position false-extension `on each` returns `Holds{Exhaustive}`, and `eventually[0,1] holds(c.value = 3)` `on each` returns `Violated` with the prefix `0 -inc-> 1`. | Test (TC-521) |
| FR-126-AC-3 | Over the `Counter` subject with no `terminal` declaration, the `DeadlockFreedom` item returns `Violated` with `kind: Deadlock` and the prefix `0 -inc-> 1 -inc-> 2 -inc-> 3`; with a `When` declaration covering value 3 it returns `Holds{Exhaustive}`. Under infinite-trace, `always eventually holds(c.value = 0)` returns `Violated` whose loop is the terminal stutter step at value 3, with the stutter marker set. | Test (TC-521) |
| FR-126-AC-4 | Over the `Health` subject (object `s`, fields `healthy: Boolean` and `failures: Int[0, 1]`; operation `fail` with precondition `self.failures = 0` setting `healthy` false and `failures` 1; operation `recover` with precondition `not self.healthy` setting `healthy` true; `terminal any`; initial `healthy` true and `failures` 0), the recovery-stability formula `always (holds(not s.healthy) implies eventually always[0,2] holds(s.healthy))` returns `Holds{Exhaustive}`. In the `Restless` variant, where `fail` has no precondition, it returns `Violated` with a lasso on which `healthy` never holds at three consecutive positions. | Test (TC-521) |
| FR-126-AC-5 | Limits over the example subject and the TP-4 claim of AC-1 with no granularity: `max_depth` 2 returns `BoundReached{depth: 2}`, since the length-3 loop needs an edge out of depth 2; `max_depth` 3 returns `Violated` with the AC-1 loop, found by the second phase over the retained graph although depth 3 left a frontier; `max_states` 2 returns `Stopped{ResourceExhausted, {MaxStates, 2}}`; `max_transitions` 3 returns `Stopped{ResourceExhausted, {MaxTransitions, 3}}`; an already-cancelled `Cancel` handle returns `Stopped{Cancelled, None}`. Over the `Counter` subject, the `DeadlockFreedom` claim with a caller value or search bound that stops evaluation at the `inc` precondition returns `Stopped` with the common `evaluation_stop` record. | Test (TC-521) |
| FR-126-AC-6 | `always (holds(not s.healthy) implies eventually[0,100] holds(s.healthy))` over the `Restless` subject, where `fail` can repeat forever, with `max_automaton_states` 50 returns `Stopped{ResourceExhausted, {MaxAutomatonStates, 50}}` with an automaton-state count of 50 and no counterexample; with the default limit it returns `Violated`, a finite prefix with at least 101 consecutive unhealthy positions. A test `TransitionSystem` (FR-101) over the `Counter` subject, whose initial state (value 0) and expansions of values 0, 2 and 3 are the `Counter` subject's own (`0 -inc-> 1`, `2 -inc-> 3`, no successor from 3) and whose expansion of value 1, reached by `inc` from 0, records FR-120's `ContractUndetermined` for `inc` with one `Refused` evaluation (`wrong_snapshot`/`wrong-anchor`) and no `Undefined` one, with no clause false and none undefined, returns `Undecided(UndecidedSuccessor)` for `always holds(true)` (no checked clause evaluates to a kernel `Refused` in `CheckMode::Linked`, FR-107, so the refusal is supplied by the system); over the `Counter` subject with `pre CanInc { q(2 - self.value) >= 0 }`, `q` the function `q using v(x: Integer): Integer pure { 6 mod x }` whose body is checked under `Kernel` (FR-495-AC-3), from value 2, whose `pre` evaluates undefined, `always holds(true)` returns `Violated` with the empty prefix at value 2 and `kind: UndefinedEvaluation` with cause `DivisionByZero` at position 0; and one with an unbounded population root returns `RequiresBound` before exploring. | Test (TC-521) |
| FR-126-AC-7 | Running AC-1's two requests twice each gives equal outcomes and byte-equal counterexamples. | Test (TC-521) |
| FR-126-AC-8 | `ModelCheckLimits::default()` has `limits` equal to FR-101's `Limits::default()` (`max_states` 10,000,000, `max_transitions` 100,000,000) and `max_automaton_states` 1,048,576, with no depth member; a request with `max_depth: None` sets no horizon, `max_live_instances: None`, so FR-209's published default applies, and `max_store_buffer` and `max_messages` `None`, so FR-225's published defaults apply. AC-1's requests with the default limits return the AC-1 outcomes. A run stopped by `max_states` 2 with the other members at their defaults returns `Stopped{ResourceExhausted, {MaxStates, 2}}`, naming the `ModelCheckLimits` member that raises it. | Test (TC-536) |
| FR-126-AC-9 | Over the `Counter` subject (no `terminal` declaration), with the function `q using v(x: Integer): Integer pure { 6 mod x }` whose body is checked under `Kernel` (FR-495-AC-3; S3 refuses a possibly-zero `mod` written in a declared clause, FR-337-AC-7), `always holds(q(2 - c.value) >= 0)` under infinite-trace returns `Violated` with the prefix `0 -inc-> 1 -inc-> 2` and `kind: UndefinedEvaluation{where: position 2, cause: division-by-zero}`. The TP-4 claim `always eventually holds(q(2 - c.value) = 0 and c.value = 1)` returns the same counterexample, not the terminal stutter lasso. `always (holds(c.value <= 0) and holds(q(2 - c.value) >= 0))` returns `kind: Formula` with the prefix `0 -inc-> 1`, which violates before position 2. `eventually[0,1] holds(q(2 - c.value) = 0 and c.value = 1)` under event-position false-extension, `on origin`, returns `Holds{Exhaustive}`. With a `terminal when q(3 - self.value) = 0` declaration, the `DeadlockFreedom` item returns `Violated` with the prefix to value 3 and `kind: UndefinedEvaluation{where: position 3, cause: division-by-zero}`. | Test (TC-537) |
| FR-126-AC-10 | Over the example subject with initial versions `a` 2 and `b` 0, `always eventually holds(c.versionNumber = 2)` under a weak constraint with no granularity returns `Violated` bound to `a`, the first binding in canonical order, with the one-transition stem `(2,0) -upd(a)-> (0,0)` and the three-transition loop `(0,0) -upd(b)-> (0,1) -upd(b)-> (0,2) -upd(b)-> (0,0)`, length 4 in total, even though binding `b` has a shorter lasso. | Test (TC-521) |
| FR-126-AC-11 | Over the example subject with both versions 0, with the function `mod_defined using v(n: Int[0, 2]): Boolean pure { 6 mod (2 - n) >= 0 }` whose body is checked under `Kernel` (FR-495-AC-3), `always holds(mod_defined(c.versionNumber))` returns `Violated` bound to `a` with the prefix `(0,0) -upd(a)-> (1,0) -upd(a)-> (2,0)` and `kind: UndefinedEvaluation{where: position 2, cause: division-by-zero}`. With initial versions `a` 0 and `b` 1, it returns the same kind of violation bound to `a`, with prefix `(0,1) -upd(a)-> (1,1) -upd(a)-> (2,1)` and `where: position 2`, even though binding `b` has a shallower finding at position 1. | Test (TC-521) |
| FR-126-AC-12 | Over the example subject with both versions 0, `eventually (holds(c.versionNumber = 0) and holds(mod_defined(c.versionNumber)))`, `mod_defined` FR-126-AC-11's `Kernel`-checked function, whose negation automaton has no move at position 0, returns `Violated` bound to `a` with `kind: UndefinedEvaluation{where: position 2, cause: division-by-zero}` and the prefix `(0,0) -upd(a)-> (1,0) -upd(a)-> (2,0)`, found by the model-only pass; the run's statistics report no product state for the dead positions. With `max_states` 1 it returns `Stopped{ResourceExhausted, {MaxStates, 1}}`, the pass's second state exhausting the budget. | Test (TC-1085) |
| FR-126-AC-13 | AC-1's weak `each` claim, whose second phase finds no fair accepting cycle, returns `Holds{Exhaustive}`. With independent checking requested, it also returns a `ComponentCertificate` that FR-339's checker accepts; with the default disabled, the certificate is absent and no independent check runs. | Test (TC-1085) |
| FR-126-AC-14 | With initial versions `a` 0 and `b` 1, the AC-12 claim returns `Violated` bound to `a` with the prefix `(0,1) -upd(a)-> (1,1) -upd(a)-> (2,1)` and `where: position 2`, because binding `a` is first in canonical order, even though binding `b` has a shallower finding at position 1. | Test (TC-1085) |
| FR-126-AC-15 | With initial versions `a` 0 and `b` 1 and the AC-12 claim, `max_states` 6 and `max_states` 1,000 both return the AC-14 finding for `a`; neither evaluates later binding `b` after `a` is refuted. With `max_states` 1, the first binding is incomplete and the result is `Stopped{ResourceExhausted, {MaxStates, 1}}` with no counterexample from `b`. With both versions 0 and `max_states` 1,000, the result is the AC-12 finding for `a`. | Test (TC-1085) |
| FR-126-AC-16 | Given to the engine directly as a checked package of the unit that carries each guarded clause's `temporal`/`temporal_clause` node in the shape S4 emits (FR-337-AC-6: activation `kind` `each`, `trigger` the `on each` parameter's node, `guard` the clause's guard term), built by the test so that its letters can supply readings no checked source guard gives (a condition undefined at a chosen value, a misread condition) and so that the clause root a certificate key names resolves in that package, and with each condition the reading the test's letter seam returns rather than source text (FR-125-AC-18 reads source guards through the production seam), over the `Counter` subject, `eventually[0,1] holds(c.value = 3)` under event-position false-extension `on each` with a `when` condition returns `Violated` with the prefix `0 -inc-> 1 -inc-> 2` when the condition is `c.value = 1`, and `Holds{Exhaustive}` when it is `c.value >= 2`; `always holds(c.value <= 1)` under infinite-trace `on each` with the condition `c.value >= 3` returns `Violated` with the prefix `0 -inc-> 1 -inc-> 2 -inc-> 3`, and with the condition `c.value = 7` returns `Holds{Exhaustive}` with the `ClosureCertificate` of its explored product states, keyed with activation `"each-when"` (FR-338-AC-10); `eventually[0,3] holds(c.value = 3)` `on each` with a condition undefined at value 2 returns `Violated` with `kind: UndefinedEvaluation` at position 2 and the prefix `0 -inc-> 1 -inc-> 2`, its site naming the activation. Over ADR-018 §6's example unit (universe `{a, b}`, both versions 0) with the same fixture form, the TP-4 clause `eventually holds(c.versionNumber = 2)` under infinite-trace `on each` with the condition `c.versionNumber = 1` returns `Holds{Exhaustive}` with a `ComponentCertificate` FR-339's checker accepts under a weak `each` constraint on `attemptUpdate`; under a weak constraint with no granularity it returns `Violated` bound to `a`, the first binding, since both bindings give length 4, with the stem `(0,0) -upd(a)-> (1,0)`, at whose end the activation is selected, and the loop `(1,0) -upd(b)-> (1,1) -upd(b)-> (1,2) -upd(b)-> (1,0)`, which FR-128 replays to `reproduced-with-evaluated-witness`, while the same lasso replayed with the condition's letters reading false at every position settles `inconclusive`, `ReplayParity` (a replay that read the clause `on origin` would reproduce it); with the condition `c.versionNumber = 7` and no fairness constraint it returns `Holds{Exhaustive}`; with the condition undefined at version 1 it returns `Violated` bound to `a` with `kind: UndefinedEvaluation` at position 1 and the prefix `(0,0) -upd(a)-> (1,0)`, its site naming the activation. Over the `Counter` subject under infinite-trace, the TP-4 clause `always eventually holds(c.value = 0)` `on each` with the condition `c.value = 3` returns `Violated` with the prefix `0 -inc-> 1 -inc-> 2 -inc-> 3` and the terminal stutter loop at value 3, the stutter marker set, which replays to `reproduced-with-evaluated-witness`, and with the condition `c.value = 7` returns `Holds{Exhaustive}`. A partial-order run of such a clause asks the letter seam for the condition's footprint: a footprint with no rule refuses the run `Footprint`, and the transitions the footprint meets are visible. | Test (TC-521) |
| FR-126-AC-17 | Over the `Counter` subject under infinite-trace, `always (holds(c.value = 3) implies eventually[1,1] not holds(c.value = 3))` `on origin`, violated only at the stutter position after value 3, returns `Violated` with the prefix `0 -inc-> 1 -inc-> 2 -inc-> 3`, a loop at position 3 with the terminal stutter marker set, and length 4; the counterexample replays to `reproduced-with-evaluated-witness`. | Test (TC-521) |
| FR-126-AC-18 | Certificate order. AC-1's weak `each` proof returns a `ComponentCertificate` whose closure `states` are ascending by `ProductStateRef` with no duplicate, every component of binding `a` listed before every component of binding `b`, each component's `states` ascending by `ProductStateRef`, and each binding's components in the order the "Components within a binding" rule computes from the retained product graph; running the request twice gives byte-equal certificates. The `Fork` unit (population `forks`, field `phase: Int[0, 2]`, universe `{f}`, initial phase 0, operations `left` from phase 0 to 1, `right` from phase 0 to 2 and `back` from phase 2 to 1, no `terminal` declaration) with `always eventually holds(f.phase = 1)` and no fairness constraint returns `Holds{Exhaustive}` over the five product states `(0,q0)`, `(0,q1)`, `(1,q0)`, `(2,q0)`, `(2,q1)` (the negation automaton's `q0` reads any letter, its accepting `q1` reads only letters in which `f.phase = 1` is false, and a product state reads the letter of its own model state), with canonical breadth-first indices 0, 1, 2, 3, 4 in that order, and a certificate whose five singleton components are listed `(0,q0)`, `(0,q1)`, `(2,q0)`, `(1,q0)`, `(2,q1)`: the edge `(2,q0)` to `(1,q0)` lists `(2,q0)` before `(1,q0)` although `(1,q0)` has the smaller vertex index, and `(2,q1)`, which no edge leaves, is listed last, after the phase-1 component. The only component with a self-edge, `(1,q0)` (the terminal stutter edge), carries `MissingAcceptance`, every other component carries `Trivial`, and FR-339's checker accepts it. FR-130-AC-5's entry lists `acq(1)` before `acq(2)`. | Test (TC-521) |
| FR-126-AC-19 | Over the `Counter` subject and the `DeadlockFreedom` claim, a caller value or search bound that stops evaluation at the `inc` precondition returns `Stopped` with the common `evaluation_stop` record. Over a `Counter` variant whose `inc` has no precondition, a search bound that stops `always holds(c.value <= 3)` at the letter of position 0 returns the common stop record, with no counterexample and no certificate. Over the example subject of AC-1 and the `DeadlockFreedom` claim with `max_candidates` 1, the run stops with `Stopped{ResourceExhausted, {MaxCandidates, 1}}`. Evaluation stops name the applicable bound in the StopRecord; the candidate stop names `expansion.max_candidates`. Raising a bound permits the corresponding search to proceed. | Test (TC-521) |
| FR-126-AC-20 | Over a `Counter` subject whose product has at least 50 states, `check_model` with `workers` 1, 2, 4 and 64 preserves values, errors, verdicts, findings and canonical result order. With `max_states` 5, each route returns the specified search-bound outcome. With `max_candidates` set, each worker count returns the search-bound incomplete outcome when that configured bound is reached, including when a later state expansion finishes first; the route need not match another route expansion count or stop position. Route-local capacity and cancellation details may differ. Caller cancellation eventually returns `Stopped{Cancelled, None}` and discards uncommitted work; no matching merge, poll or stop position is required. With proof material true, certificate and counterexample evidence is produced and independently checked; with the default false, no such checking or evidence writing occurs. `workers` 0 returns `ModelCheckRefusal::Workers`. | Test (TC-1417) |
| FR-126-AC-21 | `ProtocolSystem::reachable(worker_limit, max_states)` requires an explicit `usize` state budget at every caller and reuses `simulation::frontier::Limit`; there is no overload or default that omits the budget. | Inspection |
| FR-126-AC-22 | In the direct reachable-state search, a nonempty initial set with `max_states` 0 returns `ReachRefusal::Limit(Limit::States(0))`, and two distinct initial keys with budget 1 return the corresponding limit refusal before the second key is admitted. Repeated initial or successor keys consume one slot per distinct full canonical key. No limit refusal returns a partial successful graph. | Test |
| FR-126-AC-23 | A finite direct protocol search with `n > 0` distinct reachable canonical states completes with exactly `n` states at budget `n`; at budget `n - 1` it returns `ReachRefusal::Limit(Limit::States(n - 1))`. With worker limits 1, 2 and 4 the limit refusal and its value are identical, including when later breadth-first expansions finish first. | Test |
| FR-126-AC-24 | A concrete protocol system with an unordered Boolean channel declared `delivery unknown capacity 2 overflow block`, a send on that channel, and enabled duplicate and lose steps, using its concrete delivery indices without cycle-key canonicalization, returns `ReachRefusal::Limit(Limit::States(16))` from the direct reachable-state search with `max_states` 16 and worker limits 1 and 4. The run returns no partial successful graph; the test remains bounded even though repeated duplicate/lose steps can produce indefinitely fresh concrete keys. | Test |
| FR-126-AC-25 | The direct reachable-state search admits breadth-first states in chunks of `workers x 8` expansions, so a level that exceeds `max_states` refuses within one chunk of the crossing state: the expansions started before `Limit::States(max_states)` is returned exceed the budget by less than one chunk (counted, not wall time), for worker limits 1, 2 and 4, with the same refusal value as FR-126-AC-23. | Test |
| FR-126-AC-26 | Explicit-state model and protocol checks, refinement and state-graph exploration consume initial candidates lazily, one at a time. Equal keys coalesce. The first distinct key past the budget returns `Stopped{ResourceExhausted, {MaxStates, max_states}}` before constructing that candidate; no later candidate is generated. A protocol check admits the model and `over` identity before settling the corresponding root. With `max_states` 1 and four distinct protocol roots, exactly one root is constructed. A construction failure in an admitted root is yielded as a typed iterator error with the same variant and location as the construction refusal, and is surfaced unchanged. If that failure is at the crossing root or a later root, the already-reached limit refusal wins and the failing root is never constructed. Model clock-count and presence-bit combinations are generated on demand. Pulling three states from a set of 2^40 combinations builds exactly three. Partial-order reduction with no symmetry needs no initial closure. Nontrivial symmetry and state-graph sampling respect the initial-state budget before completing closure or drawing walks. An in-budget state-graph run generates its initial set once for sampling and exploration. The standalone graph retainer lists every distinct initial key when its result contains a `Bounded` frontier. | Test (TC-521) |
| FR-126-AC-27 | A later binding's refutation is reported past an earlier binding that reached a bound. Over the example subject with initial versions `a` 0 and `b` 1 and `mod_defined` of AC-11, `always holds(mod_defined(c.versionNumber))` with `max_depth` 1 returns `Violated` bound to `b` with the prefix `(0,1) -upd(b)-> (0,2)` and `kind: UndefinedEvaluation{where: position 1, cause: division-by-zero}`, although binding `a`, whose version is at most 1 to depth 1, has only reached the horizon; with `max_depth` 2 it returns AC-11's finding for `a`. The TP-4 claim `always eventually holds(mod_defined(c.versionNumber))` with no fairness constraint and `max_depth` 1 returns the same violation bound to `b`. | Test (TC-1085) |
| FR-126-AC-28 | A run limit does not discard a refutation the run found. AC-27's safety request with `max_depth` 2 and `max_states` 3 returns AC-27's violation bound to `b`: the product states of `(0,1)`, `(1,1)` and `(0,2)` use the budget, so the engine cannot reach the state `(2,1)` at which `a` is violated. | Test (TC-1085) |
| FR-126-AC-29 | A later binding's refutation is reported past an earlier undecided binding. Given to the engine as a test `TransitionSystem` (FR-101) whose initial state and expansions are those of AC-27's subject except that the expansion of `(1,1)` records FR-120's `ContractUndetermined` with one `Refused` evaluation and no `Undefined` one, `always holds(mod_defined(c.versionNumber))` returns `Violated` bound to `b` with AC-27's prefix and `kind`: a search for `a`'s violation ends undecided at the expansion of `(1,1)`, the first state after the initial one in breadth-first order, while `b`'s undefined letter is read at `(0,2)`, a successor of the initial state. | Test (TC-1085) |
| FR-126-AC-30 | A TP-4 binding that ends on `max_candidates` does not end the item. Given to the engine as AC-29's test `TransitionSystem`, except that the expansion of `(1,1)` ends with FR-120's `max_candidates` stop (`ExpansionLimit::MaxCandidates`) in place of `ContractUndetermined`, `always eventually holds(mod_defined(c.versionNumber))` with no fairness constraint and no `max_depth` over the universe list `[a, b]` returns `Violated` bound to `b` with the prefix `(0,1) -upd(b)-> (0,2)` and `kind: UndefinedEvaluation{where: position 1, cause: division-by-zero}`: binding `a` expands `(0,1)` to `(1,1)` and `(0,2)`, the expansion of `(1,1)` stops, and `a` has no finding; binding `b` meets the same stop, but `(0,2)`, where `b` is undefined, was discovered by the expansion of `(0,1)` and every state shallower than depth 1 was expanded. The universe list `[b, a]` returns the same violation and does not decide `a`. | Test (TC-1085) |
| FR-126-AC-31 | A cancellation overrides an earlier binding's outcome. Over AC-27's subject, `always eventually holds(mod_defined(c.versionNumber))` with no fairness constraint and `max_depth` 1 over `[a, b]`, with the run cancelled when binding `b` is first read, returns `Stopped{cause: Cancelled, limit: None}`, not binding `a`'s `BoundReached{depth: 1}`. | Test (TC-1085) |
| FR-126-AC-32 | During explicit-state exploration, an expanded state's live payload is released after its successors are recorded, while the retained graph keeps the canonical identity and first-parent information needed to reconstruct states for counterexample and certificate production without expanding a state a second time. | Test |
| FR-126-AC-33 | Across every exact state-key model-checking route listed above, independent of item kind, absence of `fingerprint` selects exact state-key identity; `fingerprint` with `bits` 64 or 128 and a 64-digit lowercase hexadecimal seed selects that width and seed; another width, a malformed seed, or `spill_memory_ceiling_bytes` 0 refuses before any state is constructed. The same request and seed produce the same candidate order and key-input occurrence count. A found candidate is handled by that route's ordinary evidence and replay path; a clean inexact completion reports width, seed and `fingerprint_key_inputs` `N`, with collision bound `min(1, N(N - 1) / 2^(b + 1) + Adv^prf_HMAC-SHA-256(q,t))`, where `q <= N` is the number of distinct adaptive key queries and `t` is the run's work bound. Its route's named settlement owner returns FSpec `inconclusive` with cause `fingerprint-collision-bound` and no proof basis, certificate, exhaustive `Holds`, refutation or trap. Witness-only sampling (FR-166), which does not use an exact state-key search, remains outside this criterion. | Test (TC-3244) |
| FR-126-AC-34 | Over the `Counter` subject and a `DeadlockFreedom` item with a finite, fully explored graph, exact in-memory and spill-backed runs preserve discovery order, values, errors, verdicts, findings and canonical result order; the same semantic results hold in fingerprint mode for an equal seed and width. When proof evidence is explicitly requested, each run writes evidence accepted by its checker. A run without the ceiling creates no spill files. | Test (TC-3245) |
| FR-126-AC-35 | Over the protocol subject whose only cycle is `fork` then `join` around two empty branches, `always eventually[1,1] holds(k.v = 0)` is `Violated`: the atom holds at every protocol position, but neither transition advances counted interval distance, so no position at distance one satisfies the eventuality. | Test |
| FR-126-AC-35 | A valid positive `spill_memory_ceiling_bytes` reached when spilling cannot continue returns `Stopped{ResourceExhausted, {SpillMemoryBytes, ceiling_bytes}}`, which FR-127 settles `incomplete` with `limit_reached{limit: spill_memory_bytes, setting: model_check.spill_memory_ceiling_bytes, value: ceiling_bytes}`. A zero or malformed ceiling is refused before exploration. Injected create, read, write, flush, verify, close and remove failures return `ModelCheckRefusal::SpillStorage` with the affected store, operation, stable category and segment when available; no such refusal returns a model verdict or certificate. | Test (TC-3245) |
| FR-126-AC-36 | Repeating a request over the same counter model, including after changing `max_candidates` or requesting another item, preserves each request's values, errors, verdicts, findings and canonical result order. Each request applies its own search bound and reports its own search-bound outcome when reached. | Test |
| FR-126-AC-37 | One analyze request with two `always` and two `possible` claims over the Counter model, whose value counts from 0 to 3, and four requests with one claim each preserve the same per-claim semantic outcomes and canonical result order. The source route and a request that selects the compiled package preserve those outcomes; no engine expansion or dispatch count is part of the contract. | Test |

## Dependencies

- ADR-018 §1 (with UE-1 to UE-4), §2 SM-6, §3 EN-1 (its explicit-state limits and determinism),
  §4 FA-1 to FA-6, §5 CX-1, CX-2 and CX-5, §10 DL-4 and DL-7, §11 IV-3, IV-5
  and IV-6; ADR-011 §1 and §6.1 (S6c, E10, layer A `fsl-analyze` `model_check`) as amended
  by ADR-018; ADR-014 §1 B-5 as amended; ADR-016 §2 (the requires-bound
  pre-check).
- [FR-101](FR-101-explore-finite-models-with-canonical-order-and-the-fspec-sampler.md)
  (engine, canonical order, state key, limits),
  [FR-120](FR-120-simulate-a-checked-package-s-state-family.md)
  (`ModelSystem`, caller evaluation bounds, `ExpansionLimits`),
  [FR-123](FR-123-check-fairness-and-interval-operators-of-infinite-trace-clauses.md),
  [FR-124](FR-124-declare-intended-terminal-states-and-derive-deadlock-freedom.md),
  [FR-125](FR-125-read-a-model-subject-s-behaviours-as-temporal-traces.md),
  [FR-075](FR-075-compute-candidates-from-registered-backends.md) (the EN-1
  provider manifest advertising (`temporal-satisfaction`, `bounded`) and
  (`temporal-satisfaction`, `unbounded`) registers through it).
- [FR-621](FR-621-write-the-analyze-result-as-one-outcome-document-per-request.md)
  "Items over several claim instances" and FSpec FR-361 own which binding's
  outcome the item takes; FR-276 owns cancellation.
- FR-205 (protocol subject), FR-209 (`max_live_instances`) and FR-215
  (checking a protocol subject).
- FR-225 (`max_store_buffer`, `max_messages`).
- FR-127 settles the outcome; FR-128 replays the counterexample.
