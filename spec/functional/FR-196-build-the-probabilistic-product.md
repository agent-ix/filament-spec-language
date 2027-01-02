---
id: FR-196
title: "Build the probabilistic product"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-023
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-018
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-028
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-126
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-187
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-195
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-038
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-204
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-920
    type: references
---
# FR-196: Build the probabilistic product

## Description

FSL's `exact_probabilistic` module in layer A, crate `fsl-analyze`
(ADR-028 SP-2), SHALL build, for a probabilistic
claim, the finite product on which EN-5 computes (ADR-028 §2, SCH-2): the
MDP over FR-187's actions and draws, or under a workload the DTMC over
FR-187's step probabilities, in product with FR-126's deterministic monitor
for a bounded event and with an accumulator for a bounded measure. Over a
timed subject it SHALL run on the qualified core's one concrete timed run and
SHALL write its own abstraction, product, claim monitors and component
decomposition (ADR-038 RL-1, RL-2); over an untimed subject it SHALL reuse
`model_check`'s product `TransitionSystem`, monitor translations, edge
retention and SCC decomposition. It SHALL retain every product edge with
its action, draw and exact probability.

## Use case

EN-5 decides `P95` at `5 ms`. It builds the product of `Service` with the
event's monitor and a `duration` accumulator that saturates above `5 ms`,
every edge carrying its exact step probability, and finds every path
decided within 11 positions.

## Inputs

```rust
pub struct ExactProbRequest<'a> {
    pub subject: ModelSubject<'a>,                // FR-125
    pub claim: &'a CheckedProbabilisticClaim,     // FR-195
    pub limits: ExactProbLimits,                  // FR-203
}

// EN-5's entry, in `fsl-analyze` (ADR-028 SP-2)
pub fn check_exact_probabilistic(
    request: ExactProbRequest<'_>,
    cancel: &Cancel,                              // FR-276
) -> Result<ExactOutcome, ExactProbRefusal>;

// In `fsl-replay`, read by the settlement map (FR-203)
pub enum ExactOutcome {
    Holds { entries: Vec<ExactEntry>, certificate: ProbabilityCertificate },   // FR-201
    Violated { counterexample: ProbabilisticCounterexample },                  // FR-202
    Straddles { lower: Rational, upper: Rational },                            // PrecisionBudget
    Stopped { limit: ExactProbLimit, value: u64, setting: SettingName },       // LimitReached
}
pub enum ExactProbRefusal { Admission(AdmissionFailure), NotMarkov(NotMarkov), Timed(TimedRefusal) } // TimedRefusal: FR-204, DelayDistribution only

```

### The build entry

The untimed product is built by the following entry in `fsl-analyze`. It is
the part of `check_exact_probabilistic` that precedes the solver, and it
takes the `model` member of `ExactProbLimits` (FR-203), FR-126's three
budgets.

```rust
pub fn build_product(
    request: ProductRequest<'_>,                  // { subject: ModelSubject, claim: &CheckedProbabilisticClaim, limits: ModelCheckLimits }
    cancel: &Cancel,
) -> Result<ProbBuild, ProductRefusal>;
pub enum ProbBuild {
    Built(ProbProduct),
    Partial { product: ProbProduct, lower_product: ProbProduct }, // max_states denied a successor key
    Undefined(UndefinedPath),
}
pub enum ProductRefusal {
    Admission(AdmissionFailure), NotSimulated(NotSimulated), Expansion(ExpansionStop),
    NotMarkov(Box<NotMarkov>), UndecidedSuccessor(UndecidedSuccessor), PredicateRefused(ClauseOutcome),
    Translation(AutomatonError), Stopped(ProductStop), Internal(InternalFault),
}
pub enum ProductStop { Limit { limit: ModelCheckLimit, value: u64 }, Cancelled(CancelCause) }
```

`ProductRefusal` is the build's refusal type; its `Admission` and `NotMarkov`
members are the `ExactProbRefusal` members of the same names, and FR-203
"Build refusals and stops" settles the members its table lists. `Admission`
and `NotSimulated` are request refusals that return no terminal record, as
EN-1's `ModelCheckRefusal` does (FR-126). FR-203's table settles
`PredicateRefused`, `Translation` and an `Expansion` that names a limit
too. A build that finds an
undefined read is no refusal but a result: `ProbBuild::Undefined` is the
refutation's evidence (see "Behavior"). A build whose successor `max_states`
denied is no refusal either: it returns `ProbBuild::Partial` (see "Outputs"
and "Behavior").

The names `ProductStateId` and `Binding`, which FR-199, FR-200, FR-202 and
FR-203 cite, are `ProbStateId` and `ModelInstance` below.

## Outputs

```rust
pub struct ProbProduct {
    pub states: Vec<ProbKey>,                     // canonical discovery order
    pub kind: ProductKind,                        // Dtmc or Mdp
    pub edges: Vec<ProbEdge>,                     // grouped by source in discovery order; FR-187's order within a source
    pub initial: Vec<(u32, Option<ModelInstance>, Option<ModelInstance>, ProbStateId)>, // per subject initial state, `over` binding and `on each` instance
    pub decided: Vec<(ProbStateId, MonitorVerdict)>, // MonitorVerdict { Accept, Reject }: a bounded event's decided states
    pub labels: Vec<Vec<bool>>,                   // unbounded forms: per state, the claim's predicates' truths in claim order (P; A then B; B; P of a long-run fraction); empty for a bounded form
}
// The builder's in-memory key. `ProductKey`, in `fsl-replay` with the
// certificate types so the checker reads it, is this key's canonical encoding
// (see "Canonical probability product key"); the builder does not encode it.
pub struct ProbKey {
    pub binding: Option<ModelInstance>,           // the `over` binding the claim's predicates are read for
    pub instance: Option<ModelInstance>,          // the `on each` object the instance is read for; None for `on origin`
    pub activation: Option<ActivationPhase>,      // Waiting or Active for an `on each` instance; None for `on origin`
    pub model: Vec<u8>,                           // FR-101's complete state-key bytes
    pub monitor: Option<MonitorState>,            // Formula(Running(local index) | Decided(verdict)), Measure{remaining, phase}, Fraction{remaining}
    pub accumulator: Option<Accumulator>,
    pub pending: Option<Pending>,                 // { identity: ScheduledIdentity, random: Vec<Value> }
}
pub struct ProbEdge { pub from: ProbStateId, pub choice: ProductAction, pub action: Option<ScheduledIdentity>, pub fired: Vec<ScheduledIdentity>, pub draw: Option<Vec<Value>>, pub to: ProbStateId, pub probability: Rational, pub rewards: Vec<(Identifier, Value)> }
```

`ProbEdge.rewards` holds every reward of the model for the step, in ascending
name order, each a value of the reward's own type. A resolution edge, the edge
out of an intermediate state to one post-state, carries each reward at 0: the
draw's rewards sit once on the edge that took the draw, and the resolution
advances the accumulator with them exactly once.

For an ordinary transition `fired` contains its single scheduled identity.
For a same-instant ordered tie (FR-204 and ADR-024 PM-2), one outcome is one
edge from the pre-delay key to the key after all still-enabled tied identities
have been applied in order; `fired` contains that complete ordered sequence,
`action` is the first identity, and the `draw` and `probability` retain the
single delay and the exact mass of that sequence. The edge applies all
intermediate state updates and rewards in order at that same elapsed time.
No intermediate same-instant state is a product vertex. Certificate checking
rebuilds and compares the complete edge label and destination at the source
key; it does not accept a certificate for a prefix of the sequence. FR-202
replay expands the ordered label to one trace position per firing identity,
all at the edge's timestamp.

An active `steps` measure SHALL add one for each identity in `fired`, even
though the ordered tie is stored as one product edge. It SHALL NOT count one
step per product edge or per elapsed timestamp. The intermediate measure
value after each tied identity is represented in FR-202's replay positions;
the destination product key carries the value after the entire sequence.

Evidence of an undefined read:

```rust
pub struct UndefinedPath {
    pub initial: u32,                    // the index of the initial state in the subject (ADR-028 WS-2)
    pub binding: Option<ModelInstance>,  // the `over` binding the undefined read is evaluated for (ADR-028 WS-2)
    pub steps: Vec<PathStep>,            // the model steps from the initial state, in order
    pub probability: Rational,           // the product of the steps' probabilities
    pub position: u64,                   // the trace position of the state: the number of steps
    pub state_key: StateKey,             // the filament.simulation.state-key/v1 canonical byte string of the model state
    pub key: ProbKey,                    // the complete pre-read product key at the undefined read (ADR-028 WS-1)
    pub read: UndefinedRead,             // the event atom or the state predicate (From, Until, Target) that has no value
    pub cause: UndefinedCause,
}
pub struct PathStep {
    pub action: Option<ScheduledIdentity>, // none for the terminal stutter step
    pub draw: Option<Vec<Value>>,          // none for the terminal stutter step, and for a step merged from several draws
    pub probability: Rational,
    pub target: ProbKey,                   // the complete product key reached by the step (FR-202's post-ProductKey)
    pub resolved: Option<ProbKey>,         // see below
}
```

EN-5 forms FR-202's `UndefinedEvaluation{where, cause}` from `position` and
`cause`, and `ProbabilisticCounterexample`'s `initial_state` and `binding`
from `initial` and `binding` (ADR-028 WS-2). It forms each `WitnessPath` step
from the step's `action`, as `ProductAction::Identity`, or
`TerminalStutter` when `action` is none, followed by
`ProductAction::PostState(resolved)` when `resolved` is set, with `draw` as
the drawn vector and `target` as the post-ProductKey.

A step with `draw: None` that has an `action` is a merged step: over every
scheduler, draws of one action that reach the same post-state with the same
rewards are one edge (FR-187). It stands for all of those draws, so it
carries no single drawn vector, and its `probability` is the sum of their
probabilities. Its `WitnessStep` names the action and `target` and no drawn
vector, which is FR-202's exception to its drawn-vector rule; replay
recomputes the sum from the support. A terminal stutter step has no draw
either.

Over every scheduler, when a step's draw has several post-states,
`resolved` SHALL be the complete product key of the post-state the scheduler
took at the intermediate state (ADR-028 WS-1). The scheduled identity and the
drawn vector name no single model state, so a path through such a draw
without it replays to several model states. Every other step has
`resolved: None`.

`ProductAction` is the following new closed semantic action type, owned with
ProductKey in fsl-replay. The untimed build uses its first three members,
`Identity`, `PostState` and `TerminalStutter`; the six delay, observation
and race members and `EnterIdleTail` exist in a timed product only (FR-204). `Reset` is never an
edge of the product: it names the action the reset process adds
("Conditioned readings") where a certificate policy chooses it. The enum below is the
`fsl-replay` form, whose `PostState` holds the canonical `ProductKey`; the
builder's `ProductAction` holds the in-memory `ProbKey` in the same member. An edge's `action` is its operation projection;
None alone SHALL NOT identify a delay or observation choice.

```rust
pub enum ProductAction {
    Identity(ScheduledIdentity), // FR-187 exact operation/receiver/non-random arguments
    PostState(ProductKey),       // actual SCH-2 resolved complete target key
    TerminalStutter,             // existing untimed terminal stutter
    UnitDelay,                  // ordinary running delay, no predicate letter
    EnterIdleDelay,             // positive delay committing to TS-5 idle tail
    IdleDelay,                  // positive delay already in idle tail
    IdleObserve,                // clock-valued observation, no additional elapsed time
    EnterIdleTail,              // zero-time move to a bounded-window tail-entry state ("Idle tail of a timed window monitor")
    WorkloadResolve { identity: ScheduledIdentity, delay: u64 }, // all-free workload race choice (FR-204)
    FreeDelays(Vec<FreeDelayRow>), // mixed given/free workload race: post-draw free delays (FR-204, ADR-026 SD-3)
    Reset,                       // the reset process's step back to the instance's initial key ("Conditioned readings")
}
pub struct FreeDelayRow {
    pub given: Vec<(ScheduledIdentity, u64)>, // one drawn given-delay vector, digital units
    pub free: Vec<(ScheduledIdentity, FreeDelay)>, // the scheduler's free delays after that draw
}
pub enum FreeDelay { Tick(u64), Class(ClassDelta) }
pub struct ClassDelta { pub steps: u32, pub rank: u32 }
```

Canonical semantic action bodies use exactly `["identity",schedule]`,
`["post-state",product_key]`, `["terminal-stutter"]`, `["delay"]`,
`["enter-idle-delay"]`, `["idle-delay"]`, `["idle-observe"]`,
`["enter-idle-tail"]`,
`["workload-resolve",schedule,delay]`,
`["free-delays",[[given,free],...]]` and `["reset"]` respectively, where `delay` is the digital
unit count as a canonical unsigned decimal string, and where schedule uses the full existing schedule form below and product_key
is a parsed full canonical key, not a local index/string wrapper. In
`free-delays`, `given` and `free` are arrays of `[schedule,delay]` pairs, each
sorted by full schedule bytes with unique schedules; `given` names exactly the
racing identities whose delay a `discrete` distribution gives and `free`
exactly the racing identities whose delay no distribution gives. The rows
cover every vector of the conditioned given-delay support exactly once, in
ascending lexicographic order of the given delays read as unsigned integers in
`given` order (numeric order, not decimal-string byte order). A row whose
`given` or `free` identities differ from those sets, a duplicate or missing
support vector, a row out of order, or a free delay outside its identity's
window at that state refuses.
Unknown/extra/missing members refuse. Action equality uses complete JCS
UTF-8 bytes, and so does action order, except between two `FreeDelays`
actions: those order row by row in row order, and within a row by the free
delays read as unsigned integers in `free` order (numeric, so delay 9 precedes
delay 10). This is the canonical transition order FR-198 breaks ties by. These are explicit new semantic choices, not a claim that
FSpec FR-413/412 transport already accepts these spellings. No fake operation
NodeId, receiver or random draw is assigned to a timed tail choice.

UnitDelay is enabled only in running mode and stays running. EnterIdleDelay
is enabled only in a TS-5 quiescent running state, advances every clock and
deadline one digital unit and commits to idle-delayed. IdleDelay is enabled
in idle-ready or idle-delayed, advances one digital unit and yields
idle-delayed. IdleObserve is enabled only in idle-delayed, emits its current
clock-valued stutter letter, increments no clock/reward and yields idle-ready.
EnterIdleTail is enabled only on the region route of a timed bounded-window
formula, exactly at the states where EnterIdleDelay would otherwise be
enabled, and never together with it; it emits no letter, advances no clock,
has elapsed reward zero and leads with probability 1 to the tail-entry state
of "Idle tail of a timed window monitor".
Each delay has elapsed reward one digital unit (1/scale in the model unit);
Observe has elapsed reward zero. All delay guards/invariants still rederive.
Identity/PostState follow the actual discrete draw/reset relation and emit
a letter only when the post-state is resolved, never at a pending intermediate.
WorkloadResolve is enabled only in a timed product under a workload.
FreeDelays labels mixed given/free class rows under either every-scheduler
or workload semantics; its encoding does not override FR-204's route
admission. Under a workload, a state whose racing identities all have free
delays offers UnitDelay and one
`WorkloadResolve{identity, delay: 0}` whose `identity` is the first enabled
identity and whose mass splits over every enabled identity by the workload's
weights; a state whose racing identities all have given delays labels each
race edge `Identity(r)` with `r` its first racing identity. A state in which
given-delay and free-delay identities race together has as its choice set one
`FreeDelays` action per function from the conditioned given-delay support to
free-delay assignments (FR-204): each row's free delays are chosen after its
given vector is drawn. An action is one distribution of total probability 1
over the race outcomes, the sum over its rows of the row's given-vector
probability times that row's race outcome; each outcome advances its winning
delay. The product SHALL NOT build one edge set per action. It SHALL build,
per row `g` and per assignment `a` of that row, the row-choice edges of `(g, a)`:
the race outcomes of `g` with `a`, each with probability `P(g)` times the
outcome's mass, outcomes reaching the same post-key with the same rewards
(elapsed included) merged as FR-187 merges draws. A row-choice edge's `choice`
is the one-row body `FreeDelays([row])`, which names that row only and is not
an enabled action by itself. An action is one row choice per row, and its
edges are the union of those row choices' edges, merged again by post-key and
rewards; FR-198 and FR-201 evaluate a state's actions through the row-factored
operator of FR-204, so `s · w^k` row choices (support size `s`, window size
`w`, `k` free identities), not `(w^k)^s` actions, are built. A path step
through the action names no given row, and replay recomputes its probability
from the rows. On the region route a row's free entry is a class delta
`{steps, rank}` (FR-204 "Class rows"); a digital document carries the bare
integer member `timed-product/v1` already carries and refuses a class delta
object as `Malformed`; a region document carries the class delta object and
refuses a bare integer as `Malformed`.
The mixed state offers no WorkloadResolve: the choice made before the draw is
the FreeDelays choice whose rows all hold one assignment, so a second name for
it would duplicate a decision. FreeDelays adds no ProductKey member: the drawn
given vector is not an intermediate state (ADR-028 SCH-2 is not used for the
race); FR-204 shows the two representations give equal values. Each built
row-choice edge counts against `max_transitions`; an action not built adds
none.

TerminalStutter retains its existing untimed profile meaning and is not a
synonym for IdleObserve. FR-202 owns choice entries/path replay, FR-201 owns
certificate policy entries, and FR-204 enumerates these actual timed actions.

### Activation of an `on each` instance

An `on each (x: T) when (g)` instance starts `"waiting"`, with the monitor
and accumulator at their pre-read position-zero control. At each position,
position 0 included, a waiting state reads `g` for its instance's object;
when `g` holds it becomes `"active"` at that position, and the monitor or
measure initializes by reading that position exactly as an `on origin`
claim's does at position 0; when `g` does not hold it stays waiting and its
monitor and accumulator do not advance. An instance with no `when` is active
at position 0. A waiting state at a terminal model state stays waiting on
its stutter steps, so a run that never activates is an infinite waiting
path. An active state never returns to waiting: the first activation is
retained, as a measure's is. An edge from a waiting state to an active state
is an **activating edge**. An active state that is the target of an
activating edge, or an initial state that is active, is a **first
activating state**; whether a state is one is a property of the product
graph, not of the path that reaches it.

### Conditioned readings

An `on each` instance and a quantile are conditioned readings (FSpec FR-407
"Conditioned values"); a quantile's activating states are those where its
measure becomes active. EN-5 computes each over this product, and FR-201's
checker rederives every set below with its own graph code:

- **Vacuity.** The reading holds vacuously exactly when no first activating
  state is reachable from the instance's initial state along edges of
  positive probability; with a fairness set, none from which a fair
  continuation exists (FR-200). This is graph reachability, with no value
  computed, and is decided before any value is.
- **Under a workload that leaves no choice.** The value is
  `Pr(E and act) / Pr(act)`, or `Ex(X · [act]) / Pr(act)` for an expectation
  or long-run form, both computed exactly on this one Markov chain: the numerator is the form's value
  with every never-activating path valued 0, the denominator the
  reachability probability of the first activating states.
- **Under every scheduler, and under a workload with free delays.** The
  value is the minimum for a `>=` bound, the maximum for a `<=` bound, of the
  conditional value over the schedulers that activate with positive
  probability; under a workload with free delays (FR-204's
  `workload-minimum` and `workload-maximum`) the schedulers choose only the
  free delays. The ratio of a separately optimised numerator and
  denominator is not this optimum, so no ratio is formed here. It is computed by
  the reset construction of Baier, Klein, Klüppelholz and Märcker (TACAS
  2014). First the optimal value of the form from every first activating
  state, `post(s)`, is computed over the product read from activation on.
  Then the **reset process** is derived from the waiting states: each
  activating edge into `s` leads instead to a terminal state valued
  `post(s)`, and an initial state that is active takes `post` as its value
  with no reset process; each waiting state from which no first activating
  state is reachable gets one edge of probability 1 back to the instance's
  initial state in place of its own edges; and each waiting state that lies
  in an end component of the waiting states gains one extra action,
  `ProductAction::Reset`, with one edge of probability 1 back to the initial
  state. A terminal state of the reset process is a copy of its first
  activating state: it keeps that state's key, has no edges and takes
  `post`'s value at that key. The value is the optimal expected terminal
  value of the reset process at the initial state over its **proper**
  schedulers, those that reach a terminal state with probability 1; with a
  fairness set, only fair schedulers count (FR-200). The optimum is attained
  by a memoryless proper scheduler, which activates with positive
  probability.
- **Proper optimum without qualitative collapse.** A run that stays in a
  waiting end component forever, by an ordinary action or by `Reset`, is
  not proper. So no `Prob0` or `Prob1` set is computed in the reset
  process, and its optimum is characterised by two conditions. The first is
  a bound that every action respects at every waiting state: `x <= F(x)`
  for a minimum and `F(y) <= y` for a maximum, `Reset` included, with no
  ranking. By the submartingale argument it bounds every proper scheduler's
  value. The second is a proper memoryless policy that attains the bound:
  `x = F_policy(x)` at every waiting state, and a ranking under which every
  waiting state has a successor of positive probability under the policy
  with a smaller rank, so its chain reaches a terminal state with
  probability 1. Staying forever has value 0 in the reset process but is
  never proper, so it attains no minimum.

A quantile over every scheduler is decided by ADR-028 XF-2's shifted reward,
which already gives a never-activating scheduler no part in the bound; its
other readings follow this section.

### Canonical probability product key

A formula monitor's local state index (`MonitorState::Formula(Running(index))` above) describes graph-local storage only.
The following is a new normative representation decision. The producer
and checker SHALL use the complete canonical representation below for
product identity in certificate values, ranking, policy, component bias,
undefined-evaluation evidence and certificate rejection loci. A model
state key alone or a partial tuple SHALL NOT replace it.

`probabilityProductKey` SHALL be the RFC 8785 UTF-8 JCS octets of
`["filament.probability-product-key/v1",binding,instance,activation,model,monitor,accumulator,pending]`,
through ADR-013/FR-259's one encoder, except that a reset process over more
than one initial root uses
`["filament.probability-product-key/v1",binding,instance,activation,model,monitor,accumulator,pending,root]`.
In that reset process, `root` is the zero-based index of the initial root in
FR-101's canonical initial-root order; it is retained through every product
state and reset edge. This conditional component identifies which initial
state a reset returns to. A single-root model and any model without a reset
process SHALL use the original eight-member array byte-for-byte, including
the absence of a trailing null or default root. These are complete octets.
Equality SHALL compare complete canonical octets;
ordering SHALL be ascending unsigned lexicographic octet order. All
array members are required. JSON null denotes actual None and SHALL NOT
be replaced with an initial/default/zero value. This defines the semantic
representation; FR-331 owns its transport and each certificate field's
binding to it.

When EN-5 attempts a position read and it evaluates `Undefined`, it SHALL
return before inserting that model state into the product and before advancing
the monitor or accumulator. `UndefinedPath.key` SHALL be the complete product
key for that attempted read: it names the model state and the control already
reached immediately before the read. This diagnostic key may therefore name
a model state that is not a member of `ProbProduct.states`. At position zero,
the pre-read control SHALL be initialized from the checked claim without
reading any predicate: a formula uses its automaton's initial state; a bounded
measure uses its initial inactive phase and zero, not-activated accumulator;
a fraction uses its initial collecting phase and zero sums; an unbounded form
has no monitor or accumulator. At later positions, the pre-read control is the
control reached after the preceding defined position and its step. An
intermediate multi-post-state draw is resolved before this key is formed, so
the key names the selected post-state, has no pending draw, and retains the
unchanged control from before the resolution. The monitor and accumulator
advance at that resolution only after the selected post-state's predicates
have evaluated to defined values. `position` remains the number of steps from
the initial state to the model state named by this key.

`binding` is the claim's `over` binding: the FR-181 reference triple object
of the one object the claim's predicates are read for, or null for a claim
with no `over`. It is part of the key because the monitor's letters and the
measure's predicates are read for one binding: two bindings that reach one
model state with one monitor state and one accumulator have different
futures, and a key without the binding would merge them. A product is built
over every binding of the claim (`initial` is per binding), and the key of a
state names the binding that state was reached under.

`instance` is the FR-181 reference triple of the object an `on each (x: T)`
claim's instance is read for, one per key of `T`'s populations in the start
snapshot (FR-125 "Instancing"), and null for an `on origin` claim.
`activation` is `"waiting"` or `"active"` for an `on each` instance and null
for an `on origin` claim. Both are part of the key for the reason `binding`
is: one model state reached by two instances, or by one instance before and
after its activation, has different futures. A product is built over every
pair of binding and instance (`initial` is per pair).

`model` is `["filament.simulation.state-key/v1",model_form]`, with
`model_form` the full FR-101/FSpec FR-181 typed simulation-state form,
including semantic state, control, queues, roles, observations, bounds
and memory. Exploration compares its full octets, not a hash. Traces
name a model state by this same state key; a certificate's complete product
key contains the full canonical model form.

For FR-204 the **new closed timed alternative** is
`model = ["filament.simulation.state-key/v1",["digital",discrete,unit,scale,clocks,deadline,tail]]`.
`discrete` is exactly the preceding complete simulation-state form for
non-clock data/control/queues/roles/observations/bounds/memory. Clock fields
are absent from that data form, rather than represented by fabricated kernel
Values: ADR-026 CK-4 prohibits clock values in the value kernel. `unit` is
the model's actual CK-1 time UnitId in the closed unit form below. `scale`
is a positive canonical decimal integer: FR-204's least common denominator
of all model/claim time constants after exact conversion to that unit
(including resets and admitted discrete delay supports). One digital unit
is 1/scale of that unit. A different multiple is not an alternate encoding.

`clocks` is the complete finite CK-2 universe of clock entries
`[clock_identity,value,cap]`. `clock_identity` is
`[declaring_type_node,field_identifier,receiver]`: the checked declaring
object type's existing NodeId, its exact declared field Identifier, and
that object's complete FR-181 reference triple. The field Identifier is
resolved in that type; no new clock-node key or display-name alias is
invented. Entries are sorted by ascending canonical clock-identity bytes,
with exactly one entry per actual object/clock field. Clock identity is
independent of object allocation/field traversal order; symmetry moves the
receiver and its clock together (ADR-026 §15). `value` and `cap` are canonical
nonnegative integer strings, `0<=value<=cap`. The checker rederives cap as
one plus that clock's largest scaled compared constant; a clock with no
comparison has cap one. A reset sets `min(scaled_reset,cap)`. A delay of k
sets `min(value+k,cap)`; unit-delay edges use k=1. Cap is present and checked,
not provider chosen. Non-clock frames and clock resets both follow TS-2.
Missing/extra/duplicate clocks, wrong receivers/types/fields/caps, alternate
scale/unit, noncanonical strings and values beyond cap refuse.

`deadline` is null exactly for the admitted timed Reach/expected-elapsed
forms without a deadline. A TA-4 deadline event uses exactly
`["deadline",D,t]`: D is the exact scaled closed bound, t the extra
non-resetting clock in `0..D+1`, initially zero. Its cap is derived D+1;
it is not an ordinary object clock and cannot be placed in `clocks`.
The time unit, scale, complete clock identities/values/caps and actual
optional deadline and tail control all participate in full identity.
`tail` is exactly `"running"`, `"idle-ready"` or `"idle-delayed"`, or, on
the region route of a timed bounded-window formula only, `"idle-entry"`
(see "Idle tail of a timed window monitor" below).
Initially it is running. The two idle tags record TS-5's irreversible choice
to end discrete operations and whether a positive delay has occurred since
the last observation stutter. They are control facts, not kernel clock Values,
a provider terminal flag or a bounded-profile closure marker. Idle-ready
admits delay but no immediate stutter; idle-delayed admits another delay or
one observation stutter, which returns to idle-ready. No idle state admits
a model operation/reset. Ordinary untimed model forms cannot be substituted
for this tagged form. Contextual admission still rederives the checked
claim and its constants; this is no global equality across unrelated requests.

`monitor` is null only for Reach, ExpectedReward, MeanTime and LongRunFraction.
For bounded forms its closed alternatives are:

| Event/measure | Canonical monitor |
| --- | --- |
| bounded event-position formula | `["formula",automaton_key]`, where `automaton_key` is the parsed complete FR-338 canonical key array, not its local u32 index or transport base64url string. Its context selects this checked formula, profile, the claim's activation and the actual binding and instance. |
| timed deadline event | `["deadline",kind,phase]`, where kind is `"eventually"` or `"until"` and phase is `"pending"`, `"accept"` or `"reject"`; D and the exact elapsed clock are retained in the model member above, never inferred from a position horizon. |
| timed bounded-window formula (FR-204 "Form shapes", region route) | `["window",residual]`, the residual defined under "Timed window monitor key" below. |
| accumulate / steps comparison or quantile | `["measure",remaining,phase]`, with remaining future model positions in `0..h` and phase one of `"inactive"`, `"active"`, `"complete"`, `"censored"`, `"unactivated"`. The last three phases are decided and absorbing. |
| fraction comparison or mean of fraction | `["fraction",remaining,phase]`, with phase `"collecting"` or `"complete"`; remaining is the number of included positions whose contribution is still unread, initially `h+1`, including position zero. Completion has remaining `"0"`. |

Every undecided event-position monitor SHALL retain its exact remaining
horizon/debts. A decided FR-338 `["accept"]`/`["reject"]` is absorbing and
has no remaining counter; it SHALL NOT be wrapped in a fabricated horizon.
Measure alternatives retain their explicit remaining/control through
completion, and fraction completion retains zero as specified. A timed
deadline monitor instead uses the model's exact deadline clock. Quantiles use
the same measure control for both non-strict `M<=c` and strict `M<c`
transforms; the checked claim selects the comparison. A model state's
current predicate truth is re-evaluated, never copied from a provider
index. The control phase is not inferred from a reward magnitude alone:
a completed zero measure differs from an active zero measure.

#### Timed window monitor key

The `["window",residual]` member is a wire contract: EN-5 and FR-921's
checker compute it separately and SHALL produce the same bytes for the same
prefix. It states what is still owed after the positions read so far, as
pending obligations with their elapsed clocks; it does not fix how a monitor
computes it.
Each side SHALL have its own monitor, normal form, order, encoder and
reader of this member (FR-921 item 7). They may share at most a data type
for the residual's shape, with no function, no method and no derived
equality or ordering; each side sorts and removes duplicates on its own
JCS bytes.

- **Formula.** The claim's checked formula is put in negation normal form:
  `not` is pushed to the atoms by `not eventually_I p = always_I not p`,
  `not (p until_I q) = (not p) release_I (not q)`, their duals and
  De Morgan's laws, and `p implies q` is `(not p) or q`. An atom (a state
  predicate, possibly negated, with its clock atoms) is read at a position.
  `o` is the zero-based pre-order index of an interval operator node among
  the interval operator nodes of the checked formula; negation normal form
  keeps that index and changes only the operator's kind.
- **Obligation.** `[kind,o,integer,fraction]`, kind the JSON string
  `"eventually"`, `"always"`, `"until"` or `"release"`, and `o`, `integer`
  and `fraction` canonical nonnegative decimal integer strings as clock
  `value` and `cap` are above (no leading zero or sign; `"0"` for zero): occurrence `o`, read with that kind,
  started at an earlier position, whose elapsed time since that position is
  given as a region clock entry (`integer` its integer part in scaled units,
  `fraction` as FR-920 defines it; obligation clocks take part in the
  state's order of fractional parts together with the model clocks).
- **Residual.** `["accept"]`, `["reject"]`, an obligation, or
  `["and",r1,…,rn]` / `["or",r1,…,rn]` with `n >= 2`. Every operand is
  neither a constant nor of its parent's connective (nested `and` in `and`
  and `or` in `or` are flattened), operands are distinct, and they are in
  ascending RFC 8785 JCS byte order. A connective left with one operand is
  replaced by it, and constants are folded (`and` with `["reject"]` is
  `["reject"]`, `["accept"]` operands are dropped from an `and`, and dually
  for `or`).
- **Start at a position.** `S(atom)` is `["accept"]` or `["reject"]` by its
  value at the position; `S(p and q)` and `S(p or q)` combine `S(p)` and
  `S(q)`; `S` of an interval operator `o` of kind `k` is `R` of the
  obligation `[k,o,0,"0"]` at the same position.
- **Read a position** (`R`, applied once to each obligation present before
  the read, the obligations `S` creates being already read;
  `in` holds when the obligation's elapsed time lies in `o`'s interval,
  decided on the region):
  `eventually`: `(in ? S(p) : reject) or self`;
  `always`: `(in ? S(p) : accept) and self`;
  `p until q`: `(in ? S(q) : reject) or (S(p) and self)`;
  `p release q`: `(in ? S(q) : accept) and (S(p) or self)`.
- **Delay.** A delay move advances every obligation clock as a model clock;
  an obligation whose elapsed time passes its interval's upper end becomes
  `["reject"]` (`eventually`, `until`) or `["accept"]` (`always`,
  `release`). Two obligations with equal kind, occurrence, integer and
  fraction are equal and appear once.
- **Initial.** At position zero of an `on origin` claim the residual is
  `S(φ)` of the whole formula; it is normalized after every read and delay
  as above.

#### Idle tail of a timed window monitor

Read as written, the `["window",residual]` key is exact but not finite: in
an idle tail the scheduler may place any number of observation stutters
inside an open window, and each stutter at a new fraction adds an
obligation. Over `Retx`, `always[0 ms, 4 ms] eventually[2 ms, 2 ms]
holds(m.delivered)` with the first attempt delivered at 1 ms has a new
`eventually` obligation for every stutter in `(1 ms, 4 ms]`. EN-5 and FR-921's
checker SHALL therefore both replace the idle tail of a bounded-window
product by one decided state whose value is computed at tail entry, by the
rule below. They implement it separately (FR-920, FR-921 item 7).

Terms used in this rule:

- `n` is the number of interval operator occurrences of the checked
  formula. `H`, the horizon, is the largest sum, in scaled units, of the
  upper ends of the interval operators along one root-to-leaf chain of the
  formula. Every obligation starts at a time stamp at most `H` and expires
  by `H`, so every residual is `["accept"]` or `["reject"]` once time has
  passed `H`.
- **Fragment F.** A formula, in negation normal form, is in F when it has no
  clock atom and the left operand of every `until` and `release` is a
  Boolean combination of state predicates (no interval operator in it). F
  is closed under negation normal form duality. Every bounded-window
  formula of FR-204-AC-21, FR-204-AC-26 and FR-498-AC-8 is in F.
- **Decided.** A product state is decided when its residual is `["accept"]`
  or `["reject"]`, or it is a tail-entry state (below), or it is a time-lock
  (FR-204). Accept has value 1 and reject value 0; neither is expanded.

The rule:

1. **Tail entry.** At a quiescent product state `q` whose `tail` is
   `"running"` and which admits TS-5's idle-tail alternative, the
   EnterIdleDelay moves of the region route SHALL NOT be built. In their
   place `q` has one action `ProductAction::EnterIdleTail` (canonical body
   `["enter-idle-tail"]`), with one edge of probability 1 and elapsed reward
   zero, to the tail-entry state `e(q)`. The key of `e(q)` is `q`'s complete
   product key with `tail` set to `"idle-entry"` and every other member
   byte for byte unchanged; in particular its residual is `q`'s residual,
   not the folded residual of item 3, which exists only inside the search.
   The position at `q`'s time stamp has already been read. `e(q)` is
   decided and has no successor. No `"idle-ready"` or `"idle-delayed"`
   state is part of a bounded-window region product. Every other move of
   `q`, a running delay and every discrete move included, is built as
   before.
2. **Tail value.** The value of `e(q)` is computed from its key alone. For a
   maximum (`maximum`, `workload-maximum`) it is 1 when some admitted idle
   tail from `q` brings the residual to `["accept"]`, and 0 otherwise. For a
   minimum (`minimum`, `workload-minimum`) it is 0 when some admitted idle
   tail from `q` brings the residual to `["reject"]`, and 1 otherwise. An
   admitted idle tail is FR-196's: positive delays and observation
   stutters, a positive delay before each stutter, no discrete operation,
   time diverging. After tail entry nothing is drawn and no operation runs,
   so the tail is deterministic once its stutter times are fixed, and these
   values are its extrema over every scheduler. The stutter times are the
   scheduler's choice under a workload as well (FR-920's residual
   time-passing choices). For FR-920's `optimization` spelling, every
   tail-entry state counts as a state with more than one choice, whatever
   its values, so a product that reaches a tail-entry state is never
   spelled `workload`. Only the value for the item's own optimization (the
   document's `optimization`) is computed, searched and counted; a value for
   the other extremum is not part of the run.
3. **Tail folding.** Before the search, a copy of the residual of `e(q)`
   SHALL be folded on `q`'s discrete state; the key of `e(q)` keeps the
   unfolded residual. Folding uses `q`'s discrete state, which no tail position changes. For each
   subformula the tail truth is: an atom without clock atoms, its value at
   `q`; `and` and `or`, their operands' tail truth where it decides them;
   `eventually_I p` and `p until_I q'` are tail-false when `p`, resp. `q'`,
   is tail-false; `always_I p` and `p release_I q'` are tail-true when `p`,
   resp. `q'`, is tail-true; otherwise a subformula has no tail truth. A
   pending `eventually` or `until` obligation whose body (for `until`, its
   right operand) is tail-false becomes `["reject"]`; a pending `always` or
   `release` obligation whose body (for `release`, its right operand) is
   tail-true becomes `["accept"]`; the residual is then normalized as above.
   Folding is exact: every tail position has the letter of `q`'s discrete
   state, so such an obligation has that value on every tail. An atom with
   a clock atom has no tail truth.
4. **Tail search.** The search SHALL explore, from `q`'s key with `tail`
   `"idle-ready"` and the folded residual, the states reached by the idle
   tail moves of the region route: a positive delay to a time successor
   region (FR-922's time successor relation over the model clocks and the
   obligation clocks, a delay that stays inside an open region included),
   which sets `idle-delayed`, then applies expiry; and, at an
   `idle-delayed` state, one observation stutter, which reads the position
   by `R` and `S` above with `q`'s discrete state and the current clock
   region, and sets `idle-ready`. States are compared by their key bytes.
   A state whose residual is `["accept"]` or `["reject"]` is not expanded.
   Layer `L_0` is the set of states reachable from the start by delays
   alone; layer `L_k` is the set of states first reachable with exactly `k`
   stutters, that is, reachable with `k` stutters and in no `L_j` with
   `j < k`. The target is `["accept"]` for a maximum and `["reject"]` for a
   minimum. Layers are computed in order of `k`; each is a set, so its
   contents do not depend on the order of exploration.
5. **Termination and exactness.** The search SHALL stop at the first of:
   - (a) a layer `L_k` holds a state whose residual is the target: the tail
     value is the target's value (1 for a maximum, 0 for a minimum). This is
     exact for every formula: a region path to the target is realised by a
     concrete stutter set (time-abstract bisimulation of the region
     product, with the obligation clocks as clocks), and a stutter after
     `H` extends it to a time-divergent tail;
   - (b) a layer `L_{k+1}` is empty: no admitted tail reaches the target,
     and the tail value is the other value. Exact for every formula: every
     admitted tail is a region path of the explored graph;
   - (c) the formula is in F and layer `L_K` is complete without the
     target, where `K = (m + 2) · Σ_{d=0..D} n^d`, `D = (n + 1)(⌊H⌋ + 1)`
     and `m` the number of obligations in the folded residual: the tail
     value is the other value. Exact for F by the tail witness bound
     (Theorem 3.3 of [the bound argument](../../docs/timed-window-tail-bound.md)): when
     some stutter set brings the residual to the target, one with at most
     `K` stutters in `(T, H]` does, `T` being `q`'s time stamp; for a
     minimum the bound is applied to the negation normal form dual, which
     is in F. Outside F no such bound is known, and (c) SHALL NOT be
     applied;
   - (d) the request's limit is reached (item 6) before (a), (b) or (c).
   `K` is a completeness bound, not a working budget: it is about
   `4 · 2^22` for `always[0, 4] eventually[2, 2]` in milliseconds. In
   practice a search that finds no target and whose layers stay nonempty
   ends at (d), and that is the expected outcome; it is not a defect of an
   implementation.
6. **Limit stop.** The states of a tail search SHALL count towards
   `exact_prob.max_states`, and towards no other limit: tail-search moves
   are not product edges and spend no `exact_prob.max_transitions` capacity
   (FR-203's transition check applies to the product's own edges,
   `EnterIdleTail` included, only). The tail count of one tail-entry state
   is the number of distinct keys in `L_0 ∪ … ∪ L_k`, where `k` is the layer
   at which (a), (b) or (c) decides it, and the layer `L_k` is counted
   complete even when (a) finds the target in it: an implementation that
   meets the target part-way through `L_k` SHALL finish and count `L_k`
   before it reports the value. A layer `L_{k+1}` found empty adds nothing.
   The run's count is the number of reachable product states, tail-entry
   states included, plus the tail count of every tail-entry state, each
   tail search counted separately even when two of them share a key, and
   only for the item's own optimization (item 2). The run SHALL stop with
   FR-203's `Incomplete(LimitReached{MaxStates, value,
   exact_prob.max_states})` exactly when that count exceeds the limit; an
   undecided search or an infinite product has no finite count and always
   stops. An implementation may stop as soon as the states it has counted
   so far exceed the limit, because the run's count is at least that.
   Because the product and every layer are sets fixed by this rule, EN-5 and
   the checker reach the same count, and so the same stop, on the same
   request, whatever order they build in. The
   run SHALL NOT report a truncated or budgeted value, SHALL NOT settle
   `unsupported`, and SHALL NOT settle a verdict it has not decided. The same
   stop applies when the product before tail entry is itself not finite
   within the limit: positions before an idle tail can need unboundedly many
   pending target times (the `Try` model of the bound argument's §6), and outside F a
   zero-delay cycle can grow the residual without a new clock, because the
   normalization above has no absorption rule.
7. **Time divergence.** Values over the product SHALL range over the
   schedulers under which time diverges with probability 1. Time passing
   `H` decides every residual, so a behaviour that stays forever in
   undecided states never lets time pass `H` and is not time-divergent.
   Every end component of a bounded-window product whose states are all
   undecided SHALL therefore be checked as a non-progressive component of
   FR-924, delay moves included: one value, its best exit for the
   objective. This replaces FR-924's progress condition for these products.
   Inside a tail search no end component arises: a search follows finite
   paths only, and (a) to (c) read the target reached on a finite path.

What this rule leaves unproved, stated so that no implementation reads it
as settled:

- (c) relies on a hand argument with one independent check, recorded with
  its stated limits in
  [docs/timed-window-tail-bound.md](../../docs/timed-window-tail-bound.md),
  not a machine-checked proof.
- No criterion exercises (c). A tail whose layers stay nonempty needs a
  nested formula (`n >= 2`), and then `K` is at least `2 · 127` even for
  `H = 1`, far beyond a testable search; (c) is checked by inspection of
  the rule only.
- Attainment: on a finite product the minimum and maximum are attained by
  region-memoryless schedulers, realised concretely. That the concrete
  realisation of a found tail path can be chosen as a measurable function
  of the entry valuation (for example each new fraction placed at the
  midpoint of its neighbours) is argued, not written out.
- Outside F, a tail search that neither reaches the target nor exhausts its
  graph has no completeness bound; whether one exists is open.
- No finite exact abstraction is known for models that need unboundedly
  many positions before an idle tail (`Try`); such runs stop under item 6.
- That a zero-delay cycle in F leaves the residual bytes unchanged after one
  read (re-reading at one time stamp with one letter is idempotent after
  flattening and deduplication) is argued, not proved; a product in F that
  grows anyway stops under item 6 rather than diverging.
- Almost-sure divergence (item 7) is the reading FR-204-AC-4 uses; if FSpec
  FR-416 is read as divergence on every path, some suprema (the `Try`
  model's) are not attained. FSpec FR-416 owns that reading.

A timed deadline SHALL be initialized by reading the initial discrete
position at t=0. Eventually accepts iff P holds; otherwise it is pending.
Until accepts iff B holds, rejects iff both B and A are false, and otherwise
is pending. At each actual discrete post-step with t<=D, apply those same
rules to its post-state predicates; discrete steps and resets do not
advance or reset t. Equal-timestamp discrete steps remain distinct letters.
Ordinary delay moves advance clocks/deadline but are not new predicate positions
(ADR-026 TS-3), so they leave a pending phase unchanged while t<=D. The
first delay crossing D sets phase reject before any subsequent discrete
letter; an admitted workload race edge of k delay units then a discrete step applies that
crossing before reading its endpoint. Success exactly at D accepts, while
success after D cannot revive rejection. Accept/reject are absorbing
product control, with no pending action/accumulator synthesized.

At t=D a pending state SHALL NOT reject merely because its clock reached D:
all admissible discrete steps and TS-5 idle observation stutters at that
timestamp remain available. If no admissible such letter can meet the event
before the horizon passes, TA-6 replay/closure must re-enumerate guards,
urgency, time invariants and idle control, then close pending as reject.
A time-lock follows ADR-026 TD-2's separate item rather than inventing a
delay edge or a false-extension letter. Zero-time cycles are decided over time-divergent behaviours (FR-204,
FR-924), not refused. These timed moves do not use FR-338's counted event-position counters.
Every bounded-window shape FR-204 admits is decided; the region route of
FR-922 uses FR-920's region key in place of this digital alternative.

A quiescent state SHALL retain ADR-026 TS-5's timed idle-tail alternative,
even if the behavior chooses to end discrete operations there while later
operations could otherwise be enabled. The first positive unit delay on
that chosen tail changes running to idle-delayed. Subsequent tail delays
advance every clock and the deadline exactly as ordinary delay does, and
keep idle-delayed. At a chosen observation instant, an idle-delayed state
emits one terminal-stutter letter from its **current clock valuation** and
unchanged non-clock state, then becomes idle-ready. That observation has
no reset or extra elapsed increment: the preceding positive delay was
already applied. Each subsequent stutter requires another positive delay.
The clock atoms permitted by DF-6 are evaluated at every such letter.
Choosing when to observe retains every TS-5 positive-delay choice on the
admitted digital grid; it does not force a letter after each delay unit.
After entering idle mode no ordinary discrete operation may resume.

An admitted infinite digital behavior either has infinitely many ordinary
discrete observation letters and time diverges, or has finitely many such
letters and then follows the irreversible idle-tail construction. A
running delay-only suffix is not a substitute for the TS-5 extension.
A digital idle-tail run is admitted exactly when it emits infinitely many
such observation stutters; between them it takes a positive number of delay
units. This represents TS-5's time-divergent repeated positive-delay stutters,
not an additional authored fairness constraint. A delay-only infinite path
with no more observation letters is not that TS-5 behavior and cannot be
used as its witness. Conversely, arbitrarily long **finite** waits before
the next stutter remain admitted; no observation period or progress bound
is imposed. The core checks this existing behavior admissibility, including
when consuming a lasso/policy/component, rather than dropping the tail or
silently making infinite skipped observations a counterexample. At a truly
quiescent terminal state, continuation uses these tails; there is no
bounded-profile last-discrete-step closure or atomic false extension.
Until/eventually control reads the tail stutters with the same inclusive-D
rules as a discrete letter. Delay crossing still rejects before a later
stutter, so a tail observation exactly at D can accept while one after D
cannot. Time unit, capped clocks, deadline and idle phase remain in every
key, including a decided control state.

For timed Reach/expected elapsed, target predicates are read at the initial
observation and at resolved discrete/IdleObserve **observation edges**, not
at a pure delay state's updated clocks. An analysis target sink may be used
internally for a successful observation edge, without adding a monitor or
accumulator default to the public key. Its predecessor edge carries the
actual elapsed reward and observation; the checker rederives it. This avoids
mistaking x>=1 at an unobserved idle-delayed node for reaching the target.
FR-198/ADR-028's admissibility-aware optimization and FR-202's exact induced
chain evidence use that same relation.

At model position zero, a measure is inactive unless A holds; when A
holds it is active, or complete with magnitude zero when B also holds.
Thereafter an active measure adds the reward of the model step entering
the new position, then completes at the first B. A step before A
activates contributes nothing. The first activation is retained, not
restarted by a later A. At the horizon, an active measure without B is
censored and an inactive measure is unactivated. Censored means greater
than every finite threshold, not an arbitrarily large finite reward.
At the horizon, EN-5 SHALL decide a measure that never activated as
`Unactivated`: a decided, absorbing control phase of its own, with
`activated` false and amount zero, which differs from a measure completed at
magnitude zero and from an active one at zero. A quantile claim is
conditioned on activation (ADR-024 PF-4), so an unactivated behaviour lies
outside the distribution the quantile is taken over, and its decided state
takes XF-2's terminal reward `[activated] · (…)`, which is 0.
These rules are FSpec FR-407's measure semantics, not a new activation
convention. At a terminal model state the bounded measure continues on
the specified zero-reward stutter steps through its horizon; a bounded
formula instead uses FR-126's profile closure. On a terminal stutter step,
EN-5 SHALL advance an active `steps` measure by 1, an active `accumulate` by
0 (every reward is 0 on it) and a fraction by the position it leaves, as on
any model step, so a `steps` measure that is active at a terminal state
keeps counting to its horizon.

For a weighted fraction, each included position's weight is the reward
of the step leaving it (FR-407). Its predicate is evaluated at that
source position. The contribution is added when that actual model step
is resolved, including the step leaving position h. The remaining count
decrements once per included contribution, not once per intermediate
scheduler node. At a terminal position that departing stutter has zero
reward. An unweighted fraction contributes one per included position,
including h; its numerator increments precisely when P holds. At
completion, denominator zero remains zero and the owning fraction
semantics decides its disposition; the key SHALL NOT fabricate denominator
one or hide an undefined quantity.

`accumulator` is null for an event with no measure and for the three
exact-only forms. Otherwise it is exactly one of these alternatives:

| Measure | Canonical accumulator |
| --- | --- |
| steps | `["steps",activated,amount]` |
| accumulated reward | `["reward",activated,reward,unit,amount]` |
| unweighted fraction | `["count-fraction",true_count,position_count]` |
| weighted fraction | `["weighted-fraction",weight,unit,true_sum,total_sum]` |

`activated` is an actual Boolean. False entails exact amount zero and
inactive/unactivated control; true entails active/complete/censored
control. It distinguishes a nonactivated path from an activated path of
zero reward. Fractions begin at position zero and have no conditional
activation, so their alternatives do not invent an activation flag.

Counts are canonical nonnegative arbitrary-precision decimal strings.
A finite amount or sum is the reduced exact nonnegative rational array
`[numerator,denominator]`, denominator positive, gcd one, zero exactly
`["0","1"]`. Steps use a nonnegative integer string instead of a
rational. Canonical decimal strings admit no leading zero/sign; no
floating-point number, rounding mode or host integer limit enters them.
An accumulated decimal reward is converted to its exact rational value
for arithmetic, while a random argument's typed decimal retains its
declared coefficient/scale as FR-181 requires. They are different roles.

`reward` or `weight` is `[model_node,identifier]`: the existing FR-185/
FR-187 model-scoped reward Identifier, paired with its checked declaring
model's FR-322 NodeId object. This does not invent a reward node id or
qualified-name alias. Each operation contributes that named reward, or
zero when it declares none. The checker resolves the exact identifier
through the checked model before accumulation. `unit` is null for a
plain numeric reward with no unit, otherwise the admitted UnitId represented as
`["declared",unit_key]` for a declared unit, with `unit_key` the unit
declaration's structural node key, or `["compound",unit_form]` for a compound
unit, with `unit_form` its canonical unit-expression form (ADR-013 T-6,
FSpec FR-142). Neither a display `ms` nor another equal-dimension unit
substitutes for the selected unit. Amounts use the checked claim's
normalized comparison unit for accumulate, and the checked weight's
unit for weighted fraction; conversion is the existing exact unit graph.
No new unit domain is minted by this representation.
For a finite elapsed-window fraction `weighted by delay`, and only for that
measure family, `weight` is instead the literal `"delay"`. Its `unit` is the
original timed objective's authenticated time UnitId, and the two sums are
exact durations in that unit. Scaled construction ticks are divided by the
original scale before encoding; they are not physical-duration sums. The
native accumulator owner admits this alternative once, and all consumers
use that owner. A reward named `delay` still uses the declared-reward array
and never aliases the literal. The monitor and duration rules are
[FR-920](FR-920-emit-a-timed-product-probability-certificate.md)'s; there is
no new virtual reward declaration or count-of-positions interpretation.
An explicitly dimensionless compound-unit quantity still retains its
actual compound UnitId; it is not a plain numeric reward with null unit.

For steps/reward used only by comparison or quantile, all active finite
amounts greater than c SHALL normalize to the **single** amount
`["above-bound"]`. Exact equality to c remains exact, preserving `<`
versus `<=`. Thus any above-bound semantic representative is encoded
identically, without selecting c+1 in a possibly dense rational/unit
domain. This supersedes ADR-028 PR-4's freedom to retain any arbitrary
above-bound magnitude. The AC-2 representative 6 ms at c=5 ms denotes
this tag; it does not require retaining the numeral six. A negative c
still uses the exact checked comparison; when activation occurs, zero
may already normalize above that c. Unactivated zero is retained as zero
because the conditional measure has not begun. A censored measure uses
amount `["censored"]`, distinct from finite overflow, and its monitor
phase must be censored. A complete finite-overflow measure retains
complete control plus `["above-bound"]`.

Both fraction sums SHALL remain exact, without saturation or ratio
reduction of the pair. The terminal ratio may reduce, but the retained
sums do not. Paths with sums (1,2) and (2,4) have equal current ratio,
yet a later true contribution of weight one produces 2/3 versus 3/5.
Coalescing these pairs before completion is unsound. This representation
also retains both sums at completion; no extra decided-state quotient
is introduced. Finite horizon and finite reward supports yield finitely
many possible exact sums, so truncation is unnecessary for finiteness.
Unweighted counts satisfy `0<=true_count<=position_count<=h+1`; weighted
sums satisfy `0<=true_sum<=total_sum`. Imported violations refuse.

`pending` is null at an ordinary model-position state, otherwise exactly
`["drawn",schedule,random]` for a discrete draw at the current model state,
or, at a timed every-scheduler tie decision state (FR-204 "Ties under every
scheduler"), FR-920's `["tied",remaining]`. A timed every-scheduler residual choice uses this same ordinary drawn
alternative at the **already delayed** digital source state. Under every
scheduler a `discrete` delay distribution applies as under a workload (FR-204
Admission, FR-923), and a continuous one is unsupported; the digital product
has separate unit-delay moves then enabled discrete draws. Under a workload,
a given-delay race outcome is one edge with its exact probability, delay and
discrete endpoint. When the winning delay ties multiple identities, the edge
records their complete ordered firing sequence, applies still-enabled
identities in that order at the same instant, and ends only after the sequence
is applied (FR-204). A draw with multiple post-states stops NotMarkov under
the existing admission. It is not a positive pending race. There is no
drawn-timed tag or retained unapplied winning delay alternative. Supplying
one refuses.

`schedule` is
`[operation,receiver,arguments]`: operation is its existing WireNodeId
in FR-322's exact NodeId object shape; receiver is the FR-181 reference
triple object for its actual ObjectKey; arguments are its non-random
typed values in parameter declaration order. FR-187's ScheduledIdentity
requires an object receiver; no null/default receiver is added here.
`random` is the vector of typed values in random parameter declaration
order, including a genuinely drawn empty vector. Neither vector is a
set, sorted by value or combined with the other. The schedule omits
random arguments; the pending pair retains them separately.

All argument/draw leaves SHALL use FSpec FR-181's complete typed
canonical forms: integer strings; Boolean truth; float32/64 exact bits;
reduced rational; retained decimal coefficient/scale; exact text;
option with true None; set/bag canonical element order with bag
multiplicity; sequence/ordered-set own order; declared record fields
and tuple positions; enum/union declared qualified identity and member;
and reference universe/type/object-identity bytes. Quantities retain
the declared unit identity in that form. Existing field absence differs
from a typed null value. The leaf type is filament-exact Value with FSL's
checked type/identity resolution; FCD's retained SemanticValue JSON
object arrival order, duplicate members and number lexemes are not
canonical Value identity. No new leaf algebra or wire transition alias
is introduced.

An intermediate SHALL retain the source model, monitor and accumulator
unchanged after the draw and before scheduler selection. Its schedule
must be enabled there, its argument and random vector arities/types must
match the checked operation, and that draw must have multiple actual
post-states under SCH-2. The subsequent selected post-state advances
model-position control and accumulated reward exactly once. In a timed
ordinary drawn state the retained source clocks/deadline already include
preceding delay moves; resolution applies only the actual discrete data/reset
and predicate update, without repeating a delay or clock increment. No idle
tail has an ordinary drawn action. The checker
re-enumerates this relation; a provider cannot create a pending key
merely by supplying a well-formed tuple. Distinct receiver, operation,
non-random argument, random position/value or actual None/pending pair
changes complete identity, even at one model state.

Admission SHALL reject unknown/extra/missing members, non-JCS octets,
noncanonical numbers/rationals, incorrect model/unit/node domains,
monitor indices, wrong monitor/accumulator alternatives for the checked
claim, inconsistent activation/phase/counts, arbitrary saturation
magnitudes, reordered vectors, impossible pending states and foreign
formula contexts before they enter certificate membership. Complete
keys rederive from the checker-owned successor and terminal relation;
syntactic admission alone supplies no model state or authority. Budgets
stop explicitly under FR-203/FR-259 and produce no truncated key,
default monitor, default accumulator or fabricated pending data.

#### Idle tail of a plain deadline monitor

A claim whose monitor is one deadline clock (`eventually[0, D] B`,
`until[0, D](A, B)`, and `always[0, D] B` as the complement of `eventually[0,
D] not B`) has no `["window",residual]` and no obligation list. Over the
region route its quiescent state `q` takes the same single `EnterIdleTail`
move (item 1 above, with the key `q`'s key at `tail` `"idle-entry"`), and the
value of `e(q)` is a function of the key alone: the monitor state, the place of
the deadline clock `z`, and the letter of `q`.

The tail repeats `q`'s letter at stamps in any region reachable from `q`'s
region by a positive delay, including a delay that stays inside an open region
(time passes inside an open or unbounded region; that is not a region move).
A quiescent state has no time invariant, so a scheduler may place no
observation stutter in the window `[0, D]` (one jump past `D`), and may place
one when the window is still reachable. Write "window reachable" for `z <= D`
and "decided" for a monitor that has already accepted or violated from the
positions read so far. The stutter letter is `q`'s letter, so a body that fails
at `q` fails at every stutter.

| Monitor | Maximum (the scheduler wants acceptance) | Minimum (the scheduler wants rejection) |
| --- | --- | --- |
| `eventually[0, D] B` | decided accepted: 1. Otherwise 1 when `B` holds at `q` and the window is reachable, else 0 | decided accepted: 1. Otherwise 0 |
| `until[0, D](A, B)` | decided accepted: 1. Otherwise 1 when `B` holds at `q`, `A` holds at every earlier position and the window is reachable, else 0 | decided accepted: 1. Otherwise 0 |
| `always[0, D] B` | decided violated: 0. Otherwise 1 | decided violated: 0. Otherwise 0 when `B` fails at `q` and the window is reachable, and 1 when `B` holds at `q` |

The `until` row's "`A` holds at every earlier position" is carried by the monitor phase, not by an argument of the tail value: a pending `until` has read `A` true at every position so far, and a position where `A` fails has already moved the monitor to violated before the tail. The tail value therefore takes no `A` reading (FR-196-AC-22).

The producer and the checker each compute the value from the key alone and do
not share the function (FR-921).

#### Idle tails of the idempotent region monitors

A region product of a form whose readings take the discrete state only
(an unbounded reach or `until`, an elapsed measure, a steps measure, and an
expected elapsed time whose target reads no clock) builds no tail state: no
`EnterIdleTail`, no `"idle-entry"`, no `"idle-ready"` and no `"idle-delayed"`
state. Every stutter of an idle tail repeats the quiescent letter of `q`, so
a stutter reads what `q`'s position read and changes no phase; the tail adds
nothing to the delay moves, which reach the unbounded region, whose time
successor is itself and whose wait has a positive elapsed reward. Waiting for
ever at a quiescent state is therefore that wait loop, and the values below
follow from the phase alone. The plain deadline monitor and the window monitor
are not in this list: a stutter placed while their window is reachable can
decide them, so they keep `EnterIdleTail` and their tables above. An expected
elapsed time whose target reads a clock has stutters that change the letter and
is not decided on the region route (FR-204 Admission).

| Monitor | `q`'s phase | Value after the delay moves |
| --- | --- | --- |
| `eventually p`, `p until b` (unbounded) | `p`, resp. `b`, false at `q` | 0 for the maximum and the minimum: no stutter reads the target true |
| elapsed measure | inactive (`A` false at `q`) | stays unactivated: 0 (FR-877-AC-10) |
| elapsed measure | active, the measure clock `z <= W` or `z > W`, `B` false at `q` | censored once `z` passes `W`, whichever side of `W` `z` is at `q`: `-q` (FR-877-AC-10) |
| steps measure (the rule for QSL-3683; no region product is built today) | active with count `n`, `B` false at `q` | censored at the window end with count `n`: the censored reading, whichever side of the window end the clock is |
| expected elapsed time | target false in every region | +infinity: the unbounded wait's elapsed reward is positive each step and its partial sums diverge |

Hand rows (arithmetic by hand). One clock `x`, largest constant 1, cap 2: its
regions are `x = 0`, `0 < x < 1`, `x = 1` and `x > 1`, four regions, the last
its own successor with a wait of positive elapsed reward, so a quiescent
non-target state has expected time `1 + 1 + 1 + ...`, +infinity. For an elapsed
measure with `within = 4 ms` and `q = 1/2`: active at `z = 3` gives `-1/2`;
active at `z = 5` is already censored and gives `-1/2`; complete at `M = 2`
against `<= 3` gives `[2 <= 3] - 1/2 = 1/2`.

### Worked canonical vectors

Hold the actual rederived binding B, model form M, checked reward/model/unit
identities and FR-338 formula context fixed for each pair. `P(B,X,H,M,N,A,D)`,
with X the instance and H the activation phase, is exactly
the JCS UTF-8 array defined above; this parameterized notation specifies
full key octets without guessing a semantic model form. Component body
strings below are exact ASCII octets; embedding them uses these same
JSON values, not an additional JSON/base64 string layer.

| Case | Canonical body / outcome |
| --- | --- |
| unbounded Reach, ordinary state | monitor `null`, accumulator `null`, pending `null`; a supplied zero steps accumulator refuses. |
| measure never activated at the horizon | `["steps",false,"0"]` with `["measure","0","unactivated"]`, decided; it differs from `["steps",true,"0"]` with `["measure","0","complete"]`. |
| steps before activation versus active zero | `["steps",false,"0"]` differs from `["steps",true,"0"]`; matching monitor phases are inactive versus active. |
| threshold 5, active amounts 5, 6, 7 | `["steps",true,"5"]` differs from `["steps",true,["above-bound"]]`; 6 and 7 produce that same overflow body. |
| horizon expires active without B | `["steps",true,["censored"]]` with `["measure","0","censored"]`; this differs from finite overflow at a completed B. |
| exact nonnegative arithmetic | 2/4 is emitted `["1","2"]`; an imported `["2","4"]`, `["0","2"]`, `["1","0"]`, negative numerator or `"01"` refuses. |
| weighted pairs (1,2) and (2,4) | Sums encode `["1","1"],["2","1"]` versus `["2","1"],["4","1"]`; full keys differ and a true weight-one step yields exact ratios 2/3 versus 3/5. |
| fraction horizon 1 | unweighted P true then false completes at `["count-fraction","1","2"]`; weighted positions with weights 2 then 1 complete at exact sums `["2","1"]` and `["3","1"]`. |
| pending draw with no random parameters | `["drawn",schedule,[]]` differs from null when that real residual nondeterministic draw is admitted. |
| two random Booleans | `[{"type":"boolean","value":true},{"type":"boolean","value":false}]` differs from the reversed vector; type and declared parameter positions are retained. |
| `on each` waiting versus active | `P(B,X,"waiting",M,N,A,D)` differs from `P(B,X,"active",M,N,A,D)`, and two instances X1 and X2 at one model state differ; an `on origin` claim writes null for both X and H. |
| repeated model key | Changing only the `over` binding, the `on each` instance, its activation phase, formula remaining horizon, measure activation, exact sum, phase or pending receiver changes P's octets; reversing graph discovery order changes none. |
| typed draw identity | Positive and negative IEEE zero bits differ; two NaN payloads differ; option None differs from a present value; a reference with another universe differs even with the same object identity bytes. |

Timed vectors use ADR-028 §15.5's actual checked Retx/Deadline context.
Let S be its complete non-clock state with delivered false, U its actual
ms UnitId, and I the resolved Msg::x clock identity for object m; these
three existing semantic leaves are rederived, never invented values.
The **entire digital model body**, in its specified array order, is
`["digital",S,U,"1",[[I,"0","3"]],["deadline","4","0"],"running"]`
initially and
`["digital",S,U,"1",[[I,"1","3"]],["deadline","4","1"],"running"]`
after one unit delay. The independent expected numeric/string octets are
`"1"`, clock cap `"3"` and deadline D `"4"`; S,U,I must be substituted as
parsed canonical values, with no additional string/base64 layer. Cap 3 is
TA-3's largest comparison 2 plus one; undelivered reachable valuations
remain <=2 by the invariant. Arbitrary cap 2 is refused even though that
projection covers those reachable valuations.

At elapsed 2 after a losing send, the body is
`["digital",S,U,"1",[[I,"0","3"]],["deadline","4","2"],"running"]`
and the monitor remains `["deadline","eventually","pending"]`.
Two keys differing only in x=0 versus x=1, or t=2 versus t=3, differ;
reversing object-clock discovery order normalizes to identical bytes.
A successful send at t=4 has monitor `["deadline","eventually","accept"]`;
a losing send at t=4 stays pending while same-time admissible moves are
considered, then closes reject when no such success is possible. A unit
delay from t=4 yields t=5 and `["deadline","eventually","reject"]`, even
if a subsequent send succeeds. Two discrete steps at t=2 leave the deadline
clock 2; two unit delays with no discrete step advance it to 4 without
creating predicate letters. An until deadline with A false/B false rejects
at its discrete position even before D; B true at D accepts regardless of A.
A real every-scheduler residual discrete choice after two delay units
retains `["drawn",schedule,random]` at that already-delayed running model
state. Its resolution does not advance the deadline again. A workload race
with multiple post-states refuses NotMarkov; under every scheduler a declared
delay distribution refuses DelayDistribution. Neither refusal is a pending
positive, and `["drawn-timed",schedule,random,"2"]` is an unknown-tag negative.

Idle-tail adverse vector: a checked quiescent object has x=0, no operations,
no time invariant/urgency and claim `eventually[0,1] holds(x>=1)` under the
timed profile. Its x cap is 2 and D is 1. Write J for its actual clock identity
and T/V for its complete non-clock state/time unit. Initially the model body
is `["digital",T,V,"1",[[J,"0","2"]],["deadline","1","0"],"running"]`.
One positive tail delay gives
`["digital",T,V,"1",[[J,"1","2"]],["deadline","1","1"],"idle-delayed"]`
with monitor still pending. The terminal observation stutter at time1 emits
x>=1 true, gives tail idle-ready at the same x/deadline values and accepts.
Closing at the initial discrete position would incorrectly reject this
admitted behavior. A next observation delayed until time2 instead rejects
on crossing D before its true stutter. Both choices are admitted TS-5 tails;
this vector states their different trace results, not a uniform probability
or all-behaviors proof. A second stutter with no intervening positive delay,
a reset on the stutter, resumed operations after entering idle mode, omitted
idle control, and treating idle-delayed as an absorbing no-letter terminal
all refuse. An infinite tail delay cycle with no more observation stutters
fails TS-5 admissibility; arbitrarily long finite waits are preserved.
Tail action/policy oracles: at x=1/t=D=1, the same idle-delayed key admits
`["idle-observe"]` (zero elapsed reward, accepts x>=1) or `["idle-delay"]`
(elapsed reward1, crosses D and rejects). Replacing Observe by delay is a
semantic change, not an alias. At a quiescent running key `["delay"]` and
`["enter-idle-delay"]` have the same one-unit clock change but different
irreversible control; their action bodies and resulting keys differ.
Observe from idle-ready, a scheduled-operation alias for Observe, and a
missing/unknown semantic choice refuse. Replay compares the complete target
key, actual phase/clock/deadline, letter/no-letter and elapsed reward once.

Unbounded expected-elapsed oracle uses the same quiescent x>=1 target with
no deadline, actual None monitor/accumulator and cap2. Every finite first
observation wait N>=1 is admitted and has elapsed N. The minimum is1 and
the supremum is +infinity, although no deterministic memoryless policy may
witness an arbitrary finite wait at the capped same key. For threshold3,
choose EnterIdleDelay initially, IdleDelay at idle-delayed x1, and at capped
idle-delayed x2 choose IdleDelay with exact probability3/4 or IdleObserve
with1/4. Expected additional delay is3, so total expectation is5>3 and the
first observation occurs with probability1. After every observation, idle-ready chooses IdleDelay; the resulting
idle-delayed x2 uses that same 3/4 Delay versus 1/4 Observe distribution.
No history switch at the same key is required after the target. This is an almost-surely admitted
randomized memoryless witness with no authored fairness set. Its finite
support chain/certificate is checked in exact rationals; delay forever is
inadmissible and is not offered as an attaining infinity witness. Values
before target are5 initially,4 at idle-delayed x1,3 at capped idle-delayed x2,
and0 as the terminal contribution of a target observation edge; that
analysis sink is not a public ProductKey/certificate value row. The last
equality is3=3/4*(1+3)+1/4*0.
A certificate claiming maximum3 from deterministic policies alone fails.

Observation-edge alias adverse vector: a closed-clock object has x initially0,
f initiallyfalse and two one-shot operations, both requiring not f and setting
f true without reset: early with x<=1, late with x>=2. There are no invariants,
urgency or delay distributions; after f true neither operation is enabled,
so no ordinary zero-delay cycle exists. For Reach/expected elapsed until
x>=2, cap is3 and monitor/accumulator/deadline are actual None. Early at x1
then UnitDelay to x2 reaches the exact running key (f=true,x2) with the
quantity still unhit. Late at x2 reaches that **same** key through a goal
observation edge. The late edge has terminal contribution0 for elapsed;
the earlier pure-delay arrival has residual minimum1 (enter-idle positive
delay, then Observe). A certificate fixing the shared public key to0 merely
because its clock atom is true fails. No goal bit/local visit counter is
added to ProductKey: edge-goal evaluation and distinct objective termination
supply the checked meaning.

Adverse inputs include missing/reordered/duplicate clock identities, reset
of the deadline, wrong scale/cap, timed monitor local index, absent deadline
for Deadline, an event-position formula wrapper for timed Deadline and
acceptance justified only by a post-D predicate. Terminal closure and a
resource stop must preserve the same complete digital form.

These vectors prescribe prospective qualification, not implementation PASS.
Every component of the applicable canonical key form must be round-tripped
by each consumer, including the conditional `root` component when present,
with rejection loci and no model-only shortcut.

### The partial product

`ProbBuild::Partial` is the result of a build in which `max_states` denied a
successor key; no other budget produces it, so the variant names that limit.
Its `product` is the explored prefix: at most `max_states` states, each with
its complete canonical key, and the edges between them. A denied successor has
no state, key or edge in it. The other edges of its source keep their own
probabilities, so a row of the prefix may sum to less than 1. `lower_product`
is a completion of `product` for the solver alone, in which every omitted
edge, with its choice, action, draw, probability and rewards, leads to one
added absorbing state decided `Reject`; no row is renormalized. Over an
exact-only form, whose keys carry no monitor, the added state is absorbing as
a terminal state is (FSpec FR-406 "Behaviours and their measure"): its one
edge is a terminal stutter to itself with probability 1 and zero reward. Over
a monitored form its decided control absorbs it and it has no edge. The added
state is no product state: its key enters no certificate document, path or
result.

## Behavior

### Shared row admission and product custody

Probability builders SHALL use the shared discrete-step producer and shared
row store for model stepping and row publication. A product position is the
typed pair of its owner-scoped model-row identity and its complete semantic
product remainder: binding, instance and activation, monitor, accumulator,
pending draw or resolution, timed control when present, and every other field
that can change enabled choices, observations or future product behavior.
Equality of model rows alone SHALL NOT merge product positions. These runtime
identities do not replace the existing canonical `ProductKey` encoding or
certificate bytes.

The producer SHALL expose each grouped event as borrowed source and target row
views with its original ordered edge occurrences and authenticated position
identity. The product consumer SHALL admit the complete target position before
constructing or retaining its target representation. Only after admission may
the consumer retain the corresponding post row. A novel position SHALL prepare its row, index, product payload, predecessor,
queue entry and requested edge custody using fallible allocation before one
atomic commit. A preparation failure publishes none of them. A hit reuses the first admitted position and predecessor, and retains
every requested edge occurrence even when the novel-position capacity is full.
No deferred custody handle may own a post row for an unadmitted position.

Every incoming edge occurrence SHALL retain its source position, target
position and producer order. Parallel occurrences that reach one target remain
distinct edges; their probability or multiplicity SHALL NOT be combined unless
the existing probabilistic rule explicitly requires summation for draws with
the same post-state and rewards. The consumer SHALL account for each returned
edge range exactly once, including zero-post and multiple-post events. It SHALL
not materialize a vector of target rows before checking position admission.
Where the product semantics use a pending position, the consumer SHALL admit
that draw or pending position before resolving its post-state. Direct
single-post edges retain their existing edge representation, with borrowed
target views passing the admission gate before target construction or row
custody. A zero-post event retains no post and keeps its existing typed
refusal. The minimum-position guard sweep SHALL use its own position domain
and SHALL inspect the required range beyond an already decided control before
product admission can hide a finding. The undefined-read barrier remains in
force.

- Under a workload, the product SHALL be a DTMC whose edges are FR-187's
  `weighted_steps`; a `NotMarkov` from FR-187 SHALL stop the build with
  `Unsupported(NotMarkov{…})`.
- Under every scheduler, the product SHALL be an MDP whose actions at a
  state are FR-187's `actions`. A draw with one post-state SHALL be an edge
  with the draw's probability, summed over draws that reach the same
  post-state. A draw with several post-states SHALL lead, with its
  probability, to an intermediate state keyed by (state, action, drawn
  vector), whose actions are its post-states, each with probability 1
  (SCH-2). A draw with no post-state SHALL stop the build with
  `Unsupported(NotMarkov{…})`.
- For a bounded event, the product SHALL pair each model state with the
  state of FR-126's deterministic monitor for the formula, read at model
  states only, never at intermediate states, with FR-126's closure at
  terminal model states. Timed deadlines SHALL instead use the closed
  digital model and deadline control/advance/closure defined above, through
  FR-204. Accepting and rejecting monitor states SHALL be
  absorbing decided states.
- For a bounded measure, the product key SHALL retain the complete
  canonical monitor and accumulator above, with its actual activation,
  count/reward, unique above-bound/censored amount and horizon/control;
  a weighted fraction SHALL retain both exact sums through completion.
- For a `Reach`, `ExpectedReward`, `MeanTime` or `LongRunFraction` form, EN-5 SHALL use
  the MDP or DTMC itself as the product, with the predicates as state labels and
  rewards on edges.
- When EN-5 attempts to read a model state and an atom, state predicate,
  measure or reward the claim reads evaluates `Undefined`, EN-5 SHALL stop
  before inserting that state or advancing its control, at the first such
  attempt in canonical breadth-first order, and return
  `ProbBuild::Undefined`, whose `UndefinedPath` is the refutation's evidence,
  with `UndefinedEvaluation{where, cause}` (ADR-028 XV-8, ADR-018 UE-1).
  The attempted state may be an initial state, whose path has no step and
  position 0. A read that is refused, with no value undefined, is a
  `ProductRefusal::PredicateRefused`, not a refutation.
- Over every scheduler, the `UndefinedPath` SHALL carry `resolved` at each
  step whose draw has several post-states.
- A resolution edge SHALL carry every reward of the model at 0.
- When the selected post-state's predicates are defined, resolution of an
  intermediate state SHALL advance the monitor and the accumulator once,
  with the draw's rewards. If the read is undefined, Behavior's pre-read
  rule takes effect before this advance.
- For each subject initial state and `over` binding whose position-zero reads
  are defined, the initial product state SHALL pair with the monitor's
  successor on position 0. If a position-zero read is undefined, the state
  is not inserted; Behavior's pre-read rule supplies the key and
  claim-initialized control.
- Exploration SHALL use FR-101's canonical breadth-first order, so the
  product, its state numbering and its edge order are functions of the
  subject, the claim and the limits.
- When exploration reaches `max_transitions` or `max_automaton_states`, or
  `max_states` denies an initial state's key, EN-5 SHALL stop the build and
  name the limit (FR-203).
- When `max_states` denies a successor's new key, the target's FR-203-AC-14
  `MaxStates` stop, EN-5 SHALL construct no representation of that target and
  keep no edge to it, SHALL continue to expand the admitted states in the same
  order under the other rules of this requirement, and SHALL return
  `ProbBuild::Partial` when that exploration ends. A key already admitted
  reuses its slot. A later undefined read still returns
  `ProbBuild::Undefined`, and a later `max_transitions` or
  `max_automaton_states` limit still stops the build. Only partial evidence
  reads a `Partial` product (FSpec FR-411 "Evidence on a partial product",
  FR-1042); when it settles nothing, the item settles as FR-203 states for a
  budget reached, `Incomplete(LimitReached)` naming `exact_prob.max_states`
  and its value.

## Reset-position long-run product

For [FR-204](FR-204-check-probabilistic-timed-automata-through-digital-clocks.md)'s
class R, the producer SHALL build the finite `reset-position/v1` projection
at actual initial and post-operation positions whose live clocks are all zero.
The complete root state includes nonclock values, object and collection shape,
binding/initial scope and the predicate truth read at that position. The
producer SHALL hold that truth through every delay and pending control, and
SHALL read the predicate again only at the next actual post-position. An
undefined actual-position read retains this requirement's existing canonical
first-undefined path contract.

For each root, scheduled identity and constant-law legal interval, the product
SHALL retain each closure endpoint approached from that interval. A singleton
is its own endpoint. Its expansion has exactly these three stages:

1. `R -> B`: choose the interval/endpoint by `PostState(B)`, with denominator
   the total endpoint delay and numerator that delay times the held truth;
2. `B -> D`: the sole `Identity` action draws the complete current vector with
   its original exact probability, creating a distinct D for every positive
   vector even when it has one feasible post state;
3. `D -> R'`: one `PostState(R')` choice per feasible complete post state of
   that current draw, with all next live clocks zero. This is the actual
   operation completion and the next predicate position.

The last two stages have zero numerator and denominator. The producer SHALL
retain every draw and every feasible post choice, not only a policy's selected
branch. It SHALL use the interval's complete constant law at a closure endpoint,
not evaluate an excluded endpoint as a literal enabled action. It SHALL retain
an independently established operation-free flow-to-lock as a terminal choice
of payoff 0. An already terminal quiescent root has payoff its held truth only
when that truth is constant at every tail observation. Terminal observations
are not stages subject to the recurrent positive-delay bound.

The state key SHALL use the existing shared boundary-region key and its
validator/encoder, with one typed monitor control in their qualified-core
owner.

This staged `on origin` family SHALL retain `instance = null` and
`activation = null` in every complete key; the original `over` binding and
initial-state scope remain intact. Nonnull instance/activation is malformed
for this projection, not permission to discard an `on each` instance or its
conditioned reading.

The monitor alternatives are:

| State | Monitor | Other key members |
| --- | --- | --- |
| R | `["delay-long-run","reset",b]` | Complete actual root; live clock places/corner zero; pending absent; running tail. |
| B | `["delay-long-run","endpoint",b,source,a,I,side]` | Source discrete state; interval's one-sided endpoint region/corner; pending absent; running tail. |
| D | The B monitor | B model/corner and existing pending identity/current-draw alternative. |
| L | `["delay-long-run","stop",b,source,"lock"]` | Independently reached locked valuation/region/corner; pending absent; decided payoff 0. |

Here `b` is a boolean, `source` is the existing URL-safe unpadded base64 of the
complete canonical R key, `a` is the shared `Identity` action body, and `side`
is `lower`, `upper` or `point`. I has exactly `lower`, `lower_closed`, `upper`,
`upper_closed`: bounds are canonical natural strings in plain LCD-scaled ticks,
flags are booleans, and equal bounds require both closed and `point`. Source,
identity, I and side distinguish different approaches to a shared endpoint.
The inherited clock cap/saturation rules apply; total delay is derived from
the root and interval endpoint, never representative clock differences.

The producer SHALL enumerate all reachable R/B/D/L states from all roots and
actions. Raw no-change delays and subdivisions have no rows because this is
the specified observation-preserving projection, not permission to omit
reachable states from another construction. The checker independently
reconstructs it under
[FR-921](FR-921-check-a-timed-product-certificate-without-the-engine.md).

### Observed reset-position keys

For FR-204's observed reset-position reduction, the producer SHALL retain the
same R/B/D/L stages and complete nonclock state, actual operations and laws.
Only clock ages outside the canonical FSpec FR-725 least retained-field closure
are omitted from region/corner entries; every possible live retained slot stays.
The objective SHALL identify `observed-reset-position/v1`. Literal
`reset-position/v1` continues to require every next live source clock to reset
and encodes its original full source clock set. A quotient's omitted ages are
reconstructible from the preserved timed source history, whose initial ages
are all zero; no extra operation or predicate position is introduced.

### Complete static reset constants

When deriving a timed product's canonical LCD, the producer SHALL read every
normalized static reset constant, including `Written::Fresh` values nested
under collection literals, filters, flattening, conversions and both sides of
maps. It SHALL read the checked provenance tree, without filtering by current
liveness, reachability or a selected policy. Generic data literals no longer
contain these clock components after checking and SHALL NOT replace this
source. The checker independently reconstructs this set (FR-921).

## General region-corner long-run keys

For FSpec FR-725's `region-corner-envelope/v1` projection, the shared native
region-key owner SHALL preserve the complete eight-slot probability product
key, original instance and activation, authenticated `clock_place` identities,
joint fraction ranks and canonical corner order. Existing reset-position and
ordinary timed keys retain their existing encodings and admission rules.

The shared typed monitor owner SHALL admit exactly these alternatives:

| Stage | Monitor |
| --- | --- |
| Ready | `["delay-long-run","region-ready",b]` |
| Free | `["delay-long-run","region-free",b,K_ready]` |
| Given | `["delay-long-run","region-given",b,K_ready,G]` |
| Fire | `["delay-long-run","region-fire",b,K_ready,G,T]` |
| Wait | `["delay-long-run","region-wait",b,K_fire]` |
| Tied | `["delay-long-run","region-tied",b,K_fire,R_remaining]` |
| Operation | `["delay-long-run","region-operation",b,K_physical_pre,S]` |

Here `b` is the held actual-position predicate bit; while waiting for activation
it is the false inactive sentinel. Each `K` is the existing unpadded URL-safe
base64 encoding of a complete canonical key, not a raw post-state action body.
`S` is the existing canonical Schedule triple. `G` is Schedule-sorted pairs of
Schedule and nonnegative LCD-scaled integer delay; `T` and `R_remaining` are
nonempty, distinct, Schedule-sorted lists. The Fire reference retains the
original tie set and conditioned given vector through every subsequent tied
step. Operation retains the physical pre-state and existing current-draw
pending form. None of these accounting stages creates a predicate position.

### General automatic Given draw

At a Ready/running source with at least one eligible Given racer, the single
automatic public-vector choice SHALL use `Identity(S)`, where S is the first
complete canonical Schedule in the shared owner order among the eligible
conditioned Given racers. Every positive complete Given vector is an outcome
of this one choice, with its original joint probability. The choice does not
select a vector, fire S, read P or create an actual position. It SHALL NOT be
represented as a post-state choice to the current Ready key.

After that public draw, each `PostState(Fire)` choice identifies one complete
strict lawful cell for all free proposals and the complete original tied law,
with that exact Given vector retained. The scheduler may inspect this current
public vector; it may not select a future argument draw or post-state to obtain
a different law. With no eligible Given racer the original all-free/qualified
idle relation remains applicable.

### General free-source idle transitions

The General Every/free source graph SHALL distinguish starting an idle wait
plan from taking a positive physical delay. At a quiescent source with no
eligible Given race, use the following canonical transitions. `Ready` at tail
entry annotates the same last actual position; it does not reread P or create
an observation. The original instance and activation phase are unchanged.

| Source | Action | Target and effect |
| --- | --- | --- |
| Ready/running | EnterIdleTail | Ready/idle-ready; same physical frame and held P, no COMMIT, no observation |
| Ready/idle-ready | PostState | Free/idle-ready referring to that complete Ready key; add COMMIT0 once, no observation |
| Free/running | EnterIdleTail | Free/idle-delayed; preserve the original Ready reference, held P and existing COMMIT |
| Free in either idle mode | PostState | The legal immediate actual-region successor at the shared corner; retain the plan and set idle-delayed |
| Free in either idle mode | IdleDelay | The legal unit-corner primitive; retain the plan, charge its elapsed unit and set idle-delayed |
| Free/idle-delayed with COMMIT strictly positive | IdleObserve | Ready/idle-ready; remove COMMIT and read actual-position P at the advanced clocks |

An initial COMMIT0 cannot authorize IdleObserve. An idle tail takes no authored
operation. Running unit primitives use UnitDelay. EnterIdleTail and plan-start
PostState have no elapsed reward; neither is a positive-delay alias. No such
transition may interrupt an eligible or committed Given race. The held letter
is charged during delay and changes only at the actual observation edge.

The native claim-clock owner SHALL distinguish `COMMIT` from both deadline
and elapsed roles. It encodes `["commit",B,integer,fractionClass]` using
canonical decimal strings, cap `B+1`, and the last corner coordinate. `B` is
the least conditioned given delay, or zero for an all-free plan. It measures
elapsed time since the one plan commitment; source reconstruction establishes
its reset, evolution and removal. The shared codec checks shape and canonical
identity, without treating these fields as evidence of source-law validity.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-196-AC-1 | §15.1's product (ADR-024 §7.1 `NoFault`) is a DTMC whose undecided states hold the healthy model state at one position each, at most 1,001 of them, plus one accepting and one rejecting decided state. Every undecided state's outgoing probabilities sum to 1, and every path reaches a decided state within 1,001 positions. | Test (TC-631) |
| FR-196-AC-2 | §15.2's product for `P95` at `5 ms` carries the `duration` accumulator, which takes the values `0`, `1 ms`, `2 ms`, `3 ms`, `4 ms` and the saturated value `6 ms`; the activation flag is set from position 1. The edge for `attempt` with `d = 3 ms`, `outcome = Ok` carries `343/5000`. | Test (TC-631) |
| FR-196-AC-3 | §15.4's `Deliver` over every scheduler is an MDP with two actions at each live state, whose draws carry `9/10` and `1/10` (`send_a`) and `4/5` and `1/5` (`send_b`); under `Even` it is a DTMC with FR-187-AC-2's probabilities. | Test (TC-631) |
| FR-196-AC-4 | FR-187-AC-3's `Health` variant with two post-states per draw builds, over every scheduler, an intermediate state per draw with two probability-1 actions, and the monitor does not advance on it; under a workload the build stops with `Unsupported(NotMarkov)`; the variant with no post-state stops with `Unsupported(NotMarkov)` under both. Two builds of one request are equal. | Test (TC-631) |
| FR-196-AC-5 | Over a `Coin` model (object `c` with `v: Int[0, 1]`, initially 0, in a population `coins` bounded to 1; operation `drop(b: Int[0, 1])` with `random Coin::drop(b) ~ { 0: 1, 1: 1 };` and postcondition `count(o in M::coins where true) = b`, so that `drop` with `b = 0` deletes the coin and with `b = 1` keeps it; workload `Even` with weight `drop` 1) and the claim `probability >= 0.5 [ always[0,3] holds(c.v = 0) ]` over `(c: M::Coin)` under `Even`, evidence `exact`, the build stops at the product state reached by `drop` with `b = 0` at position 1, where `c.v` is undefined with cause `absent-key`, and returns a refutation whose evidence is the `Undefined` path `drop` with `b = 0`, probability `1/2`, with `UndefinedEvaluation{where: 1, cause: absent-key}`. | Test (TC-641) |
| FR-196-AC-6 | Every worked vector produces the specified canonical component and full P octets; changing any present component changes identity where specified, and reversing discovery order changes none. Certificate values, ranks, policy, bias and rejection retain the same complete representation. | Test |
| FR-196-AC-7 | Steps/reward above-bound values normalize uniquely while equality, unactivation, active zero, completion and censoring remain distinct; both exact weighted sums remain distinct for pairs (1,2)/(2,4) and their subsequent ratios are 2/3 and 3/5. | Test |
| FR-196-AC-8 | Pending identity retains the actual operation node, receiver, non-random arguments and drawn vector in declared order; the empty drawn vector differs from None, and no monitor/accumulator advance occurs at the intermediate. | Test |
| FR-196-AC-9 | Every listed admission negative refuses before certificate membership; exact-only forms retain actual None, timed model keys retain all digital clocks and deadline facts, and a budget stop produces no default/truncated product key. | Test |
| FR-196-AC-10 | Over a population with two live objects, a claim `over` the object type builds a product with two initial states per subject initial state, one per binding; the same model state and the same monitor state under the two bindings are two product states, and their keys differ in `binding`. | Test (TC-631) |
| FR-196-AC-11 | A `steps from holds(A) until holds(B) within 3` measure whose `A` never holds ends every path at control `Measure{remaining: 0, phase: Unactivated}` with accumulator `Steps{activated: false, amount: 0}`, decided and not expanded. A `steps` measure activated at a terminal model state counts each stutter step up to its horizon. A fraction reads its predicate at the position the step leaves. | Test (TC-631) |
| FR-196-AC-12 | Over every scheduler, a draw with several post-states followed by an accumulating step adds the draw's reward to the accumulator once, at the resolution; each resolution edge carries every reward at 0 and the draw edge carries the draw's. An `Undefined` path through such a draw names the complete product key of the post-state taken (`resolved`) and replays to one model state; every other step has `resolved: None`. An `Undefined` path over a claim `over` two objects carries the initial-state index and the binding of the undefined read, and its `key` is the complete pre-read product key at the undefined read (AC-13). A path to an instance that is undefined at an initial state has no step and position 0. | Test (TC-631, TC-641) |
| FR-196-AC-13 | At every undefined read, `UndefinedPath.key` is the complete pre-read product key at that read: it retains the model state reached and the real control before evaluating the position's letter, and does not advance that control on the undefined result. For an undefined read at position 0, the key uses the initial model state and the claim-initialized non-null formula, measure or fraction control (or null control for an unbounded form); for a first undefined read after a step, it uses the reached post-state and the control carried from the preceding defined position. A resolved multi-post-state draw names the selected post-state with no pending draw. | Test (TC-641) |
| FR-196-AC-14 | A mixed given/free workload race whose given identity `A` has the conditioned support 9 and 10 digital units and whose free identity `B` has the window `[1, 2]` offers four `FreeDelays` actions on a digital product and nine on the region route (`B` one of 1, (1, 2), 2 in each of two rows; the four whole-delay actions are among them); each canonical body lists the row given `[9]` before the row given `[10]` (numeric order, although `"10"` precedes `"9"` as bytes), and its `given` names `A` only and its `free` `B` only. A body in byte order, with a row missing or repeated, with `free` empty or naming `A`, or with `B` delay 3 refuses. The state's ProductKey carries `pending: null` (no given-draw member), and two rows reaching one post-key with one elapsed amount are one merged edge whose probability is their sum. | Test (TC-631) |
| FR-196-AC-15 | Over FR-875's `Link` claim `E` under `Even`, with a start snapshot holding `m` undelivered and `n` delivered, the product has one initial key with `instance` `m` and `activation` `"active"` and one with `instance` `n` and `activation` `"waiting"`; every key reachable from `n`'s is waiting, so `n` holds vacuously with no value computed; `m`'s numerator is `391/400` and its denominator 1, so its value `391/400` equals the `on origin` claim's. Keys of `m` and `n` at one model state are distinct octets, and a key with the six members of an `on origin` claim is refused. | Test (TC-3060) |
| FR-196-AC-16 | Over FSpec FR-407-AC-18's model with a further action `stay` at `s0` that loops at `s0` without activating, the reset process sends the state after `a` from which `g` is unreachable back to `s0` and gives the end component `{s0}` under `stay` a reset action; the conditioned minimum is `1/2` and the maximum 1, never 0 by a scheduler that stays forever, and over the model without `stay`, under the workload choosing `a` and `b` with `1/2` each, the value is `3/5`. | Test (TC-3060) |
| FR-196-AC-17 | Under `filament.temporal.event-position.false-extension/v1`, EN-5 builds the bounded formula product with its FR-338 monitor for the reachability/v1 subset FR-201 admits: `eventually[0,2] holds(P)` over FR-201-AC-13's horizon-2 model settles with its exact value `3/4`, and `always[0,1] holds(P)` over FR-201-AC-16's model has minimum `1/4` and maximum `3/4`, accepted at those bounds. Each product reads a formula position once at its model state and applies the event-position false-extension closure at terminal model states; EN-5 does not substitute the timed-deadline monitor or refuse these admitted forms as `unsupported` or `not-yet-implemented`. | Test |
| FR-196-AC-18 | For a conditional reading whose reset process is built from a model with more than one canonical initial root, every product key in that reset process has the ninth `root` member equal to that root's zero-based index in FR-101 canonical initial-root order, including states reached after convergence and reset edges. For a single-root model, and for any model without a reset process, the key is exactly the existing eight-member canonical array with its existing RFC 8785 bytes. | Test |
| FR-196-AC-19 | Over `Retx` of FR-204-AC-1, for `always[0 ms, 4 ms] eventually[2 ms, 2 ms] holds(m.delivered)` on the region route, the behaviour whose first attempt at 1 ms is delivered reaches a quiescent running state `q` whose residual is `["and",["always","0","1","0"],["eventually","1","0","0"],["eventually","1","1","0"]]`. The product has no `"idle-ready"` or `"idle-delayed"` state; `q`'s idle-tail alternative is one move to the decided state with `q`'s key and `tail` `"idle-entry"`. Its tail value is `0` for the minimum, decided at layer `L_0` (a delay past 2 ms with no stutter rejects), and `1` for the maximum, decided at layer `L_5` (stutters at 2, 3, 4, 5 and 6 ms; no tail with fewer stutters accepts). EN-5 and FR-921's checker give these values for that key in the minimum's and the maximum's documents, and the overall values remain FR-204-AC-21's minimum `0` and maximum `99/100`. A document with that row's value changed is rejected `InequalityFails` at that key. For the maximum's item (`probability <= 0.99`), let `N` be the run's count of item 6 recorded by an instrumented run with the default limits; with `exact_prob.max_states` set to `N - 1` the item stops `Incomplete(LimitReached{MaxStates, N - 1, exact_prob.max_states})` with no truth value and no certificate, and with `N` it settles `proved` as FR-204-AC-21 states; the producer and the checker record the same `N`. Stop (c) is not exercised (see the rule's unproved list). | Test |
| FR-196-AC-20 | Over a timed probabilistic subject where `go` fires at `y >= 5 ms`, `copy` writes `self.ts = pre(self.us)` and `work` is guarded by `forall(e in self.ts: e.x >= 5 ms)` (or `e.x > 4 ms`), the clock cap follows the carried clock to the constant 5: `probability >= 0.5 [ eventually[0 ms, 10 ms] holds(c.late) ]` under every scheduler settles with the value 1 and its certificate is accepted, and `probability <= 0.5` is refuted, over the digital product (closed guard) and the region product (strict guard). | Test |
| FR-196-AC-21 | Over the `Cell` model whose `inc` precondition `undefined_remainder(1 - self.v) >= 0` (`6 mod x`) has no value at the reachable state `v = 1`, a claim decided before that state is expanded, `probability >= 0.99 [ eventually holds(c.v = 0) ]` under every scheduler or under a workload, is never `Proved` (ADR-018 UE-6, ADR-028 XV-8): the build expands a state of decided control once, adds no edge or successor, and the undefined contract conjunction ends the build with an `Undefined` path whose read is the `pre` clause, and the item settles `Refuted` with `UndefinedEvaluation{where: (position, the clause, the guarded transition), cause}` whose replay re-expands the last state and reproduces the same clause and cause. A conjunction that was refused, not undefined, settles `UndecidedSuccessor` where the build expands that state, which a workload does past decided control; every scheduler never expands a decided state and ignores a refused conjunction beyond it. A bounded event reads the positions below its horizon, so `eventually[0,2] holds(c.v = 0)` decided at position 0 still refutes at position 1. A claim whose form reads only positions before the state, `always[0,0] holds(c.v >= 0)`, stays `Proved`, and `always[0,0] holds(undefined_remainder(c.v) >= 0)` is `Refuted` at position 0. A bounded measure or fraction keeps `UndecidedSuccessor` until its undefined replay reads a contract site. | Test |
| FR-196-AC-22 | For a plain deadline claim on the region route, the value of the tail-entry state of a quiescent state is the table's: for each of `eventually[0, D] B`, `until[0, D](A, B)` and `always[0, D] B`, each of maximum and minimum, each of the deadline clock at most `D` and above `D`, and `B` true and false at `q`, the value equals the table's entry (24 hand rows), and no `"idle-ready"` or `"idle-delayed"` state is built. | Test (TC-631) |
| FR-196-AC-23 | The two-phase cycle of FR-204-AC-41 expands every operation as R/B/D/R; only R reads P, R/B carries the total elapsed numerator/denominator, and singleton draws still have a D key. Its exact extrema remain 1/2 and 3/4 when legal free waits are subdivided without adding an operation. | Test |
| FR-196-AC-24 | A draw with two feasible complete post states creates both D-to-R choices; omitting an unselected post state changes the rebuilt key/edge coverage and is rejected by FR-921. A true-P flow-to-lock has payoff 0 while a true-P terminal idle root has payoff 1. | Test |
| FR-196-AC-25 | Keys that differ in source root, complete scheduled identity, interval endpoint approach or current draw remain distinct; a D with no current draw, a B with a pending draw, or a supplied L that the dense lock classifier cannot reach is rejected as malformed. | Test |
| FR-196-AC-26 | The observed reset-position two-phase product retains every actual operation, current draw and post choice while its R/B/D/L region keys contain exactly the canonical retained x field and no unread y or unrelated fully reset z. Its existing shared region/corner encoder and original source identity are preserved. | Test |
| FR-196-AC-27 | In the reset two-phase ratio fixture with an initially empty Timer sequence, an unreachable operation assigning a fresh Timer clock 4500 us contributes 9/2 ms to the static constants. The canonical LCD is 2 although all guards, invariants and direct resets use whole milliseconds; the exact upper ratio remains 3/4 with independently accepted evidence. | Test |
| FR-196-AC-28 | All seven General controls round trip through the shared typed owner, preserving original activation, complete key references, Schedule identities and conditioned delay/tie order. Wrong arity, role, noncanonical delay, duplicate or unordered schedule, foreign clock identity shape and invalid joint fraction/corner order reject; existing ordinary and reset-position key bytes are unchanged. | Test |
| FR-196-AC-29 | The General planner first rejects an empty strict whole-law DBM cell, then takes closure using the existing matrix owner and retains the original immutable Fire label. The impossible simultaneous guard from 0<x<y<1 never becomes feasible by relaxing first. A free proposal strictly below Given1 may close at 1 while retaining the original free-only tie law. Cell reconstruction charges the caller's existing work/storage/scalar budget and cancellation before allocation or numerical admission. | Test |
| FR-196-AC-30 | On a quiescent Every/free source, every running Free row retains its original idle continuation without resetting COMMIT or rereading P. Tail entry and plan start are zero-time non-observations; an initial COMMIT0 cannot observe, while a legal positive wait permits IdleObserve and samples advanced clock-P. A clock-reading no-op preserves physical clocks/data but can replace the held letter. Unit and region accounting edges preserve the held letter and are never observations. Producer and checker reconstruct the same canonical idle-stage relation independently. | Test |
| FR-196-AC-31 | A Ready source with multiple conditioned Given racers has exactly one automatic Identity choice, named by the first complete canonical Schedule, and every positive complete Given vector is an outcome of that choice with its exact joint mass. Reordering the same eligible Schedule identities before canonical sorting preserves its bytes. The representative is not fired or observed on the draw, and no policy may select a Given vector through a PostState-to-Ready alias. The following scheduler cell preserves the whole current vector and complete original tied law. | Test |
| FR-196-AC-32 | A finite delay-weighted window preserves the predicate of the last actual position across private delay moves and adds each legal duration clipped to the remaining horizon to its exact total and, when that predicate holds, true sum. Send at 2 ms followed by reply at 12 ms has sums 3 and 5 ms for the phase-1 window `[0,5 ms]`; splitting the waiting intervals adds no observation or weight twice. A post at the endpoint adds zero duration. Scale-2 sums 3 and 5 ticks encode physical durations 3/2 and 5/2 in the authenticated time unit. Existing reward-array accumulators retain their bytes. | Test |
| FR-196-AC-33 | The region product of an expected elapsed time over a target that reads no clock, of an elapsed quantile and of a labelled formula builds no key whose tail is `"idle-entry"`, `"idle-ready"` or `"idle-delayed"` and no tail-entry key. | Test |
| FR-196-AC-34 | Under the state ceiling, the two pending draws in the fixture share one model row and monitor but retain distinct draw values and distinct pending product positions. | Test |
| FR-196-AC-35 | Each admitted pending position retains its existing root-post edge with exact mass; the omitted next post occurrence remains represented once in the lower completion graph. Existing exact draw masses and pending identities are preserved. | Test |
| FR-196-AC-36 | A bounded event whose guard finding is first encountered beyond an already decided control is still reported by the minimum-position sweep before product admission can hide it. An ordinary request returns the existing semantic result without evidence checking; a request that explicitly opts into evidence checking returns the same mathematical status and independently checks its selected evidence. | Test |
| FR-196-AC-37 | Zero-post and multiple-post events, repeated ordered occurrences to an admitted target, first-predecessor preservation on a hit at capacity, and denial of a novel post before any physical row custody or partial product publication are preserved across the shared producer boundary. | Test (pending shared-producer cutover) |

## Dependencies

- ADR-028 SP-2, PR-1 to PR-6, SCH-2; ADR-018 SM-3, SM-6, EN-1.
- [FR-126](FR-126-check-a-temporal-clause-over-every-behaviour-of-a-model.md)
  (product, monitors, edge retention),
  [FR-187](FR-187-give-model-transitions-step-probabilities-and-rewards.md),
  [FR-195](FR-195-check-exact-only-forms-and-route-exact-evidence.md).

## References

- FSpec half, which owns the probabilistic product's semantics: FSpec
  FR-406 and FR-411 (Linear STD-137).
- Owning ticket: Linear QSL-371.
