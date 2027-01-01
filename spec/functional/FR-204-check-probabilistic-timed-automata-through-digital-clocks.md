---
id: FR-204
title: "Check probabilistic timed automata through digital clocks"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-023
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-028
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-196
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-197
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-198
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-201
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-202
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-875
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-195
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-038
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-416
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-421
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-407
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-920
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-199
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-921
    type: references
---
# FR-204: Check probabilistic timed automata through digital clocks

## Description

EN-5 SHALL decide a probabilistic claim with exact evidence over a timed
subject, by exploring its digital MDP (ADR-028 TA-1 to TA-7) where Admission
admits the claim on digital clocks and its region MDP otherwise. The digital
MDP has integer clocks after scaling every constant,
unit delay moves, and discrete moves as the timed step with integer clocks.
The claim's scheduler SHALL resolve each delay (RU-6): over every scheduler
the scheduler chooses delays and identities; under a workload, the workload
resolves the identity and every delay a `discrete` delay distribution
gives, so the subject is a DTMC over digital timed states; a delay no
distribution gives stays the scheduler's choice and is decided by its
minimum and maximum. Which claims the digital MDP decides, and the strict
constraints, other bounded-window forms, delay distributions over every
scheduler, zero-delay cycles and time-locks, are stated under Admission; only
continuous delay
distributions, whose probabilities exact evidence cannot state, go to the
statistical engine.

## Use case

A protocol designer checks that a retransmitting sender delivers within
4 ms with probability at least 0.99 against any choice of send times inside
the timing constraints. EN-5 explores the digital MDP, finds the minimum
exactly `99/100`, and proves the claim at equality. With the send delay
declared as `discrete {1 ms: 1, 2 ms: 1}` under a workload, it computes the
exact probability of the resulting chain instead.

## Inputs

- FR-196's request over a timed subject (ADR-026 TS-1), with its clocks,
  guards, time invariants, urgency, and any `delay` declarations.

## Outputs

FR-196's `ProbProduct` over digital timed states, whose `ProductKey` adds an
integer value per clock and, for a deadline event, the deadline clock, plus
FR-196's complete tail control. Each edge has the mandatory closed
ProductAction choice. Delay/tail observation operation projections remain
`action: None`; this projection cannot identify the policy choice. Delay
choices carry one digital unit of elapsed time; IdleObserve carries zero. The results of
FR-197 and FR-198 over it, or over the region MDP for strict constraints
and for the bounded-window forms Admission sends there;
and, for exact evidence over a continuous delay distribution only, FR-203's
unsupported cause `DelayDistribution{operation}`.

## Behavior

### Admission

- Every claim over a timed subject whose delays are deterministic or given by
  `discrete` distributions SHALL be decided with exact evidence; no form,
  constraint or scheduler of that class settles `unsupported`. The digital MDP
  below decides it when FSpec FR-421 "Closed and strict conditions" admits it
  on digital clocks, and the region MDP otherwise.
- **Route.** The route of an exact probabilistic timed claim SHALL be the one
  FSpec FR-421 "Closed and strict conditions" gives, recorded with its
  justification in ADR-038's route admission table. It depends on the
  subject's closedness and delay class (every delay given, or none given), on
  whether a time-lock is reachable where no delay is given, on whether the claim
  states a fairness set (none is admitted to the digital MDP), on the claim form,
  and on the position the claim is read from. The digital MDP SHALL decide no
  claim that rule does not admit; every other claim SHALL be decided over the
  region MDP (FR-922), closed or not. The region MDP is symbolic, advancing by
  region time successor (ADR-038 RL-3); while EN-5 cannot build the one a claim
  needs, the item settles a typed `Incomplete`, never a digital value and never
  `unsupported`. A subject with some delays given and others not is not
  admitted to the digital MDP: its post-draw race is the one stated below, the
  integer-unit rows below are no basis for a verdict, and the item is decided
  over the region MDP, whose rows are class rows ("Class rows"); AC-6 to AC-12
  use the region route (ADR-038), and their stated values are the values over
  every dense delay. A
  workload-resolved `MeanTime` lower bound whose value is delay-independent
  `+infinity` may settle `proved` only when its timed-product certificate
  independently re-derives that infinity (FR-921). Numerical delay independence
  SHALL NOT admit a mixed subject to the digital route: a mixed infinity
  requires an independently checked region construction or stops typed
  `Incomplete` while that route is unavailable. This includes a free-delay
  window that closes before firing (`ClosesBeforeFiring`) and multiple enabled
  free delays (`ManyFreeEnabled`) only when the target is unreachable under
  every scheduler-chosen free delay. A finite workload value over a mixed
  subject that depends on the selected free delay requires a region process
  with an independently established expected-time abstraction; while that
  process is not built it
  SHALL stop typed `Incomplete`, not `unsupported`. FR-203-AC-17's
  non-stochastic refusal is scoped to a digital timed state and does not
  admit a mixed subject to the digital route.
- **Class rows.** On the region route a `FreeDelays` row assigns each free
  identity a *class delta* `{steps, rank}` in place of an integer tick. The
  race has its own timer `w`, reset at the state, whose constants are the
  support points of the given identities; the region chain is over the model
  clocks and `w`, and the region unit is the plain LCD of the clock constants
  and the supports, so every given draw is a region boundary and a class lies
  wholly before or wholly after each of them (ADR-038 Argument M). `steps` is
  the number of region time successors (FR-922) applied to the state's region
  to reach the region the identity's clock occupies after its delay: 0 is a
  zero delay, and the successors alternate integer-point and open regions,
  passing every integer crossing, every support point and every live clock's
  nonzero fraction. `rank` orders identities of one row whose `steps` are
  equal: equal `steps` and equal `rank` is an exact tie, equal `steps` and
  different `rank` a strict order inside one region, and `rank` is 0 in an
  integer-point region. Identities in different `steps` are ordered by
  `steps` alone: a loser leaves no trace, so a row's joint class is one
  `steps` per free identity and the rank among those of equal `steps` (this
  is the one definition of joint class; ADR-038 Argument M gives the reason).
  In a saturated region no clock has a fraction, and the `rank` of the
  identities placed there is their weak order (before, equal, after): `k`
  identities in one saturated region have as many classes as there are weak
  orders of `k` items (1, 3 and 13 for `k` = 1, 2 and 3), the equal order
  being the exact tie of AC-35. The same rule holds in any open region, where
  `rank` is the order of the fractions.
  The delay set of one free identity is the chain of successors from the
  state's region until its window closes or the region saturates; the region's
  corner vertices are used only to apply the chosen class's post-state, never
  to name a class. Every class is a row: no class is pruned by dominance. An
  exact tie is a tie decision state ("Ties under every scheduler"); under a
  workload no tie member is carried and the weights decide. The built size is
  `s · c^k` row choices (support size `s`, class count `c`, `k` free
  identities); the integer-tick rows are the classes with whole delays, and
  in the criteria below a witness row's "`B` delay `d`" (a whole number)
  names the integer-tick class of `d`. The witness row names, among the
  classes of a row that attain the optimum, in this order: the exit class of a
  maximal end component (AC-12), then the least attaining integer-tick class,
  then the least attaining class. Wire: a digital document carries a free
  entry as a bare integer and refuses a class object as `Malformed`; a region
  document carries it as a class object and refuses a bare integer as
  `Malformed` (FR-196, FR-921).
- **Pending target times.** For some admitted forms the number of pending
  target times the claim's monitor keeps can grow without bound on the region
  MDP (an interval operator nested under another, read at arbitrarily many
  positions of its window). While EN-5 cannot decide such a case within the
  request's limits, the run stops with FR-203's
  `Incomplete(LimitReached{limit, value, setting})` naming the limit it
  reached, as any exact run does, and settles neither `unsupported` nor a
  verdict it has not decided. That stop is what the product may do while it
  cannot decide a case; it is not a replacement for any criterion, and every
  exact value a criterion states (AC-21 and AC-26 here, FR-498-AC-8) stands.
- **Strict constraints.** When a guard, a time invariant or a timed interval
  of the claim is strict, EN-5 SHALL decide the claim over the region MDP
  instead of the digital MDP: each clock keeps its integer part, capped as in
  the digital MDP, together with whether its fractional part is zero and the
  order of the clocks' fractional parts. A clock above its largest compared
  constant is saturated and has no fractional part in the key: the order of
  fractions matters only among clocks at most their constants. Region MDPs give exact minimum and
  maximum probabilities and expected times for these forms, which digital
  clocks do not once a constraint is strict, so the strict case keeps an
  exact verdict. Its certificate keys each value by region in place of
  digital clock values.
- **Form shapes.** Every bounded-window formula FR-186 admits under the timed
  profile SHALL be decided. `always[0, D] holds(P)` SHALL be decided as the
  complement of `eventually[0, D] holds(not P)`, a minimum becoming a
  maximum and the reverse. Every other bounded-window formula, a punctual
  interval and an interval operator nested under another included, SHALL be
  decided over the product of the region MDP with the claim's monitor. The
  monitor SHALL give the formula's FSpec FR-416 "Pointwise meaning" value on
  every behaviour of the product and SHALL keep whatever pending target times
  that value needs (FSpec FR-421 "Admitted forms"); its product-key member is
  FR-196's `["window",residual]`.
- **Time-window measures.** A `steps` or `accumulate` measure within a time
  horizon `h` and a `fraction` over `[0, h]` `weighted by R`, each read
  `on origin` (FSpec FR-421 "Time-window measures"), SHALL be decided over the
  digital MDP with one more clock, the window clock, and the measure's
  monitor. The window clock is 0 at position 0, advances with every delay
  move while the measure is undecided, is reset by no step, is capped at
  `h + 1` in scaled units and is frozen once the measure is decided; a discrete post-state reached while it
  is at most `h` is a position of the window, and a delay move reads no
  position. The monitor gives the measure's FSpec FR-407 value on every
  behaviour of the product; its rules and key members are FR-920's. A state
  that "Zero-delay cycles" or "Time-locks" makes a time-lock is terminal and
  is read as FSpec FR-416 "How claims read a time-lock" and FSpec FR-407
  "Fraction" state: a `steps` or `accumulate` measure active there is
  censored and one not yet activated is not activated; a fraction counts 0
  when the time-lock comes before its window completes and keeps its value
  otherwise, a time-lock at a window clock equal to `h` coming when the
  window completes (FSpec FR-407-AC-27). A weighted fraction whose sums grow
  on a zero-delay cycle of positive reward has no finite product, and the run
  stops `incomplete` at the request's `max_states`. A zero-delay cycle with an
  exit is decided as any chain is: every state reaches a terminal state with
  probability 1, and an event over such a product is refuted by its
  `time-window-measure` document, whose initial value is past the bound
  (FSpec FR-413 "Subsystem certificate"), its path set having no finite
  price. These forms are decided on the digital product under a workload with
  every delay given (AC-27, AC-28, AC-36) and under every scheduler on that
  product, which "Route" gives a claim with no fairness set over a subject whose
  delays are all given or all free (AC-30 to AC-34, AC-39), whose race and tie
  rules "The every-scheduler race" and "Ties under every scheduler" state. Under every scheduler the
  value is the minimum for `>=` and the maximum for `<=`, each zero-delay end
  component valued at its best exit ("Zero-delay cycles"), and a refutation
  carries the witness scheduler's choice at each state it reaches: an event
  over a product with no cycle by a path set, a mean and an event over a
  product with a cycle by its `time-window-measure` document, which FR-921's
  checker values on the chain that witness induces. The same forms under a
  workload with free delays on digital clocks are decided on the same product: a workload
  names the identity and the scheduler the free delay, so the product is an MDP
  whose choices are the free delays, the value is the minimum for `>=` and the
  maximum for `<=` (the workload extremum), and the refutation and the
  proof are checked as under every scheduler (AC-54). **Pending QSL-3683:**
  the same forms on the region route where it is built (the route of a strict
  clock constraint) settle `unsupported` with the diagnostic
  `unsupported_construct`/`not-yet-implemented` and no cause (FR-203-AC-22),
  as FSpec FR-421 "Time-window measures" states (AC-37). That stop is a known gap against Admission's first bullet, not a result it
  admits, and it replaces no criterion. A complete weighted window of total
  weight 0 has no value (FSpec FR-407-AC-28): the fraction is `t/T` with
  `t = T = 0`, a division by zero, and a claim that reads it evaluates
  undefined at a state it reaches with positive probability (FSpec FR-411
  "Undefined evaluation"). The item SHALL settle `refuted` with cause
  `undefined-evaluation`, carrying an undefined path to that state whose site
  is the fraction's value (`FractionValue`, cause division by zero), as the
  untimed route settles it (AC-28). A window claim whose region process is
  not built (one with a fairness set, one over a subject mixing given and free
  delays, or one over a free subject with a reachable time-lock and no strict
  clock constraint) does not reach that stop: it settles `incomplete`, route
  unavailable, as "Route" states (AC-37).
- **Delay-weighted finite windows.** The Given digital admission row for a
  finite elapsed-window fraction `weighted by delay` SHALL be decided with
  the window clock and exact duration sums of
  [FR-920](FR-920-emit-a-timed-product-probability-certificate.md). It is not
  a reward-weighted or position-count fraction. On origin, the original
  scheduler, all Given draws and ties, original initial roots, time unit and
  scale remain those of the admitted subject. Both sides use actual physical
  durations clipped to the horizon, including the remaining duration of a
  legal quiescent suffix, and preserve the existing time-lock and zero-weight
  readings. This delivery does not narrow the full admission obligations for
  later activation, clock predicates, free delays, fairness or long-run forms.
- **Per-instance bounded `steps`.** FR-875-AC-11's exact timed `on each`
  bounded `steps` comparison SHALL use the same digital timed product route
  and the same bounded-measure monitor as the corresponding `on origin`
  comparison, built separately for each admitted instance. It SHALL emit
  replayable `Paths` evidence for an exact refutation. This extension does
  not select or authorize the region route or a free-delay route, and
  authorizes no timed `on each` formula or measure other than the time-window
  measures of FR-204-AC-57 (a weighted fraction, `steps` or `accumulate` over a
  time horizon), which are read per instance on the digital timed product
  under a resolved workload and settled and checked through per-instance
  window documents; FR-875-AC-8 governs every other profile boundary. A same-instant ordered tie remains one product edge, but its
  ordered fired identities advance the `steps` measure individually as
  specified by FR-196.
- **Positions.** Every form, deadline events included, SHALL read its
  predicates at positions only: the initial state, each discrete post-step
  and each TS-5 idle observation stutter (FR-196). A delay move is not a
  position (ADR-026 TS-3): it advances time, so a window it passes closes,
  but it reads no predicate, and a drawn race delay of several units reads
  no instant inside it. The time stamps of idle observation stutters after a
  quiescent state are the scheduler's choice (FSpec FR-416 "Idle tail"),
  so a minimum or maximum ranges over them as over every other choice.
- **Delay distributions over every scheduler.** Over every scheduler, a
  `discrete` delay distribution SHALL apply as it does under a workload: the
  race draws given delays with their probabilities, and the scheduler chooses
  identities and every free delay, so the subject is an MDP decided by its
  minimum and maximum.
- **Continuous delays.** A `uniform`, `uniform[a, b]` or `exponential` delay
  makes the subject a continuous-time stochastic process whose probabilities
  are in general not rational, so exact evidence cannot state them. Such an
  item SHALL be negotiated to the statistical engine (FR-189), which samples
  the continuous delays and settles `measured`. An item that requests exact
  evidence for it SHALL settle `unsupported` with
  `DelayDistribution{operation}` naming the first such operation and the
  locus of its `delay` declaration.
- **Zero-delay cycles.** A behaviour of a timed subject lets time diverge
  (FSpec FR-416), so no scheduler may stay forever in a cycle of zero-delay
  moves. EN-5 SHALL decide over the MDP with every end component that holds
  no delay move made transient: its states take the value of their best exit
  for the objective, and a scheduler's choice inside it is read as a choice
  of that exit. An end component with no exit is a time-lock, decided as
  below.
- **Time-locks.** A digital or region state from which time cannot advance
  and no discrete move is enabled (under a workload, a state where no
  identity races and delay is bounded) SHALL be terminal: its run ends there
  with FR-196's terminal stutter, time frozen, and the claim reads it as
  FSpec FR-416 "How claims read a time-lock" states. The verdict is exact.
  The digital MDP's own lack of a time-lock does not establish the dense
  subject's (FSpec FR-421).

### The digital MDP

The digital, region, and reset-position consumers SHALL use FR-196's shared
row-admission contract. Their typed position identity includes the complete
timed semantic remainder over the model-row identity: scaled clock values and
deadline control on the digital route; canonical zone, elapsed or race-clock
state, monitor control, reset/activation state, and any draw/post choice on the
region or reset-position route. Two positions with equal discrete model rows
but different timed remainders SHALL remain distinct unless the existing
route-specific coverage rule proves one covers the other. C2 identity and
publication do not replace DBM closure, zone inclusion, corner coverage,
divergence or refinement semantics. A candidate zone SHALL be checked using
the existing directional coverage relation before it is retained; coverage
need not be symmetric.

Each producer edge occurrence SHALL preserve its timed label, multiplicity and
order. The consumer SHALL admit a complete target position before constructing
or retaining its target representation, and shall retain a post row only
after that position is admitted. A hit reuses the admitted position and keeps
all requested incoming edge occurrences; a denied novel position retains no
post row or partial product state. Search ordering remains owned by this
consumer: temporal successor coverage, event time, and canonical tie rules
remain intact when a row is reused or a later-discovered event has an earlier
time.

- EN-5 SHALL scale every constant to an integer by the least common
  denominator of the model's and the claim's constants, and give each clock
  integer values capped at its largest compared constant plus one. On the
  region route the claim's constants are the time constants the claim
  compares with a clock (FR-922); an expected-time threshold is not one, so
  it adds no denominator to the region unit.
- A delay move SHALL add one unit to every clock below its cap; it SHALL be
  admissible when the state is not urgent and every applicable time
  invariant holds after it. A discrete move SHALL be ADR-026 TS-2's step with
  integer clocks. A unit delay that changes no member of the product key is
  no move: it reaches the state it leaves, whose future it does not change,
  and at a quiescent state waiting for ever is the idle tail (FSpec FR-416
  "Idle tail"), which EnterIdleDelay stands for.
- Over every scheduler, each digital timed state's actions SHALL be its
  admissible UnitDelay and enabled scheduled identities in running mode.
  A TS-5 quiescent running state additionally admits EnterIdleDelay on the
  digital route: a positive unit delay committing irreversibly to
  idle-delayed. On a region product it admits EnterIdleTail instead for a
  window or plain deadline monitor (FR-196 "Idle tail of a timed window
  monitor" and "Idle tail of a plain deadline monitor"), in addition to every
  other move, and builds no tail state at all for an idempotent monitor (FR-196
  "Idle tails of the idempotent region monitors"). A region product builds no
  idle-ready or idle-delayed state, except the General free-source product,
  whose idle states are its tail (FR-196 "General free-source idle
  transitions", FR-196-AC-30). In idle-ready
  or idle-delayed, IdleDelay applies the actual delay guards/invariants,
  advances one unit and yields idle-delayed. IdleObserve is enabled only in
  idle-delayed, advances no clock/time, emits the current clock-valued
  stutter letter and yields idle-ready. Idle mode has no operation/reset
  action. Distinct literal action bodies and exact source modes are FR-196;
  no fictitious ScheduledIdentity names these choices.
- Under a workload, each racing identity SHALL draw its `discrete` delay
  conditioned on its window. The smallest draw wins. For any minimum tie,
  SD-3 repeatedly selects a currently enabled remaining original due identity
  without replacement, using ADR-024 PM-2's shares and frozen original Ready
  counts. Positive shares suppress zero shares only within that enabled
  remaining due set. If it has no positive share, PM-2's zero-as-one
  fallback SHALL normalize `1/N_o` shares using those same original counts;
  a positive identity outside that set SHALL NOT suppress the fallback.
  Exhausting or disabling the last enabled positive due identity therefore
  exposes the fallback. Disabling and later re-enabling an unselected original
  due identity during the same continuing tie SHALL NOT recompute its original
  denominator; newly enabled identities outside the original due set do not
  enter this tie. Each race outcome SHALL be one product edge:
  it advances time once by the winning delay, applies the selected identities
  in order to the evolving model state at that same instant, and ends at the
  product key after the last still-enabled identity is applied. Its edge label
  retains the complete ordered sequence of identities that fired, its
  probability is the product of the conditioned draw mass and each ordered
  selection probability, and its rewards are the ordered firings' rewards.
  A rejection of a certificate for this outcome is located at the source
  product key and this complete edge label (not an intermediate same-instant
  state). Replay expands the label to one trace position for each fired
  identity, all at the same elapsed time, with each position's actual
  intermediate model state. A delay no distribution gives SHALL be an action of
  the scheduler. A state where no identity races and delay is bounded
  is a time-lock, decided by Admission's time-lock rule.
- Under a workload, a state whose racing identities all have given delays
  (`discrete` distributions) SHALL resolve as above, each race edge carrying
  `Identity(r)` with `r` the first racing identity in canonical order, and a
  `fired` sequence containing the actual ordered identities applied at the
  instant. When the winning identity disables every other tied identity, that
  sequence has one element.
- Under a workload, a state whose racing identities all have free delays
  SHALL offer the row-factored `FreeDelays` action (FR-196) with one empty
  given-delay row of probability 1. As in a mixed race, after the given-delay
  draw the scheduler chooses one delay in its window for every free identity.
  The least chosen delay wins. The workload weights SHALL order only identities
  tied at that minimum, without replacement under ADR-024 PM-2; they SHALL
  NOT assign probability to identities with different chosen delays. A workload
  with free delays is an MDP: `>=` bounds use the scheduler minimum and `<=`
  bounds use the scheduler maximum. These semantics apply on the digital and
  region routes.
- Under a workload, a state in which given-delay identities `G` and free-delay
  identities `F` race together SHALL NOT be refused. The given vectors `g` are
  the product of each given identity's `discrete` support conditioned on its
  window, in digital units, each with the product of the conditioned
  probabilities `P(g)`. The state SHALL offer the scheduler's choice of every
  free delay after the given delays are drawn (ADR-026 SD-3) as the MDP action
  `FreeDelays` (FR-196): one action per function `f` that maps each given
  vector `g` to an assignment `f(g)` of one delay in its window, in digital
  units, to every identity in `F`. One row of the action is one `g` with its
  `f(g)`; a row names every free racing identity, not one.
- The race of a row SHALL be ADR-026 SD-3's race over the delays `g` and
  `f(g)` together. The least delay `m` wins; the tied identities fire in the
  PM-2 ordered-without-replacement sequence, applying each still-enabled
  identity to the evolving state at the same instant. The action is one
  distribution of total probability 1, the sum over rows of `P(g)` times the
  row's ordered race outcome. Each outcome is one product edge labeled by its
  complete ordered firing sequence and ends at the product key after all
  still-enabled tied identities have fired.
- For a workload race with any free-delay identity, scheduler choices are
  represented by one `FreeDelays` action assigning delays to all free
  identities for each given-delay vector. A mixed race has one row per
  given-delay vector; an all-free race has one row for the empty vector.
  `WorkloadResolve{identity, delay}` SHALL NOT represent a workload race
  that includes free delays.
- For every objective EN-5 decides (finite-horizon backward induction, `Reach`,
  expected rewards), the one-step operator at a FreeDelays state is linear in
  the successor distribution, so for a successor value vector `V` and
  `Q(g, a) = Σ_o race(g, a)(o) · V(o)`, optimizing over functions factors by
  row: `opt_f Σ_g P(g) Q(g, f(g)) = Σ_g P(g) opt_a Q(g, a)`, because each
  term depends on its own row only and every `P(g) > 0`. This is the value of
  ADR-028 SCH-2's intermediate-state form, one decision state per drawn `g`.
  The action form therefore loses nothing, adds no ProductKey member, and is
  the representation; a randomized choice over functions induces the same
  per-row distributions as a randomized choice per row.
- The set of all functions is the semantic choice set; the product builds row
  choices only (FR-196), and EN-5 SHALL evaluate a FreeDelays state through
  the row-factored operator `Σ_g P(g) opt_a Q(g, a)`. Graph precomputations
  (Prob0, Prob1, end components) read an action's support as the union of its
  row choices' supports, so a state has an action that stays inside a set
  exactly when every row has a row choice that stays inside it.
- The witness entry at a FreeDelays state SHALL be the action FR-198's witness
  policy rules choose: for a maximum the MEC exit rule first, otherwise the
  attaining action with ties broken by FR-196's canonical transition order.
  Because an action attains exactly when every row attains its row optimum,
  and that order is numeric row by row, the least attaining action is the
  least attaining assignment of each row. Where a row's least attaining
  assignment stays inside an end component and another attaining assignment
  leaves it, the MEC exit rule takes the leaving one: with a free `B` that
  resets the clock and returns to `Idle` at delay 1 and races a given `A` at 2
  at delay 2, both attain the maximum's upper iterate, and the witness takes
  delay 2, the exit, so replay reaches the target.
- An every-scheduler run SHALL carry `Identity` where a workload run carries
  `FreeDelays`, because there the scheduler chooses the
  identity itself.
- **The every-scheduler race.** Over every scheduler, the identities with
  given delays that race at a running state SHALL draw their `discrete` delays
  conditioned on their windows, as under a workload, and the race SHALL be one
  choice of the scheduler, labeled `Identity(r)` with `r` the first racing
  identity in canonical order. Each drawn outcome is an edge of that choice
  with its exact probability. An outcome whose least delay one identity alone
  draws advances time once by that delay and applies that identity; the draw
  decides the winner, and the scheduler chooses nothing in it.
- **Ties under every scheduler.** A drawn outcome whose least delay two or
  more identities draw SHALL advance time once by that delay and end at a
  **tie decision state**, the delayed state with FR-920's `pending` member
  naming the tied identities. At a tie decision state each choice of the
  scheduler applies one still-enabled tied identity alone, with its own draw
  and its own reward, at that instant, and its post-state is a position; the
  state it reaches is again a tie decision state over the tied identities not
  yet applied that are still enabled there, or, when none is, a running state
  at which every identity draws afresh. The scheduler thus picks every tied
  identity, in every order and each pick after the outcome of the one before
  (FSpec FR-421 "Delays"); the workload rule above, one edge for the whole
  ordered sequence, does not apply.

### Evidence

- A witness scheduler SHALL name FR-202's closed ProductAction choices
  for every digital evidence/continuation state: actual enabled identity or
  residual PostState, FreeDelays, UnitDelay, EnterIdleDelay, IdleDelay or IdleObserve
  according to the source mode. Under a workload it resolves only actual
  `FreeDelays` and observation choices; fixed race weights/distributions remain
  unchanged. A timed path names the same choice, exact elapsed amount and
  complete post-key; a race edge of a mixed given and free state names
  its `FreeDelays` action, and the witness scheduler's entry at that state is
  that action, one row per given vector. Neither action None nor a local node/index chooses an
  observation. Randomized exact-rational entries are allowed for derived
  TS-5 even without an authored fairness declaration.
- A timed witness path SHALL carry ADR-026 CT-1 delays and replay by CT-3
  through FR-202; replay SHALL check that its last timed state has no
  admissible discrete step before the event's time horizon passes.
- FR-921's checker SHALL NOT accept a timed probabilistic path witness of a
  bounded-window formula or an elapsed measure on its post-keys alone. For
  each path it SHALL run the subject's timed system from the initial state by
  each step's stated delay and then the step's operations, and each state
  reached SHALL hold the step's complete post-key: its discrete state, each
  clock's digital value or region, and the claim clock. A delay the system
  does not admit, or a run that does not hold a post-key, makes the witness
  not reproduced. A path witness of a time-window measure event ("Time-window
  measures") is not yet run this way: it is priced by its post-keys
  (Remaining work: QSL-3495).
- A step's choice SHALL bound what that run does at the step. A delay choice
  takes a positive delay and no operation; an idle observation, an idle-tail
  entry and a terminal stutter take zero delay and no operation; an identity
  with a free delay takes zero delay and its one recorded operation; a
  workload resolution takes zero delay and its one recorded operation. An edge
  of a given-delay race takes a delay the recorded identity drew; under a
  workload it may then take the other identities that drew that delay, each
  once. A free-delays row takes its least delay and only the identities that
  hold it, each once, and records none. The post-state, operation, transition
  and draw a step records SHALL be those of the run's first operation at the
  step, or the delayed state with no operation, transition or draw when none
  runs; no number of tied operations is refused for its size.
- A certificate SHALL be FR-920's `timed-product/v1` document, keyed by
  digital, region or boundary-region product states, and FR-921's checker
  SHALL rebuild the digital or region MDP itself (FR-922 to FR-924, FR-877). Optimization and evidence SHALL
  apply ADR-028 §13a/FR-198 infimum/supremum rules over almost-surely
  TS-5-admissible schedulers, including positive finite-wait components
  with admissible exits. Original continuation graphs, observation edges
  and actual authored fairness are checked separately from objective
  absorption. No unqualified deterministic-memoryless attainment, finite
  waiting bound or new fairness premise decides elapsed expectations.
- An `expected elapsed until holds(B)` claim with a `>=` bound whose exact
  minimum at the initial state is `+infinity` SHALL settle `proved` only
  after FR-921's checker rederives that infinity from the item's certificate
  (ADR-028 SP-5, SP-6, CE-5; FR-920: no timed proof is emitted
  `uncertified`). EN-5 SHALL retain FR-920's `timed-product/v1` document of an
  infinite expected time, and the accepted record is
  `Proved{basis: Exhaustive, certification: Certified}` carrying that
  document, with no infinite `ExactValue` and no fabricated finite exact
  value. A document the checker rejects settles `inconclusive`,
  `CertificateRejected{rule, at}`.
- Under a workload, a `>=` claim whose exact minimum at the initial state is
  delay-independent `+infinity` SHALL settle the same way, on FR-920's
  document of an infinite expected time with `optimization` `workload`.
  FR-921's checker rederives the infinity from its own workload graph; the
  producer's refusal or derivation is not shared with the checker. The
  `ClosesBeforeFiring` and `ManyFreeEnabled` shapes are admitted only when the
  target is unreachable under every scheduler-chosen free delay. A finite
  mixed value that changes with that delay requires the independently
  established region process above; an unbuilt process stops typed
  `Incomplete`. It SHALL NOT be
  replaced by the digital-state refusal of FR-203-AC-17.
- Under every scheduler, EN-5 treats scheduler-chosen free delays as MDP
  choices and computes the minimum and maximum. Either extremum is `+infinity`
  only when every scheduler choice in that extremum makes the target
  unreachable; such an infinity requires the same independent checker proof.
- While EN-5 has no checker for a finite expected elapsed time under a
  workload on a timed subject, or for a workload whose infinity the checker's
  graphs cannot rebuild, such an item SHALL settle `unsupported` with
  `unsupported_construct`/`not-yet-implemented`, as FR-203-AC-22 settles a
  claim form EN-5 cannot yet decide, whatever value the engine's solve would
  give; it never settles `proved`. The cases whose infinity is not rebuilt are
  those where some scheduler reaches the target almost surely and the claim
  takes the region route or FR-921 refuses the workload state. This is what
  the product does while a case is undecided, not a replacement for
  Admission's rule that the case is decided.

## Delay-weighted long-run reset-position route

Every admitted free-delay `long_run_fraction ... weighted by delay` remains
a required region-route claim. EN-5 SHALL decide the staged class R defined
here with [FR-196](FR-196-build-the-probabilistic-product.md)'s symbolic
reset-position projection and the independently checked timed long-run
document of
[FR-920](FR-920-emit-a-timed-product-probability-certificate.md).
This staged construction does not narrow the admitted language or scheduler
domain. When EN-5 can establish neither R nor its verified observed-reset reduction
and has no construction for the required general region process, the item SHALL stop with
`IncompleteCause::RouteUnavailableRegionMdp`, wire
`{"kind":"route-unavailable","reason":"region-mdp"}`, not a guessed value,
`Unsupported`, or a fabricated resource limit. The unrestricted exact route
remains required, including clock predicates, surviving ages/carries, slow
divergence, zero-time alternatives and authored fairness.

### Class R and complete premise scan

The producer SHALL establish all of the following independently of a selected
policy; the checker establishes them again with its own code:

- The original checked claim is read `on origin`. The producer SHALL leave an
  `on each` claim on its required general region route, including an
  always-true guard or a guard activated with probability below 1; while that
  route is unavailable it SHALL stop with `RouteUnavailableRegionMdp`.
  Neither source admission nor the admitted history domain is restricted by
  this staged boundary. The checker SHALL bind activation from the original
  checked claim independently before product construction or numerical
  checking; an origin-shaped document cannot change an `on each` reading.
- All initial live clocks are zero. Reachable complete nonclock states,
  identities, finite nonrandom arguments, draws and feasible posts are finite
  within the request limits; P reads only that nonclock state.
- The complete live clock places have distinct representable identities in
  FR-196's existing canonical clock-key contract. Multiple collection slots
  that collide as the same declaring-type/field/receiver tuple are not given
  invented field aliases or a private slot-path encoding. Such a subject
  remains admitted and requires the general region route; this representation
  premise does not remove collection clocks from the unrestricted requirement.
- Every completed reachable authored operation makes every NEXT live clock
  slot zero, including after collection carry/reorder, removal, new presence
  and post-invariant checking. The scan includes every operation declaration
  and actual identity/argument, including a query, empty-frame, no-op or an
  identity enabled only after waiting. An operation is not omitted because
  it leaves P or the nonclock state unchanged; pure expression evaluation is
  not a fabricated scheduled operation.
- From each nonterminal reset position, each actual operation's TOTAL legal
  delay is a finite union of bounded rational intervals in [tau,U], with
  exact uniform 0<tau<=U<infinity. Every clock condition affecting flow,
  enabledness, conditioning or post feasibility belongs to the checked
  atomic age-versus-rational-constant fragment. The plain LCD makes each
  interval endpoint an integer; no private scale or finer grid is used.
- The whole flow to each delay obeys every invariant and urgency condition.
  On each interval the complete positive conditional draw support and exact
  probabilities AND every feasible complete post alternative are constant.
  A singleton boundary with a different law is separate from its neighboring
  open interval. A positive draw with no post retains the existing NotMarkov
  intake result; it is not dropped or renormalized.
- There is no authored fairness set or nonterminal quiescent root with an
  optional idle tail. Terminal locks and operation-free flow-to-lock choices
  are independently retained at payoff 0. A terminal quiescent root is folded
  only after P is proved constant at all tail observations. An unproved or
  strict unreachable lock boundary is not fabricated as a terminal state.

The producer SHALL partition the synchronized age axis at every relevant
checked boundary, refine until the full law above is constant, and merge
adjacent cells only when the whole law and flow proof agree. It SHALL scan
all reachable roots and all authored operations, retaining either feasible
intervals or the independently established absence of a feasible action.
A zero-duration no-op fails R's positive-delay premise; a nonresetting query
fails the next-live-clock premise; a positive-time full-reset no-op remains
an actual operation. Failure to establish a premise does not invalidate the
checked model.

### Preserved histories and values

From a reset position until the next operation, a delay introduces no position
or fresh model draw. Conditional on the past, a source history scheduler's
private wait choices can therefore be marginalized into a distribution over
its next identity and TOTAL delay, followed by the original current draw and
its conditional post choice given that delay/draw. All original post choices
remain available. Conversely that macro scheduler performs the legal total
wait, current draw and current post choice without future information.
The whole-flow and constant-law premises preserve every finite observable
prefix probability. Numerator and denominator at actual operation prefixes
are unchanged: elapsed delay times the last actual-position truth and elapsed
delay, respectively. Thus both pathwise directional limits and their
expectations are preserved, without assuming convergence or stationary
source histories. Infinite bounded-time delay subdivision is not a new
admitted behavior. Every live admitted R continuation completes another
operation or reaches a classified terminal payoff; idle observations are not
subject to tau. The exact bound/sharpness proof is in
[ADR-038](../decisions/ADR-038-one-timed-run-layer-and-route-admission.md).

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-204-AC-1 | §15.5 `Deadline` over every scheduler: `x` takes the values 0 to 2 and the deadline clock 0 to 5; the minimum is `99/100` (send at `x = 2`) and the maximum `9999/10000` (send at `x = 1`); the item settles `proved`, `ExactValue{99/100}`. At threshold 0.995 it settles `refuted` with a path of two losses at 2 ms and 4 ms of probability `1/100`, whose replay checks that the next `send` needs `x >= 1`, after 4 ms. | Test (TC-639) |
| FR-204-AC-2 | §15.5 `MeanTime` settles `proved`, `ExactValue{20/9 ms}` (maximum; the minimum is `10/9 ms`). The no-operation x>=1/cap2 oracle of FR-196 has elapsed infimum1 and supremum+infinity despite eventual observation almost surely; at threshold3 its geometric IdleDelay3/4/IdleObserve1/4 policy has exact value5 and a checked infinite observation continuation. A finite maximum3 or delay-only witness fails. With the guard `self.x > 1 ms` the items are decided over the region MDP, never `unsupported`: the maximum is `20/9 ms`, attained by taking every delay at 2 ms, and the minimum is the infimum `10/9 ms`, approached by delays just above 1 ms and not attained (FR-204-AC-13). | Test (TC-639) |
| FR-204-AC-3 | `Retx` with `delay Msg::send ~ discrete { 1 ms: 1, 2 ms: 1 };`, under a workload `One` with weight 1 on `send`, is a DTMC over digital timed states; `probability >= 0.99 [eventually[0 ms, 4 ms] holds(m.delivered)]` settles `proved`, `ExactValue{159129/160000}`: after every reset `send` waits 1 or 2 ms with probability 1/2 each, both inside its window `[1, 2]`, loses with `1/10`, and attempts at time stamps up to 4 ms inclusive count. The same claim `under every scheduler` is decided with the distribution applied (FR-204-AC-15); with `delay Msg::send ~ exponential(1 per ms);` under `One` and exact evidence requested it settles `unsupported`, `DelayDistribution`, naming `send`. | Test (TC-639) |
| FR-204-AC-4 | A variant of `Retx` whose `send` has no `x >= 1 ms` guard and no reset has a zero-delay cycle at its initial state; it is decided with that cycle's end component made transient: once `x` reaches 2 ms time cannot pass before delivery, every time-divergent scheduler delivers with probability 1, so `Deadline`'s minimum and maximum are both `1` and it settles `proved`, never `unsupported` (FR-204-AC-16). `probability >= 0.99 [always[0 ms, 4 ms] holds(not m.delivered)]` over `Retx` is decided as the complement of `eventually[0 ms, 4 ms] holds(m.delivered)`: its minimum is `1 - 9999/10000 = 1/10000` and its maximum `1 - 99/100 = 1/100`, so it settles `refuted`, its minimum being below 0.99 (FR-204-AC-14). | Test (TC-639) |
| FR-204-AC-5 | §15.5 `Retx`, whose `send` has no `delay` declaration, under workload `One` (weight 1 on `send`): the scheduler chooses `send`'s delay in `[1, 2]` ms after each reset, with no distribution assumed. `probability >= 0.99 [eventually[0 ms, 4 ms] holds(m.delivered)]` settles `proved` at the minimum `ExactValue{99/100}` (the scheduler chooses 2 ms on each attempt). `probability <= 0.999` over the same event settles `refuted` on the maximum `ExactValue{9999/10000}` (the scheduler chooses 1 ms on each attempt); its witness scheduler chooses `UnitDelay` at `x = 0` and, at `x = 1`, a `FreeDelays` action with one empty given-delay row assigning `send` delay 0. At the same quiescent D=1 idle-delayed key, `IdleObserve` reads success at D with elapsed 0 while `IdleDelay` crosses D with elapsed 1; replay and certificates preserve the distinct actions, post-keys and predicate positions. | Test (TC-642) |
| FR-204-AC-6 | The model `Race` (`time dense unit ms`) has `phase` (`Idle` or `Done`) and `b`; the operation `A` is guarded by `phase = Idle`, sets `Done` and declares `delay Race::A ~ discrete { 2 ms: 1 }`; the operation `B` has no `delay` declaration, is guarded by `phase = Idle and x >= 1 ms` under the time invariant `x <= 3 ms` while `Idle`, sets `Done` and `b`; the workload `Both` weights `A` and `B` 1. Under `Both`, `probability >= 0.5 [eventually[0 ms, 5 ms] holds(r.b)]` settles `refuted` on the minimum `ExactValue{0}`, its witness scheduler's `FreeDelays` entry holding the one row given `[2]` to `B` delay 3 (`A` wins at 2 ms, mass 1); `probability <= 0.5` settles `refuted` on the maximum `ExactValue{1}`, its witness entry holding the row given `[2]` to `B` delay 1 (`B` wins at 1 ms, mass 1). The row given `[2]` to `B` delay 2 is the tie at `m = 2`: `B` and `A` each win with probability `1/2`. The state offers the three `FreeDelays` actions and no `WorkloadResolve`. | Test (TC-642) |
| FR-204-AC-7 | With `B`'s guard changed to `phase = Idle and x >= 2 ms`, the choices of `B` are the delays 2 and 3, so the maximum is `1/2` (the tie) and the minimum `0`: `probability <= 0.5 [eventually[0 ms, 5 ms] holds(r.b)]` under `Both` settles `proved`, `ExactValue{1/2}`, its entry marked a maximum, and `probability <= 0.4` settles `refuted` on that maximum with the `FreeDelays` row given `[2]` to `B` delay 2 as its witness choice. The same claim `under every scheduler` is decided with `A`'s distribution applied, not refused. | Test (TC-642) |
| FR-204-AC-8 | In `Race` with `A` declaring `delay Race::A ~ discrete { 1 ms: 1, 3 ms: 1 }`, `B` guarded by `phase = Idle and x >= 1 ms` under the invariant `x <= 3 ms` while `Idle`, and `Both` as before: `probability <= 0.7 [eventually[0 ms, 5 ms] holds(r.b)]` settles `refuted` on the maximum `ExactValue{3/4}` (with the draw `1`, `B` at delay 1 ties for `1/2`; with the draw `3`, `B` at delay 1 or 2 wins), and `probability >= 0.3` settles `refuted` on the minimum `ExactValue{1/4}` (with the draw `1`, `B` at delay 2 or 3 loses; with the draw `3`, `B` at delay 3 ties for `1/2`). | Test (TC-642) |
| FR-204-AC-9 | Over AC-8's `Race` the initial state offers 25 `FreeDelays` actions on the region route (two rows, given `[1]` and `[3]`, each assigning `B` one of five classes of its window `[1, 3]`: 1, (1, 2), 2, (2, 3), 3; 5 × 5) and no `WorkloadResolve`; the nine integer-tick actions (`B` one of 1, 2, 3 in each row) are among them and are the digital rows' count. The count 25 is this fixture's: `x` is 0 at the state, so the race timer coincides with `x`; a live clock with a nonzero fraction adds classes. The witness scheduler for the maximum `3/4` holds the `FreeDelays` entry with the rows given `[1]` to `B` delay 1 and given `[3]` to `B` delay 1, and for the minimum `1/4` the rows given `[1]` to `B` delay 2 and given `[3]` to `B` delay 3 (the canonical witness rule of "Class rows": the least attaining integer-tick class, so row `[1]` names 2 although 3 and the class (1, 2) attain the minimum too). A single race whose payoff falls as `B`'s delay rises gives equal optima before and after the draw, so AC-8 cannot separate them; AC-10 does. | Test (TC-642) |
| FR-204-AC-10 | Separating vector. The model `Detour` (`time dense unit ms`) has `phase` (`Idle`, `Half` or `Done`) and `b`. `A`, guarded by `phase = Idle`, sets `Done` and `b` and declares `delay Detour::A ~ discrete { 1 ms: 1, 3 ms: 1 }`; `B` has no `delay` declaration, is guarded by `phase = Idle and x >= 1 ms` under the time invariant `x <= 3 ms` while `Idle`, and sets `Half`; `G` and `L` are guarded by `phase = Half` and declare `delay Detour::G ~ discrete { 1 ms: 1 }` and `delay Detour::L ~ discrete { 1 ms: 1 }`; `G` sets `Done` and `b`, `L` sets `Done`. The workload `All` weights `A`, `B`, `G` and `L` 1. For `eventually[0 ms, 2 ms] holds(d.b)`, write `Q(g, d)` for the probability after the draw `g` with `B` at delay `d`: `Q(1, 1) = 3/4` (tie: `A` wins `1/2`; `B` wins `1/2`, then `G` wins the tie at 2 ms with `1/2`), `Q(1, 2) = Q(1, 3) = 1` (`A` wins at 1 ms); `Q(3, 1) = 1/2` (`B` at 1 ms, then `G` at 2 ms), `Q(3, 2) = Q(3, 3) = 0` (nothing sets `b` by 2 ms). After the draw the maximum is `(1 + 1/2)/2 = 3/4` and the minimum `(3/4 + 0)/2 = 3/8`; a choice before the draw gives `5/8`, `1/2` and `1/2` for `B` at 1, 2 and 3, so maximum `5/8` and minimum `1/2`. Under `All`, `probability <= 0.7` settles `refuted` on the maximum `ExactValue{3/4}`, its witness entry the `FreeDelays` rows given `[1]` to `B` delay 2 and given `[3]` to `B` delay 1, and with `max_witness_paths` at least 2 its path set (`A` at 1 ms, `1/2`; `B` at 1 ms then `G` at 2 ms, `1/4`) replays `refuted`; `probability >= 0.45` settles `refuted` on the minimum `ExactValue{3/8}`, its witness entry the rows given `[1]` to `B` delay 1 and given `[3]` to `B` delay 2. The witness rows are the canonical rule's ("Class rows"). A product that chose before the draw would prove both claims. | Test (TC-642) |
| FR-204-AC-11 | Every free identity in each row. AC-6's `Race` with a second free operation `C`, guarded by `phase = Idle and x >= 1 ms` under the same invariant, setting `Done` and not `b`, and `Both` weighting `A`, `B` and `C` 1: the initial state offers 29 `FreeDelays` actions on the region route, each one row given `[2]` assigning both `B` and `C` a joint class of delays in `[1, 3]`: both whole 3 × 3 = 9, one open 2 × 3 × 2 = 12, both open in one cell (`B` before, equal to, after `C`) 2 × 3 = 6, both open in different cells 2 (the nine whole-delay actions of the digital rows are among them). The maximum is `ExactValue{1}` with the row `B` delay 1, `C` delay 2; the minimum is `ExactValue{0}` with the row `B` delay 2, `C` delay 1 (`C` wins at 1 ms). A witness row naming `B` alone refuses `invalid_runtime_input`/`invalid-value` at replay. | Test (TC-642) |
| FR-204-AC-12 | Witness at an end component. The model `Loop` (`time dense unit ms`) has `phase` (`Idle` or `Done`) and `b`; `A`, guarded by `phase = Idle`, sets `Done` and `b` and declares `delay Loop::A ~ discrete { 2 ms: 1 }`; `B` has no `delay` declaration, is guarded by `phase = Idle and x >= 1 ms` under the time invariant `x <= 2 ms` while `Idle`, resets `x` and keeps `Idle`; the workload `Both` weights `A` and `B` 1. The initial state offers two `FreeDelays` actions, one row given `[2]` each: `B` delay 1 (`B` wins and returns to the initial state) and `B` delay 2 (tie: either order reaches `b`: `A` first sets `b`; `B` first resets `x` and `A`, still enabled, sets `b`). Both attain the maximum's upper iterate 1. The `Reach` claim `probability <= 0.9 [eventually holds(r.b)]` under `Both` settles `refuted` on the maximum `ExactValue{1}`, its witness entry the row given `[2]` to `B` delay 2 (the MEC exit, not the least delay 1), and the refutation replays `refuted`; the chain the entry `B` delay 1 would induce never reaches `b` (value `0`), which is why the least attaining delay is not the witness. | Test (TC-642) |
| FR-204-AC-13 | Over `Retx` with the guard `self.x > 1 ms`, over every scheduler, `Deadline` builds an MDP product over region states, with no refusal; its exact minimum is `99/100` (attempts at 2 ms and 4 ms) and its exact maximum `999/1000` (three attempts, each just after 1 ms past the last, fit in 4 ms, a fourth does not), so `Deadline` at 0.99 settles `proved` at equality. | Test (TC-2172) |
| FR-204-AC-14 | Over `Retx` over every scheduler, `probability >= 0.99 [always[0 ms, 4 ms] holds(c.late)]` builds a product, with no `TimedFormShape` refusal, and its exact minimum is `0`, because `c.late` is false at the initial state; it settles `refuted` on that minimum with a checker-reproduced witness whose `initial_key` is the canonical initial product key, whose one path has no steps, and whose mass is exactly `1`. | Test (TC-2173) |
| FR-204-AC-15 | Over `Retx` with `delay M::Call::send ~ discrete { 1 ms: 1, 2 ms: 1 };`, `Deadline` over every scheduler builds an MDP product with no `DelayDistribution` refusal. | Test (TC-2174) |
| FR-204-AC-16 | Over the `Retx` variant whose `send` has no guard and no reset, `Deadline` over every scheduler builds a product with no `ZeroDelayCycle` refusal, and its exact minimum and maximum are both `1`. | Test (TC-2175) |
| FR-204-AC-17 | Under a workload, `Retx` with `delay M::Call::send ~ discrete { 5 ms: 1 };`, whose `send` window excludes its only delay, builds a product whose time-locked state is terminal, with no `NotStochastic` refusal. | Test (TC-2176) |
| FR-204-AC-18 | Under the workload `Skew` (weights `A` 1, `B` 2, `C` 3), the model `Trio` of the worked example below, whose `A`, `B` and `C` race with the given delays `discrete { 1 ms: 1, 2 ms: 1 }`, `discrete { 2 ms: 1, 3 ms: 1 }` and `discrete { 2 ms: 1, 3 ms: 3 }`, has at its initial state exactly four race edges and no other action (no `UnitDelay`, `FreeDelays` or `WorkloadResolve`), each edge `Identity(A)`, with `A` at 1 ms `1/2`, `A` at 2 ms `53/192`, `B` at 2 ms `7/48` and `C` at 2 ms `5/64`; `probability >= 0.13 [eventually[0 ms, 3 ms] holds(t.b)]` settles `proved`, `ExactValue{7/48}`, `probability >= 0.07 [eventually[0 ms, 3 ms] holds(t.c)]` settles `proved`, `ExactValue{5/64}`, `probability <= 0.8 [eventually[0 ms, 3 ms] holds(t.a)]` settles `proved`, `ExactValue{149/192}`, and `probability >= 0.5 [eventually[0 ms, 1 ms] holds(t.a)]` settles `proved`, `ExactValue{1/2}`; the `t.b` item's `Exact` certificate with values computed with even ties (initial value `11/96`) and the one computed with ties taken in canonical order (initial value `0`) are each rejected `InequalityFails` at the initial state's `ProbabilisticProductState`, and the test submits both. | Test (TC-3204) |
| FR-204-AC-19 | Under the workload `Share` (weights `fire` 4, `G` 1), the model `Pair` of the worked example below, whose operation `fire` has the two tied identities `F1` and `F2` with `discrete { 2 ms: 1 }` and whose `G` has `discrete { 2 ms: 1, 3 ms: 1 }`, divides `fire`'s weight between `F1` and `F2` (2 each against `G` 1): its initial state has exactly three race edges and no other action, `F1` at 2 ms `9/20`, `F2` at 2 ms `9/20` and `G` at 2 ms `1/10`; `probability >= 0.45 [eventually[0 ms, 3 ms] holds(n1.hit)]` and `probability <= 0.45 [eventually[0 ms, 3 ms] holds(n1.hit)]` each settle `proved`, `ExactValue{9/20}`; the `n1.hit` item's `Exact` certificates with the weight not divided (initial value `17/36`) and with even ties (initial value `5/12`) are each rejected `InequalityFails` at the initial state's `ProbabilisticProductState`, and the test submits both. | Test (TC-3205) |
| FR-204-AC-20 | Under the workload `Order` (weights `X` 1, `Y` 2, `Z` 3), the model `Chain` of the worked example below, whose `X`, `Y` and `Z` tie at 2 ms and each fire when still enabled at its turn, orders the tie without replacement by the weights, so `probability >= 0.58 [eventually[0 ms, 3 ms] holds(c.n = 3 and c.last = X)]` settles `proved`, `ExactValue{7/12}`, `probability <= 0.2 [eventually[0 ms, 3 ms] holds(c.n = 3 and c.last = Z)]` settles `proved`, `ExactValue{3/20}`, and `probability <= 0.3 [eventually[0 ms, 3 ms] holds(c.n = 3 and c.last = Y)]` settles `proved`, `ExactValue{4/15}`; the `c.last = Z` item's `Exact` certificates with the first pick weighted and the rest in canonical order (initial value `1/2`), with even orders (initial value `1/3`) and with canonical order (initial value `1`) are each rejected `InequalityFails`, and the test submits all three. Under PM-2's zero fallback, original Ready contains `A0,A1` of operation `A` and `B0` of operation `B`, with fixed counts `N_A=2,N_B=1`; with zero-weight enabled remaining due `A1,B0`, their next probabilities are `1/3,2/3`, rather than `1/2,1/2`, including when a positive identity is not due or the last positive due identity has fired or become disabled. An enabled positive due identity suppresses those zeros; a still-original-due identity re-enabled during the continuing tie retains its original count. An all-zero original workload has the same ordered tie probabilities as all ones. | Test (TC-3206) |
| FR-204-AC-21 | Over the timed `Retx` subject of AC-1, under the timed profile EN-5 runs every bounded-window formula that FR-186 admits and retains a monitor for every bounded operator occurrence, including nested occurrences and their nonzero lower bounds. Representative admitted formulas are `eventually[1 ms, 4 ms] holds(m.delivered)`, `always[0 ms, 4 ms] holds(m.delivered)`, `holds(not m.delivered) until[1 ms, 4 ms] holds(m.delivered)`, nested `eventually[0 ms, 4 ms] always[1 ms, 1 ms] holds(m.delivered)`, and nested `always[0 ms, 4 ms] eventually[2 ms, 2 ms] holds(m.delivered)`. Every value is the FSpec FR-416 pointwise value over every scheduler, derived in "Worked example: pointwise values" below. The first and third forms each have minimum `99/100` and maximum `9999/10000` and settle `proved` at threshold `0.99`; the `always` form has value `0` and settles `proved` for `probability <= 0.01`; the nested `eventually`-then-`always` form has minimum `99999/100000` and maximum `1` and settles `proved` at threshold `0.99`; the nested `always`-then-`eventually` form has minimum `0` and maximum `99/100`, settles `refuted` at `probability >= 0.99` on the minimum and `proved` at `probability <= 0.99` on the maximum, and does not settle `unsupported` or `not-yet-implemented`. Over the model `Step` of that example, where a delay without a step is not a position, `probability <= 0.01 [eventually[1 ms, 2 ms] holds(not c.late)]`, `probability >= 0.99 [always[1 ms, 2 ms] holds(c.late)]` (vacuous) and `probability <= 0.01 [always[0 ms, 0 ms] eventually[2 ms, 2 ms] holds(not c.late)]` settle `proved` with values `0`, `1` and `0`, and with `step`'s delay drawn by `delay M::Call::step ~ discrete { 3 ms: 1 };` `probability <= 0.01 [always[0 ms, 0 ms] eventually[2 ms, 2 ms] holds(c.late)]` settles `proved` with value `0`; on each of these items the certificate checker of FR-921 accepts the producer's certificate. Each of these forms is decided over the region MDP (Admission "Route"). Rejection: for the `Step` claim `always[0 ms, 0 ms] eventually[2 ms, 2 ms] holds(not c.late)`, the producer's accepted `exact` `timed-product/v1` document with only the initial product key's value changed to `1` (the value a reading of the state at the 2 ms instant gives: `late` is false then), is rejected `InequalityFails` at the initial product key, and the tampered item settles `inconclusive`, `CertificateRejected`. Every bounded-window formula admitted for the timed profile is decided by EN-5 and does not settle `unsupported` or `not-yet-implemented` (FR-186, FR-204). The timed profile refuses `probability >= 0.99 [eventually holds(m.delivered)]` as `unsupported_construct`/`expression-form` at `eventually`, and refuses both `probability >= 0.99 [eventually[1 ms, *] holds(m.delivered)]` and `probability >= 0.99 [always[0 ms, 4 ms] eventually[2 ms, *] holds(m.delivered)]` as `unsupported_construct`/`expression-form` at the unbounded interval, before EN-5 is called (FR-186). | Test |
| FR-204-AC-22 | For FR-196's cap-2 no-operation oracle from AC-2, the every-scheduler claim `expected elapsed until holds(B) <= 3 ms` is `refuted` only after FR-202 replays FR-201-AC-81's finite Lower document (initial bound 5 ms, the same exact initial value as AC-2); the result carries the replayed witness and no infinite `ExactValue` or fabricated finite exact value. | Test (TC-639) |
| FR-204-AC-23 | For AC-22's claim, a supplied finite Lower document with `ranking` omitted settles `inconclusive` with cause `CertificateRejected{Malformed, CertificateMember("ranking")}`; the infinite engine start value alone does not settle `refuted` and emits no `ExactValue`. | Test (TC-639) |
| FR-204-AC-24 | On timed `Retx` with a workload-resolved `MeanTime` lower bound and delay-independent value `+infinity`, the item settles `proved`, basis `exhaustive`, certification `certified`, retaining an FR-920 document with `optimization: workload` that FR-921 independently accepts. Cover a free-delay window that closes before firing (`ClosesBeforeFiring`) and multiple enabled free delays (`ManyFreeEnabled`) where the target is unreachable for every scheduler-chosen delay. A false hand-valued infinity is rejected. A finite mixed value depending on the selected free delay requires an independently established region route; while unbuilt it stops typed Incomplete, never a not-stochastic digital refusal. | Test (TC-639) |
| FR-204-AC-25 | On timed `Retx` with `expected elapsed until holds(false) >= 3 ms` under every scheduler, scheduler-chosen free delays are MDP choices and both extrema are computed. If every choice makes the target unreachable, the relevant extremum is `+infinity`; the item settles `proved`, certified with an independently re-derived certificate and no infinite `ExactValue` or fabricated finite value. A row added to the value-free infinite document is rejected. | Test (TC-639) |
| FR-204-AC-26 | A bounded-window form other than a deadline event is decided over the region MDP even when every constraint is closed, with dense values derived in "Worked example: pointwise values" (items 6 and 7). Over the closed model `Gap` of that example, over every scheduler, `always[1 ms, 2 ms] holds(false)` has minimum `0` and maximum `1`: `probability <= 0.5` settles `refuted` on the maximum `ExactValue{1}` and `probability >= 0.5` settles `refuted` on the minimum `ExactValue{0}`, never `proved` on the digital MDP's maximum `0`, and the item's certificate document has `route: "region"`. Over `Retx` of AC-1, `always[0 ms, 4 ms] always[2 ms, 2 ms] holds(false)` has minimum `0` and maximum `1`, so `probability <= 0.95` does not settle `proved`, which the digital MDP's maximum `9/10` would give: it settles `refuted` on the maximum `ExactValue{1}`. | Test (TC-639) |
| FR-204-AC-27 | Over TC-709's `Send` (`send` given 2 ms, `reply` given 10 ms, weight 1 each) with `reward cost on M::Call::send = 1;` and `reward cost on M::Call::reply = 3;`, under its workload, exact evidence requested, every item read `on origin` over `(c: M::Call)`: the one run has positions stamped 0, 2 ms and 12 ms with `phase` 0, 1 and 2 before the idle tail, scale 1. `mean of (fraction holds(c.phase = 1) over [0 ms, 5 ms] weighted by cost) <= 0.25` settles `refuted`, `ExactValue{3/4}` (window positions 0 and 2 ms, weights 1 and 3, the second left by `reply` landing past 5 ms); `over [0 ms, 1 ms]` settles `proved`, `ExactValue{0}`; with `reply` given 3 ms the position stamped 5 ms is in the window and weighs 0, and the first claim settles `refuted`, `ExactValue{3/4}`. `probability >= 0.5 [steps from holds(c.phase = 0) until holds(c.phase = 2) within 12 ms <= 2]` and `probability >= 0.5 [accumulate cost from holds(c.phase = 0) until holds(c.phase = 2) within 12 ms <= 4]` settle `proved`, `ExactValue{1}`; the same `steps` claim `within 11 ms <= 5` settles `refuted`, `ExactValue{0}` (censored); `probability >= 0.5 [steps from holds(c.phase = 1) until holds(c.phase = 2) within 11 ms <= 5]` and its `accumulate cost` form settle `refuted`, `ExactValue{0}`, the window starting at position 0, not where `A` holds. Each verdict carries a `timed-product/v1` document with form `time-window-measure` that FR-921 accepts, and none settles `unsupported` or `not-yet-implemented`. | Test (TC-709) |
| FR-204-AC-28 | Over AC-27's `Send` with an operation `retry` (pre and post `phase = 1`, weight 1): with `retry` given 0 ms at cost 0 and `reply` given 10 ms, `retry` always wins at 2 ms, a zero-delay end component with no exit and so a time-lock at window clock 2; `mean of (fraction holds(c.phase = 0) over [0 ms, 5 ms] weighted by cost) <= 0.25` settles `proved`, `ExactValue{0}` (the time-lock before the window completes), `over [0 ms, 1 ms]` settles `refuted`, `ExactValue{1}` (`send` lands past 1 ms and completes the window first), and `probability >= 0.5 [steps from holds(c.phase = 0) until holds(c.phase = 2) within 5 ms <= 2]` settles `refuted`, `ExactValue{0}` (active at the time-lock, so censored). With `retry` and `reply` both given 0 ms, `retry` at cost 0 and `reply` at cost 3, the two tie at 2 ms and fire once, in one of two orders of probability `1/2` each, at that instant ("The digital MDP"): `reply` first disables `retry`, and `retry` first is followed by `reply`, still enabled, so each order is one edge to the position of `phase = 2` and the product has no cycle. `mean of (fraction holds(c.phase = 1) over [0 ms, 5 ms] weighted by cost) <= 0.25` settles `refuted`, `ExactValue{3/4}` (`3/(1 + 3)` in the first order; `(0 + 3)/(1 + 0 + 3)` in the second, the position `retry` leaves weighing 0), and `probability >= 0.5 [steps from holds(c.phase = 0) until holds(c.phase = 2) within 5 ms <= 2]` settles `proved`, `ExactValue{1/2}` (2 steps in the first order, 3 in the second). With `retry` at cost 1 the second order weighs `4/(1 + 1 + 3) = 4/5`, and the first claim settles `refuted`, `ExactValue{31/40}` (`(3/4 + 4/5)/2`). With `send` declaring no cost, `over [0 ms, 1 ms]` weighs 0 in total, so the fraction has no value (FSpec FR-407-AC-28), and the item settles `refuted` with cause `undefined-evaluation`, an undefined path of mass 1 whose site is the fraction's value (`FractionValue`, division by zero), never `proved` and never a value. | Test (TC-709) |
| FR-204-AC-29 | `probability >= 0.5 [eventually[0 ms, 5 ms] holds(c.phase = 2)]`, read `on origin` over `(c: M::Call)` under every scheduler on the race fixture R (TC-709's `Send`: `phase` 0 to 1 by `send`, given 2 ms; 1 to 2 by `reply`, given `discrete { 1 ms: 1, 3 ms: 1 }`; and `retry`, pre and post `phase = 1`, given `discrete { 2 ms: 1 }`), settles `proved`, `ExactValue{3/4}`, with a `timed-product/v1` document that FR-921 accepts, and its `>= 0.8` form settles `refuted`, `ExactValue{3/4}`, by a path set of mass `1/4` that replays. No draw ties, so each race state has the one race choice ("The every-scheduler race"): `reply` fires at 3 ms with probability `1/2`, otherwise `retry` wins alone at 4 ms and the race is drawn again, where `reply` fires at 5 ms with probability `1/2`; the path set is the one path of two lone `retry` wins. | Test (TC-639) |
| FR-204-AC-30 | Over AC-29's `Send` with `reply` and `retry` both given `discrete { 0 ms: 1 }` and `retry` at cost `r`, which tie at 2 ms, under every scheduler (each item `on origin` over `(c: M::Call)`, its value the minimum for `>=` and the maximum for `<=`, "Ties under every scheduler"): with `r = 0`, `probability >= 0.5 [steps from holds(c.phase = 0) until holds(c.phase = 2) within 5 ms <= 2]` settles `refuted`, `ExactValue{0}` (`retry` picked first: 3 steps) and its `<= 0.5` form settles `refuted`, `ExactValue{1}` (`reply` first: 2 steps); with `r = 1`, `mean of (fraction holds(c.phase = 1) over [0 ms, 5 ms] weighted by cost)` has minimum `3/4` (`reply` first: `3/(1 + 3)`) and maximum `4/5` (`retry` first: `(1 + 3)/(1 + 1 + 3)`), so `<= 0.78` settles `refuted`, `ExactValue{4/5}`, `>= 0.78` settles `refuted`, `ExactValue{3/4}`, and `>= 0.7` settles `proved`, `ExactValue{3/4}`. | Test (TC-639) |
| FR-204-AC-31 | Over AC-29's `Send` with `reply` given `discrete { 0 ms: 1 }` and an operation `finish` (pre `phase >= 1 and not late`, sets `late` and `phase = 2`, given `discrete { 0 ms: 1 }`, cost 1, so it fires once), which tie at 2 ms, under every scheduler, each item `on origin` over `(c: M::Call)`, the rewards of a tie being those of each picked step: `probability >= 0.5 [accumulate cost from holds(c.phase = 0) until holds(c.phase = 2) within 5 ms <= 4]` settles `proved`, `ExactValue{1}` (`reply` first completes at `1 + 3` before `finish` fires, `finish` first at `1 + 1`), and `mean of (fraction holds(c.phase = 1) over [0 ms, 5 ms] weighted by cost) <= 0.58` settles `refuted`, `ExactValue{3/5}` (`reply` first: `3/(1 + 3 + 1)`; `finish` first: `1/(1 + 1)`). | Test (TC-639) |
| FR-204-AC-32 | Over AC-30's `Send` (`r = 0`) with `reply` given `discrete { 0 ms: 1, 1 ms: 1 }`, where with probability `1/2` `retry` wins alone at the instant it is drawn, the race being drawn again, and otherwise the two tie, `probability >= 0.5 [steps from holds(c.phase = 0) until holds(c.phase = 2) within 5 ms <= 3]` read `on origin` over `(c: M::Call)` under every scheduler has maximum `3/4` and minimum `1/2` (`k` lone `retry` wins before the tie have probability `(1/2)^(k+1)`; `reply` picked first meets the bound for `k <= 1` and `retry` first for `k = 0`), settles `proved`, `ExactValue{1/2}`, and its `>= 0.6` form settles `refuted`, `ExactValue{1/2}`, by its `time-window-measure` document under the witness that picks `retry` first, the product having a zero-delay cycle ("Time-window measures"). | Test (TC-639) |
| FR-204-AC-33 | Over AC-29's `Send` with no `delay` line, no clock guard and no time invariant, so that no time-lock is reachable and the route is digital, under every scheduler, `probability >= 0.5 [steps from holds(c.phase = 0) until holds(c.phase = 2) within 5 ms <= 2]` read `on origin` over `(c: M::Call)` settles `refuted`, `ExactValue{0}`, by the path that enters the idle tail at position 0, where the measure is censored, and its `<= 0.5` form settles `refuted`, `ExactValue{1}`, by `send` then `reply` at 0 ms; with a free `retry` (pre and post `phase = 1`) added, the same claim with `>= 2` in place of `<= 2` settles `proved`, `ExactValue{1}`, its zero-delay `retry` self-loop valued at its best exit ("Zero-delay cycles"). | Test (TC-639) |
| FR-204-AC-34 | Over AC-33's free `Send` with `time invariant SendBy when { self.phase = 0 } { self.x <= 2 ms }`, so that `x` has cap 3 and every run takes `send`, under every scheduler, `mean of (fraction holds(c.phase = 1) over [0 ms, 1 ms] weighted by cost)` read `on origin` over `(c: M::Call)` has maximum `3/4` and minimum `0` (`send` landing at 2 ms, past the window, or the idle tail entered after `send`): `<= 0.8` settles `proved`, `ExactValue{3/4}`, and `>= 0.5` settles `refuted`, `ExactValue{0}`, and the state of `phase = 1`, `x = 3` and window clock 2 has the choices `reply` and EnterIdleDelay only. With a free `retry` (pre and post `phase = 1`, cost 0) added the values are the same: `<= 0.8` settles `proved` over the zero-delay `retry` self-loop valued at its best exit, `>= 0.5` settles `refuted`, `ExactValue{0}`, and `<= 0.5` settles `refuted`, `ExactValue{3/4}`, by a witness whose entry at each member of that loop it reaches is an exit, never `retry`, which ties the best exit's value there. | Test (TC-639) |
| FR-204-AC-35 | Ties are picked one identity at a time under every scheduler ("Ties under every scheduler") on fixture T: TC-709's `Send` with `send` (0 to 1) given `discrete { 2 ms: 1, 7 ms: 1 }`, and `reply` (1 to 2) and `retry` (pre `phase = 1`, sets `retried`) both given `discrete { 0 ms: 1 }`, each claim read `on origin` over `(c: M::Call)`. A `send` at 7 ms lands past the 5 ms window, so each value is half its value at the tie at 2 ms. `probability >= 0.4 [eventually[0 ms, 5 ms] holds(c.phase = 2)]` settles `proved`, `ExactValue{1/2}`; `eventually[0 ms, 5 ms] holds(c.retried)` has minimum 0 (`reply` picked first disables `retry`) and maximum `1/2` (`retry` first), so `>= 0.4` and `<= 0.4` settle `refuted` and `<= 0.6` settles `proved`, `ExactValue{1/2}`, each proof's document holding the tie decision states with FR-920's `pending` member and FR-921 accepting it. With `mark` (pre `phase = 1`, sets `inflight`, given `discrete { 0 ms: 1 }`) added, a tie of three, `holds(not c.retried) until[0 ms, 5 ms] holds(c.inflight and c.retried)` has maximum `1/2`, reached only by the order `mark`, `retry`, `reply`, so `<= 0.4` settles `refuted` and `<= 0.6` settles `proved`, `ExactValue{1/2}`. With `send` guarded `self.x > 1 ms` ("Strict constraints", the region route), whose product builds no tie decision state yet, `probability >= 0.4 [eventually[0 ms, 5 ms] holds(c.phase = 2)]` settles `unsupported` with `unsupported_construct`/`not-yet-implemented`, never a value. | Test (TC-639) |
| FR-204-AC-36 | Over AC-28's `Send` with `reply` given `discrete { 0 ms: 1, 1 ms: 1 }` and `retry` given 0 ms at cost 0, under its workload: when `reply` draws 1 ms, `retry` wins alone at 2 ms and the race is drawn again at the same key, a zero-delay cycle with an exit, so the product is a chain with a cycle that reaches a terminal with probability 1; when `reply` draws 0 ms the two tie as in AC-28. `mean of (fraction holds(c.phase = 1) over [0 ms, 5 ms] weighted by cost)` is `3/4` on every run (each position `retry` leaves weighs 0): `<= 0.25` settles `refuted`, `ExactValue{3/4}`, and `<= 0.8` settles `proved`, `ExactValue{3/4}`. `steps from holds(c.phase = 0) until holds(c.phase = 2) within 5 ms <= 2` holds only with no retry and `reply` first, probability `1/2 · 1/2 = 1/4`: `probability >= 0.2` settles `proved`, `ExactValue{1/4}`, and `probability >= 0.5` settles `refuted`, `ExactValue{1/4}`, by its `time-window-measure` document. Over AC-27's `Send` with `reply` given 3 ms and `time invariant Early when { self.phase = 0 } { self.x <= 9 ms }` (so `x` has cap 10), the fraction is still collecting at window clock `h + 1 = 6` while `x` still advances; the product offers those delays and the first claim of AC-27 settles `refuted`, `ExactValue{3/4}`. | Test (TC-709) |
| FR-204-AC-37 | Over AC-27's `Send`, the first claim of AC-27 with the strict invariant `time invariant Early when { self.phase = 0 } { self.x < 9 ms }` (the region route), under `Even` and under every scheduler, each settles `unsupported` with the diagnostic `unsupported_construct`/`not-yet-implemented` and no value (Pending QSL-3683); under every scheduler with `fair weak Call::send`, with `send` given its delay and `reply` free (mixed delays), and over the free subject with the invariant `time invariant Done when { self.phase = 2 } { self.x <= 9 ms }` (a reachable time-lock), the region process is not built and each settles `incomplete`, route unavailable (`region-mdp`), with no value; over AC-36's leaky `Send` with `retry` at cost 1, where each retry adds weight 1 with `phase = 1`, the sums grow without bound and the first claim settles `incomplete` naming `max_states`, never a value. | Test (TC-709) |
| FR-204-AC-38 | FR-921's checker replays every path of a timed probabilistic path witness, of a bounded-window formula or an elapsed measure, as one concrete run from the stated delays ("Evidence"). Fixture W: `time dense unit ms`; `first` takes `phase` 0 to 1 and resets `x`; `third` takes it 1 to 2 and sets `late`; `y` is never reset; claim `probability <= 0.5 [eventually[0 ms, 4 ms] holds(c.late)]` under every scheduler. With `first` guarded `x > 0 ms and x < 1 ms` and `third` guarded `x < 1 ms and y > 1 ms` the item settles `refuted` over the region MDP and its witness, with a delay that is no whole number of milliseconds, replays; with the first positive delay of each path replaced by `3/2`, `0` or `-1/2` ms the item does not settle `refuted` and retains no witness. With both guards `x >= 1 ms` (digital MDP) the honest item settles `refuted`, and with that delay raised by `1/1000000` ms or by 1 ms it does not. With both guards `x > 0 ms`, `time invariant Early when { self.phase = 0 } { self.y <= 1 ms }` and `time invariant Late when { self.phase = 1 } { self.y <= 3 ms }`, `quantile 0.5 of (elapsed from holds(c.phase = 1) until holds(c.late) within 4 ms) >= 3 ms` settles `refuted` over the region MDP by a path whose first delay runs before the measure is active, and with the delay after activation replaced by 0 ms it does not. On the `x >= 1 ms` item a witness whose operation step is rewritten as a terminal stutter or a unit delay, takes 1 ms, or records another post-state, operation, transition or draw, and one whose delay step is rewritten as a stutter or an idle observation or records another post-state or a draw, does not settle `refuted`. Five operations, each with `delay discrete { 1 ms: 1 }` and its own flag, under one workload, with `probability <= 0.1` of eventually all five flags within 4 ms, settle `refuted` and replay; with a race's delay raised to 2 ms or its choice rewritten as a workload resolution they do not. A quiescent subject's refutation of `probability >= 0.5 [eventually[2 ms, 3 ms] holds(c.late)]` replays through `EnterIdleDelay` and `IdleObserve`; with an idle delay of zero, an observation that takes time, or a delay across a saturated model clock lengthened so that only the claim clock is wrong, it does not. The producer's search for the operations of a tied instant charges the item's work and polls its cancellation: producing the five-operation witness consumes at least one work unit for each of the 16 sets of operations the search expands, a work budget that ends inside it settles the item `incomplete` naming work units with the production unfinished, and a cancel at any poll of the item settles it `incomplete` with the cancel's source or finishes `refuted`. | Test (TC-639) |
| FR-204-AC-39 | Over AC-27's `Send` (`reply` given 10 ms) with its rewards, under every scheduler, where each race state has one drawn outcome with one winner and the state stamped 12 ms is quiescent, so the minimum and maximum are the workload's values (FSpec FR-421-AC-18): the first claim of AC-27 settles `refuted`, `ExactValue{3/4}`, and `probability >= 0.5 [steps from holds(c.phase = 0) until holds(c.phase = 2) within 12 ms <= 2]` and `probability >= 0.5 [accumulate cost from holds(c.phase = 0) until holds(c.phase = 2) within 12 ms <= 4]` settle `proved`, `ExactValue{1}`, each with a document whose `optimization` is `minimum` and that FR-921 accepts. | Test (TC-709) |
| FR-204-AC-40 | Over a subject whose `arm` sets `inflight` and whose `land` sets `late`, each given `discrete { 1 ms: 1 }` under the workload `Both` (weights `arm` 1, `land` 1), where the two tie at 1 ms and every fired identity of the outcome is at that same elapsed time ("Under a workload"), `probability >= 0.9 [elapsed from holds(c.inflight) until holds(c.late) within 4 ms <= 1 ms]` read `on origin` over `(c: M::Call)` settles `proved` with `ExactValue{1}`: in the order `arm`, `land` the measure starts at `arm` and completes at `land`; in the order `land`, `arm` it starts and completes at `arm`; elapsed is 0 in both. | Test |
| FR-204-AC-52 | On timed `Link` model `steps_tied`, `send` moves phase 0 to 1 after 2 ms; zero-delay `retry` and `reply` then tie at that timestamp, and either order reaches phase 2. The `send, reply` order takes 2 discrete steps; `send, retry, reply` takes 3. Under every scheduler, the exact `on each (q: M::Call) when (q.phase = 0)` claims `steps from holds(c.phase = 0) until holds(c.phase = 2) within 5 ms <= 2` produce these results on the digital timed product: `SchedulerMin` (`>= 0.5`) is refuted at `ExactValue{0}`, and `SchedulerMax` (`<= 0.5`) is refuted at `ExactValue{1}`. Under workload `All` with weight 1 for each operation, `WorkloadMin` (`>= 0.75`) is refuted at `ExactValue{1/2}`, and `WorkloadMax` (`<= 0.25`) is refuted at `ExactValue{1/2}`. Their exact refutations carry replayable `Paths`: the minimum scheduler and workload witnesses include the retry-then-reply path with terminal measure key `(3, complete)`; the maximum-scheduler and maximum-workload witnesses include the reply-first path with terminal measure key `(2, complete)`. `ZeroSteps` is `probabilistic ZeroSteps using ev on M over (c: M::Call) under every scheduler on each (q: M::Call) when (q.phase = 0) { probability <= 0.5 [ steps from holds(c.phase = 0) until holds(c.phase = 0) within 5 ms <= 0 ] }`; it is refuted at `ExactValue{1}`, with an empty path and initial measure key `(0, complete)`. | Test |
| FR-204-AC-53 | Starting from FR-204-AC-52's `WorkloadMin` witness, a concrete path with the `retry` step removed while retaining the terminal key that records three steps, and a one-operation `reply` path substituted for the tied sequence while retaining that key, are both refused by replay; neither settles the item `refuted` or produces a probabilistic counterexample. | Test |
| FR-204-AC-54 | Over AC-27's `Send` with no operation taking a `delay` (free delays; the subject cannot time-lock, so the route is digital), under `Even` with `send` and `reply` costs 1 and 3: `mean of (fraction holds(c.phase = 1) over [0, 5 ms] weighted by cost) <= 0.25` settles `refuted` with value 3/4 (the scheduler delays `send` to at most 5 ms: the window holds phase 1, then `reply` leaves it at cost 3, so `t/T = 3/4`), and the same claim with `>= 0.25` settles `refuted` with value 0 (the scheduler delays `send` past the window: `t = 0`, `T = 1`); `probability >= 0.5 [steps from holds(c.phase = 0) until holds(c.phase = 2) within 12 ms <= 2]` settles `refuted` with value 0 (the scheduler delays past 12 ms: censored) and the same claim with `<= 0.5` settles `refuted` (the scheduler lets `reply` land in time, so the violating paths carry mass 1 and the reported value is 0); `mean ... <= 0.8` over the first window settles `proved` with value 3/4 and the FR-920 document states `workload-maximum`, accepted by the separate checker and rejected for a forged value. Two enabled free identities and a free identity whose window closes before it can fire stay the typed stops of AC-24 and AC-35, and every region-route case stays AC-37. | Test (TC-709) |
| FR-204-AC-55 | On AC-27's timed `Send` subject (send at 2 ms, reply at 12 ms), the step-horizon and fraction forms read a quantity-typed model-time horizon (`within 12 ms`, `over [0 ms, 12 ms]`), which is distinct from a step-count bound: `probability >= 0.5 [steps from holds(c.phase = 0) until holds(c.phase = 2) within 12 ms <= 2]` settles `proved` at 1, including the endpoint position; the same claim with `within 1 ms` settles `refuted` at 0 because the until predicate is censored before that endpoint; and `mean of (fraction holds(c.phase = 1) over [0 ms, 12 ms] weighted by cost) <= 0.25` settles `refuted` at `3/4`, using the reward-weighted positions. Each timed-item certificate is independently accepted by FR-921. | Test (TC-709) |
| FR-204-AC-56 | On AC-27's timed `Send` subject, the quantile forms apply the time horizon to activation and censoring: `quantile 0.5 of (steps from holds(c.phase = 0) until holds(c.phase = 2) within 12 ms) <= 2` settles `proved` at reported value 1 (the conditioned probability is 1 and the document's shifted quantile payoff is `1/2`); `quantile 0.5 of (steps from holds(c.phase = 1) until holds(c.phase = 2) within 11 ms) <= 5` settles `refuted` at reported value 0 because censoring contributes `0 - 1/2`; the corresponding `accumulate cost` form with horizon 12 ms and threshold 4 settles `proved` at `1`, using send cost 1 and reply cost 3; and when `holds(c.phase = 3)` never activates under a 12 ms horizon, the corresponding `<= 2` quantile settles `proved` by the value-free vacuity rule, with no numeric value. Each non-vacuous timed-item certificate is independently accepted by FR-921, and the vacuous certificate is independently accepted without a numeric quantile certificate. | Test (TC-709) |
| FR-204-AC-57 | A time-window measure read `on each` starts a fresh window clock at the first activating position for each instance and uses FR-407 conditioning: a never-activating instance holds vacuously and contributes no conditional denominator. Fixture `Send` (TC-709) has `send` take phase 0 to 1 at 2 ms with cost 1 and `reply` take phase 1 to 2 at 12 ms with cost 3, under a no-choice workload. Its weighted fraction settles `refuted`, `ExactValue{1}`; the window starts at 2 ms and counts the cost 3 on the step leaving activation, even though it lands after the 5 ms horizon. The steps and accumulate claims each settle `proved`, `ExactValue{1}`; the inclusive 10 ms window ending at 12 ms contains the one step and cost 3. On `Fork`, equally weighted `activate` and `skip` at 1 ms move phase 0 to 1 and 2, and `reply` moves phase 1 to 2 at 2 ms. The steps claim with bound 1 settles `proved`, `ExactValue{1}`: the nonactivating half is excluded rather than valued zero. For `Choice`, one workload scheduler choice is shared before activation roots with post values 0 and 1; the reset-process minimum and maximum are exactly 0 and 1, verified by the producer and independent checker with properness ranks. For `Two`, `c` begins at phase 0 with `late = false` and activates after `send` at 2 ms; `d` begins at phase 1 with `late = true` and activates at the initial position. The on-each weighted-fraction claim for `late` over 5 ms with bound `<= 0.9` settles `refuted`, `ExactValue{1}`; its two instance roots retain reset values 0 (`c`, later activation) and 1 (`d`, initial activation). An end-to-end free-delay time-window claim remains the pending route gap in AC-37. Statistical `on each` time-window claims remain unsupported (FR-875-AC-5). An `on each` timed Steps claim without `over` that the path-witness route cannot settle is settled and checked through these per-instance window documents, which makes its `proved` result sound and independently checkable; with `over` the claim stays `not_yet`. | Test (TC-709) |
| FR-204-AC-58 | Every Boolean combination of bounded timed windows is a bounded-window formula decided over the region MDP, with the window monitor of FR-196 and the checker of FR-921 each reading it: a window over a combination, `not` over a window and `implies` between windows, and an `and` or `or` of such operands to any depth, whose every temporal operator is a timed `eventually`, `always` or `until` with an upper end. Over the free-delay model `Skew` of the route admission tests (`first` at `t` in [0, 1] ms with `inflight` set by a fair coin; kept: `start` at 1 ms, then `right` at `t + 2` ms; lost: `left` at 2 ms; `late` is set by `right` and `left`), over every scheduler: `eventually[0 ms, 4 ms] (holds(c.inflight and not c.late) and eventually[0 ms, 1 ms] holds(c.late))` has minimum `0` (`t` in (0, 1)) and maximum `1/2` (`t` 0 or 1); `not (eventually[0 ms, 2 ms] holds(c.late))` has minimum `0` and maximum `1/2`; `eventually[0 ms, 1 ms] holds(c.inflight and c.phase = 1) implies eventually[0 ms, 1 ms] holds(c.late)` has value `1/2` under every scheduler. Each settles with the bound read at that extremum (`proved` at `probability <= 0.6` on the maximum `ExactValue{1/2}` where stated, `refuted` at `probability >= 0.4` on the minimum `0`), the certificate checker accepts the producer's certificate, and none settles `incomplete` with route-unavailable/region-mdp or `OtherFormula`. A formula with an unbounded, step-bounded or past operator, or a `release`, remains outside this criterion. | Test |

The Chain check also asserts that the six firing orders listed in the worked
example are represented as six outcome edges from the initial product key,
with probabilities and destination keys as listed; each edge has one delay
of 2 ms and an ordered identity-sequence label. Its replay witness has one
trace position for each identity in that sequence, at the same timestamp.
Changing any edge's probability or destination is rejected at the initial
product key and that edge label.

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-204-AC-41 | On a two-phase cycle with P true in A, A leaving after free d in (1,3], B leaving at exactly 1, both resetting the sole clock, delay-weighted extrema are 1/2 and 3/4, with accepted timed long-run certificates. At <=3/5 delay weighting refutes while unweighted and declared unit-reward weighting give 1/2 and prove. The minimum 1/2 has the feasible history realization of FR-920, not a literal enabled d=1 action. | Test |
| FR-204-AC-42 | Adding a schedulable zero-time no-op or a nonresetting query prevents establishing R; it is not silently omitted. A positive-time full-reset no-op remains a macro operation. An identity enabled only after waiting is scanned and can affect the result. Distinct live collection slots that collide in the existing canonical clock-key identity remain admitted and require the general route, without field aliases or a private slot encoding. | Test |
| FR-204-AC-43 | A current draw with two feasible posts retains both post choices; a boundary whose complete post law differs from the neighboring open cell remains a separate singleton. A changed collection shape/new clock/carry that leaves a next live age nonzero prevents R, even if every syntactically assigned clock resets. | Test |
| FR-204-AC-44 | A true-P lock or reachable operation-free flow-to-lock contributes 0; constant true/false terminal idle tails contribute 1/0. A nonterminal root with an optional idle tail prevents R. A strict invariant bound that time only approaches, with no operation enabled, is never made a locked endpoint, with or without other operations in the model. Under every scheduler a free identity's window may close unfired, so a source that cannot wait past an earlier free proposal while a free identity is still legal there is incomplete: no lock or payoff is derived from it and the claim stops route-unavailable. A stricter unproved classifier never fabricates a locked endpoint or a numerical answer. | Test |
| FR-204-AC-45 | An admitted free-delay weighted long-run subject for which neither R nor the verified observed-reset reduction is established stops with route-unavailable/region-mdp while its required general construction is unavailable for that claim, without Unsupported or an invented limit. Each existing clock/state/edge/storage/work/rational/policy-iteration limit and cancellation stops before a verdict at the actual interrupted phase. | Test |
| FR-204-AC-46 | The otherwise-valid two-phase model of AC-41 read on origin is eligible for R. Its on-each claim with an always-true guard, or a guard reached with probability below 1, remains admitted and stops with RouteUnavailableRegionMdp while its required general route is unavailable; neither the producer nor checker silently treats it as on-origin or emits Unsupported at source admission. | Test |

### Observed reset-position reduction

The engine MAY apply FSpec FR-725's `observed-reset-position/v1` reduction
when class R's remaining premises hold and the only failed full-reset premise
concerns unobserved ages. All source initial live clocks, including omitted
ones, SHALL be zero. The predicate remains clock independent, the reading is
on origin under Every without authored fairness, and every material operation
retains the bounded positive-delay premise. This does not erase an operation.

The first verified observed-reset implementation establishes the age-read
closure for required scalar clock declarations. Presence, union, collection
and inherited aggregate/carry bindings whose exact membership is not proved
SHALL retain the required general route; a conservative cap set is not a
replacement canonical mask. This is an implementation proof boundary, not a
restriction on admitted models or the required unrestricted construction.

The retained clock fields SHALL be exactly the least fixed point specified by
FSpec FR-725: seed every authored age reading and selectable clock-parameter
target (an unlisted range contributes every model clock field), then propagate
backward through every declared carry/collection-write dependency. Every
possible live slot of each retained field is retained in the existing owner
order. An optional conservative superset is not canonical. Each next live
retained age SHALL reset to zero at every actual operation. Complete nonclock
state, source operations, current draws, post choices, timing and held predicate
truth remain; an omitted age cannot affect their law or a retained age.

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-204-AC-48 | AC-41's two-phase cycle with a second unread live clock y left unreset has exact lower 1/2 and upper 3/4 under observed-reset-position/v1, with independently checked certificates. Adding an unread fully reset z retains exactly x, omitting both y and z. An observed unreset age still requires General; no actual no-op, draw or post choice is erased to establish this reduction. The existing reset-position/v1 full-source reset premise remains unchanged. | Test |

### Given-delay window acceptance

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-204-AC-47 | A single window opening after zero over given discrete delays is decided on the region route under every scheduler and under a workload, with an independently accepted certificate. A sole step at 3 ms leaves no position in [1 ms, 2 ms]: eventually and until there have value 0 and always has value 1. A workload completes its committed ordered race even when expiry during the drawn delay has already settled the residual; its decided terminal key retains the actual final post-state, and the draw itself creates no predicate position. An until whose left operand becomes false at a 1 ms operation before its right operand becomes true at a subsequent operation at the same time has value 0. Altering a certified value to its opposite is rejected. | Test |

### General initial-envelope construction

Outside the two reset reductions, EN-5 SHALL reconstruct FSpec FR-725's
`region-corner-envelope/v1` source product and certify the original initial
lower expected liminf or upper expected limsup through `corner-limit/v1`.
Rows describe the exact finite abstract product; they SHALL NOT assert a
constant concrete continuation value throughout an actual region. The source
construction retains every actual operation, complete current draw and causal
post choice, all live authenticated clock slots, original activation and
fairness, and the held actual-position predicate. Its closure follows only
nonempty strict source-law cells with original min/tie labels; endpoint ties
never replace the original race law. The full static LCD and backward carry
caps precede this construction. Accounting transitions introduce no source
position. FR-924 supplies independent elapsed and actual-observation progress.

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-204-AC-49 | From initial x=y=0, a setup after delta in (0,1) resets x alone and enters the alternating cycle down at y=1 resetting y, then up at x=1 resetting x. True residence is 1-delta and false residence delta, so concrete continuation values vary inside one ordinary region while the original initial lower/upper envelopes are exactly 0 and 1. Honest General certificates are independently accepted; forged bounds or missing reachable rows reject. | Test |
| FR-204-AC-50 | A cycle spends exactly 1 ms true before constructing a Timer at 4500 us, then exactly 1/2 ms false until its clock equals 5 ms and the sequence is cleared. Its exact lower and upper delay fractions are 2/3 on LCD2. Both source operations actually execute; the empty collection and fractional fresh reset cannot be treated as the static unreachable-constructor reduction. Altered scale or fresh source constant cannot retain acceptance. | Test |
| FR-204-AC-51 | At phase0, each 1 ms action a stays true and each b enters a 1 ms false excursion c before returning; strong fairness requires b. The upper fair initial envelope is 1, approached by finite positive-progress fair covers, without requiring a finite fair controller to attain 1. Its General certificate is accepted, and altered fairness or numerical rows reject. | Test |
| FR-204-AC-59 | On FSpec FR-725-AC-23's Given Send under the original workload, the phase-1 delay-weighted mean over `[0,5 ms]` is 3/5: its `<= 0.5` claim is refuted and its `<= 0.6` claim is proved, with independently accepted exact duration evidence. The concrete multi-grid reading and sampled estimate are also 3/5. The scale-2, quiescent-suffix, endpoint, lock and zero-weight cases of FSpec FR-725-AC-24 preserve their stated readings; no item is `Unsupported(TimedFormShape)` merely because its admitted weight is Delay. | Test |
| FR-204-AC-60 | The original unbounded mixed Overtake claim of FSpec FR-421-AC-10 retains maximum 1. While its region construction is unfinished, it returns exactly `Incomplete(RouteUnavailableRegionMdp)` with `RegionCause::MixedDelays`, never a generic unsupported result from an untimed candidate builder or an integer-grid proof. Original instancing and source admission precede this refusal; cancellation and actual setting-limited source/route work retain their original typed causes. The bounded mixed route remains independently decided. | Test |
| FR-204-AC-61 | Over the strict `Retx` (`send` guarded `x > 1 ms`), the region product of a plain deadline claim, a window claim, an expected elapsed time, an elapsed quantile and a labelled formula builds no state whose tail is `idle-ready` or `idle-delayed`, and an elapsed event claim over the same subject settles `not_yet`. | Test |
| FR-204-AC-62 | For digital and region products, two targets with the same model row but different clock/deadline or zone/monitor remainder are distinct product positions and each target is admitted before its post row is retained. A full-position hit keeps all incoming edge occurrences; a denied miss leaves no post row or partial edge. Existing directional zone coverage may subsume a candidate only in its defined direction and preserves its prior representative and search meaning. | Test |
| FR-204-AC-63 | For the FR-249 task consumer, timed ordering survives shared row admission: a later-enqueued event with an earlier absolute time is processed first, and reversing equal-time producer arrival order preserves FR-249's earliest-miss, steps, task and job priority. Distinct edge occurrences and their timed labels remain available to that consumer. | Test |

## Worked example: given delays racing under weights

`Trio` (`time dense unit ms`) has `phase` (`Idle` or `Done`) and the flags
`a`, `b` and `c`; the operations `A`, `B` and `C` are each guarded by
`phase = Idle` under the time invariant `x <= 3 ms` while `Idle`, set `Done`
and respectively `a`, `b` and `c`, and declare
`delay Trio::A ~ discrete { 1 ms: 1, 2 ms: 1 };`,
`delay Trio::B ~ discrete { 2 ms: 1, 3 ms: 1 };` and
`delay Trio::C ~ discrete { 2 ms: 1, 3 ms: 3 };`. The workload `Skew`
weights `A` 1, `B` 2 and `C` 3. Of the eight draws, four have `A` drawing 1
and win with no tie, `(2, 3, 3)` has `A` alone at 2 ms, `(2, 2, 3)` and
`(2, 3, 2)` are two-way ties and `(2, 2, 2)` the three-way tie. Each edge is
labelled `Identity(A)`, the first racing identity in canonical order
(FR-196). A checker that breaks each tie evenly gets `11/96`, `5/96` and
`5/6` for the `b`, `c` and `a` claims, and refutes all three; one that takes
the first tied identity in canonical order gets `0`, `0` and `1`.

The derivation. A tied
racer wins first with its weight over the tied weights; each draw's
probability is the product of the three conditioned probabilities
(`A` 1/2 at 1 or 2; `B` 1/2 at 2 or 3; `C` 1/4 at 2, 3/4 at 3). Masses are in
units of `1/192`.

| Draw `(a, b, c)` | Probability | Race | `A` wins | `B` wins | `C` wins |
|---|---|---|---|---|---|
| `(1, 2, 2)`, `(1, 2, 3)`, `(1, 3, 2)`, `(1, 3, 3)` | `1/16 + 3/16 + 1/16 + 3/16 = 1/2` (96) | `A` alone at 1 ms | 96 | 0 | 0 |
| `(2, 3, 3)` | `3/16` (36) | `A` alone at 2 ms | 36 | 0 | 0 |
| `(2, 2, 3)` | `3/16` (36) | two-way tie `A`, `B` at 2 ms, weights 1 and 2 | 12 | 24 | 0 |
| `(2, 3, 2)` | `1/16` (12) | two-way tie `A`, `C` at 2 ms, weights 1 and 3 | 3 | 0 | 9 |
| `(2, 2, 2)` | `1/16` (12) | three-way tie at 2 ms, weights 1, 2, 3 over 6 | 2 | 4 | 6 |
| Total | `1` (192) | | 149 | 28 | 15 |

Totals: `A` `149/192`, `B` `28/192 = 7/48`, `C` `15/192 = 5/64`, and
`149 + 28 + 15 = 192`. `A` wins at 1 ms with `96/192 = 1/2` and at 2 ms with
`53/192`. The exact values of the claims are `P(b) = 7/48`, `P(c) = 5/64`,
`P(a) = 149/192` over the window `[0 ms, 3 ms]` the claim uses (all of
`A`'s mass is by 2 ms, so `[0 ms, 2 ms]` gives the same) and
`P(a) = 1/2` over `[0 ms, 1 ms]`. Breaking ties
evenly changes the three tie rows to `A`/`B` 18/18, `A`/`C` 6/6 and
`A`/`B`/`C` 4/4/4, giving `A` 160, `B` 22, `C` 10 (of 192), so `P(b) = 11/96`,
`P(c) = 5/96`: with `0.13` and `0.07` the even checker refutes what the
weights prove. Ties by canonical order give `A` 192, `B` 0, `C` 0.

The without-replacement orders give the winner marginals above: for the
three-way tie `A` first is `1/6`, `B` first `1/3` and `C` first `1/2`, and the
second pick is weighted over the remaining two (`ABC` `1/6 · 2/5 = 1/15`,
`ACB` `1/6 · 3/5 = 1/10`, `BAC` `1/3 · 1/4 = 1/12`, `BCA` `1/3 · 3/4 = 1/4`,
`CAB` `1/2 · 1/3 = 1/6`, `CBA` `1/2 · 2/3 = 1/3`; total 1). Each operation
sets `Done`, so only the first is enabled at its turn. `A`, `B` and `C` are
three distinct operations of one identity each, so no operation's weight is
shared among tied identities here; AC-19 covers that case and AC-20 covers
the picks after the first.

The `t.b` certificates of AC-18 are `Exact` documents. Their Bellman equality
fails at the initial state, where the rebuilt successors weight the ties by
`Skew` (value `7/48`) and the document says `11/96` or `0`; every state after
the race has `phase = Done` and no race, so the initial state is the first
failing key. A `Lower` or value-bounds document with `11/96` or `0` would
satisfy its lower inequality, and meets FR-201's `ThresholdMissed` against
`0.13` instead; AC-18 is stated for the `Exact` kind only.

## Worked example: an operation's weight shared among its identities

Model `Pair` (`time dense unit ms`) has `phase` (`Idle` or `Done`), a
population of two `Node` objects `n1` and `n2` each with `hit`, and the flag
`g`. The operation `Node::fire` has one identity per object (`F1` for `n1`,
`F2` for `n2`), guarded by `phase = Idle`, setting `Done` and its object's
`hit`, with `delay Pair::Node::fire ~ discrete { 2 ms: 1 };` for each identity; the
operation `G` is guarded by `phase = Idle`, sets `Done` and `g`, with
`delay Pair::G ~ discrete { 2 ms: 1, 3 ms: 1 };`. The invariant is
`x <= 3 ms` while `Idle`. The workload `Share` weights `fire` 4 and `G` 1.
ADR-026 SD-3 orders the tied identities by the operation weights and then
uniformly within an operation, so the weight of `fire` is divided between
its two tied identities: `F1` and `F2` carry 2 each against `G` 1 when all
three tie, and 2 each between themselves when `G` draws 3 ms.

| `G` draw | Probability | Race | `F1` wins | `F2` wins | `G` wins |
|---|---|---|---|---|---|
| 2 ms | `1/2` | three-way tie at 2 ms, weights 2, 2, 1 over 5 | `1/2 · 2/5 = 1/5` | `1/5` | `1/2 · 1/5 = 1/10` |
| 3 ms | `1/2` | `F1`, `F2` tie at 2 ms, weights 2, 2 | `1/2 · 1/2 = 1/4` | `1/4` | 0 |
| Total | `1` | | `1/5 + 1/4 = 9/20` | `9/20` | `1/10` |

`9/20 + 9/20 + 1/10 = 9/20 + 9/20 + 2/20 = 20/20`. All three edges are at
2 ms. A checker that gives each of `F1` and `F2` the whole weight 4 (the
operation's weight not divided) gets `F1` `4/9` for the `G` draw 2 row, so
`F1` wins `1/2 · 4/9 + 1/4 = 2/9 + 1/4 = 8/36 + 9/36 = 17/36` and `G` wins
`1/2 · 1/9 = 1/18`. A checker that ties evenly gets `F1` `1/2 · 1/3 + 1/4 =
1/6 + 1/4 = 5/12` and `G` `1/6`. Over 180, `9/20 = 81`, `17/36 = 85` and
`5/12 = 75`. Against the threshold `0.45 = 9/20`, the claim `>= 0.45` holds
at 81 and 85 and fails at 75, and the claim `<= 0.45` holds at 81 and 75 and
fails at 85, so the pair holds only at the exact value. The `G` edge mass is
`1/10` (exact), `1/18` undivided and `1/6` even.

QSL-2984 resolves subsequent picks: each identity begins with its operation's
weight divided by the number of that operation's identities in the original
Ready inventory, and the picked identity's share is removed. A still-enabled
sibling retains only its original divided share. PM-2's zero fallback
uses the same denominator with numerator 1 when no enabled remaining due
identity has positive weight, even if a positive identity is present outside
the minimum tie. In this worked example every due operation contributes all its original
identities, so its positive-weight values remain unchanged.

## Worked example: picks after the first

Model `Chain` (`time dense unit ms`) has the counter `n` (`Int[0, 3]`, initially
0) and `last` (`None`, `X`, `Y` or `Z`, initially `None`), and the flags `x`,
`y`, `z`. The operations `X`, `Y` and `Z` are guarded by `not x`, `not y` and
`not z` respectively (no shared guard), each sets its flag, increments `n` and
sets `last` to its own name, and each declares `delay Chain::X ~ discrete { 2 ms: 1 };`
(and the same for `Y` and `Z`). All three tie at 2 ms with certainty, the
model delays once and takes them in the drawn order at that instant, each
still enabled at its turn, so all three fire and `last` is the final one of
the order. The workload `Order` weights `X` 1, `Y` 2 and `Z` 3. The order is
drawn without replacement:

| Order | Probability | `last` |
|---|---|---|
| `XYZ` | `1/6 · 2/5 = 1/15` | `Z` |
| `XZY` | `1/6 · 3/5 = 1/10` | `Y` |
| `YXZ` | `1/3 · 1/4 = 1/12` | `Z` |
| `YZX` | `1/3 · 3/4 = 1/4` | `X` |
| `ZXY` | `1/2 · 1/3 = 1/6` | `Y` |
| `ZYX` | `1/2 · 2/3 = 1/3` | `X` |

Over 60: `4 + 6 + 5 + 15 + 10 + 20 = 60`. `P(last = X) = 1/4 + 1/3 = 7/12`,
`P(last = Y) = 1/10 + 1/6 = 3/30 + 5/30 = 4/15` and
`P(last = Z) = 1/15 + 1/12 = 4/60 + 5/60 = 3/20`; over 60 these are 35, 16 and
9, total 60. A checker that weights the first pick only and takes the rest in
canonical order gets `XYZ` `1/6`, `YXZ` `1/3` and `ZXY` `1/2`, so `last = X`
`0`, `Y` `1/2` and `Z` `1/2`. A checker that orders evenly gets `1/3` each. A
checker that takes canonical order gets `last = Z` with 1. The claims hold
only at the exact values: `probability >= 0.58 [eventually[0 ms, 3 ms]
holds(c.n = 3 and c.last = X)]` (`7/12 = 0.5833`) refutes under all three
wrong rules (`0`, `1/3`, `0`), and `probability <= 0.2 [eventually[0 ms,
3 ms] holds(c.n = 3 and c.last = Z)]` (`3/20 = 0.15`) refutes under all
three (`1/2`, `1/3`, `1`).

QSL-2983 resolves the product representation: each ordered tie outcome is one
product edge, while replay exposes one trace position per firing identity at
the shared instant. A certificate rejection is located at the source product
key and the complete ordered edge label.

## Worked example: pointwise values

The values of AC-21 are derived by hand from the FSpec FR-416 text alone
(QSL-3324), never from engine output. The rules used:

- R1. Positions are the initial state at time 0, the post-state of each
  discrete step at its time stamp, and the terminal stutter positions of an
  idle tail; a delay is not a position (ADR-026 TS-3, FR-196).
- R2. A behaviour may end its discrete steps only at a quiescent state, one
  where no time invariant applies and which is not urgent; it then continues
  with stutter positions, each after a positive delay of any length, every
  such choice an admitted behaviour (FSpec FR-416 "Idle tail", ADR-026
  TS-5). Over every scheduler these choices are the scheduler's, so the
  minimum and maximum range over them.
- R3. `eventually_I p` holds at position `i` when some position `j >= i` has
  `τ_j − τ_i` in `I` and `p` at `j`; `p until_I q` when some such `j` has `q`
  and every `k` with `i <= k < j` has `p`; `always_I p` holds when every
  position `j >= i` with `τ_j − τ_i` in `I` has `p`, so it holds vacuously
  when no position has such a time stamp. Interval ends are inclusive here.
  An `on origin` claim is read at position 0.

**`Retx`** (ADR-028 §15.5, the `digital_clocks` fixture: `late` is
`delivered`). `delivered` is false and `x` is 0 initially; `send(lost)` is
guarded by `not delivered and x >= 1 ms` and sets `delivered = not lost` and
`x = 0`; `lost` is `true` with probability `1/10`; the time invariant
`x <= 2 ms` applies while `not delivered`. Write `D` for `delivered`.

- Before delivery the invariant applies, so no behaviour ends there (R2):
  attempts come at time stamps `t1 < t2 < …` with `t1` in `[1, 2]` and each
  gap in `[1, 2]`; at most one attempt has a given time stamp. Each attempt
  is a position, with `D` false when lost.
- After the delivery at `T` no operation is enabled and no invariant applies,
  so the state is quiescent: the positions after `T` are stutter positions
  with `D` true at time stamps the scheduler chooses (R2). `D` is false at
  every position before `T` and true at every position from `T` on.
- Attempts with time stamp at most `s`: at most `⌊s⌋` (all gaps 1, starting
  at 1) and at least `⌊s/2⌋` (all gaps 2, starting at 2). By 4 ms: between 2
  and 4; by 2 ms: between 1 and 2.

1. `eventually[1 ms, 4 ms] D`. A position with `D` and time stamp in
   `[1, 4]` exists exactly when `T <= 4` (every attempt is at 1 ms or
   later, and a stutter at most 4 ms needs `T` below it). The scheduler
   minimizing takes two attempts by 4 ms (at 2 and 4): `1 − (1/10)^2 =
   99/100`. The maximizer takes four (at 1, 2, 3, 4): `1 − (1/10)^4 =
   9999/10000`.
2. `always[0 ms, 4 ms] D`. Position 0 has time stamp 0 and `D` false: value
   `0` on every behaviour.
3. `(not D) until[1 ms, 4 ms] D`. The only candidate `j` is the delivery
   position (every earlier position has `not D`; a stutter `j` would have the
   delivery position, with `D`, among the `k`). It qualifies exactly when
   `T <= 4`: minimum `99/100`, maximum `9999/10000`, as in 1.
4. `eventually[0 ms, 4 ms] always[1 ms, 1 ms] D`. Some position `i` with
   `τ_i <= 4` must have `D` at every position at `τ_i + 1`. The formula is
   false only when every such `i` has a position at `τ_i + 1` with `D`
   false. Positions with `D` false are position 0 and lost attempts, so
   falsity needs a lost attempt at 1 (for position 0), then at 2, 3, 4 and 5
   (for the attempts at 1, 2, 3 and 4, each of time stamp at most 4); a
   delivery at `T <= 4` gives an `i` (the delivery) whose later positions
   all have `D`, and a delivery at 5 makes the attempt at 4 such an `i`. The
   gaps of 1 are admitted, so the minimizer attempts at 1, 2, 3, 4 and 5 and
   the formula is false exactly when all five are lost: minimum
   `1 − (1/10)^5 = 99999/100000`. The maximizer attempts first at 2: no
   position has time stamp 1, so `always[1 ms, 1 ms] D` holds vacuously at
   position 0, and the maximum is `1`.
5. `always[0 ms, 4 ms] eventually[2 ms, 2 ms] D`. Position 0 needs a position
   with `D` at exactly 2 ms, so `T <= 2`. Minimum: attempt at 1; if
   delivered, place the first stutter at 3 ms; if lost, attempt next at
   3 ms. No position with `D` has time stamp 2, so the formula is false on
   every behaviour: minimum `0`. Maximum: at most two attempts by 2 ms, so
   `P(T <= 2) <= 1 − (1/10)^2 = 99/100`; it is attained by attempting at 1
   and, after a loss, at 2, then placing stutters at every whole millisecond
   from `T + 1` to 6 ms: each position at time stamp `τ <= 4` (0, a lost
   attempt at 1, the delivery, the stutters) then has a position with `D` at
   `τ + 2 <= 6`. Maximum `99/100`.

Every extremal choice in items 1 to 5 has integer time stamps, so the values
above are dense values that integer time stamps attain; items 6 and 7 show
forms where integer time stamps do not attain them, which is why every such
form is decided over the region MDP (Admission "Route").

6. **`Retx`, `always[0 ms, 4 ms] always[2 ms, 2 ms] holds(false)`.** The
   formula holds on a behaviour exactly when no two positions `i < j` have
   `τ_i <= 4` and `τ_j − τ_i = 2` (the inner `always` is vacuous only when no
   position is 2 ms after `i`).
   - Minimum `0`: the first attempt at 2 ms puts a position 2 ms after
     position 0, whether it is lost or delivered.
   - Maximum `1` (dense): attempt at 1.1, 2.2, 3.3, … ms (every gap 1.1 ms,
     inside `[1, 2]`) until delivery, then place the first stutter 10 ms
     after the delivery and later ones 10 ms apart. Differences between
     attempts and position 0 are multiples of 1.1 ms, never 2 ms; every
     stutter is after 11 ms, so it is no position `j` for an `i` with
     `τ_i <= 4` (`τ_i + 2 <= 6`) and no position `i` itself. Every outcome
     satisfies the formula.
   - The digital MDP's maximum is `9/10`: position 0 excludes a position at
     2 ms, so the first attempt is at 1; if it is lost (`1/10`) the next is at
     2 or 3 ms, 2 ms after position 0 or after the attempt at 1, so the
     formula fails; if it is delivered, stutters from 4 ms on (avoiding 2, 3
     and 6) satisfy it.
7. **`Gap`, `always[1 ms, 2 ms] holds(false)`.** `Gap` (`time dense unit ms`)
   has one object `c` with `phase` (0, 1 or 2, initially 0) and clock `x`
   (initially 0). `a` is guarded by `phase = 0` and sets `phase = 1` and
   `x = 0`; `b` is guarded by `phase = 1 and x >= 2 ms` and sets
   `phase = 2`; the time invariants are `x <= 1 ms` while `phase = 0` and
   `x <= 2 ms` while `phase = 1`. Every constraint is closed and no
   operation declares a delay. `a` happens at a time `s` in `[0, 1]` of the
   scheduler's choice and `b` at exactly `s + 2`; phase 2 is quiescent, and
   its stutters come after `s + 2`. The formula holds exactly when no
   position has a time stamp in `[1, 2]`.
   - Minimum `0`: `s = 0` puts `b` at 2 ms.
   - Maximum `1` (dense): `s` strictly between 0 and 1 puts `a` before 1 ms
     and `b` after 2 ms.
   - The digital MDP's maximum is `0`: `s` is 0 or 1, putting `b` at 2 ms or
     `a` at 1 ms. On the digital route `probability <= 0.5` would be proved
     although the dense maximum is 1.

**`Step`** (`time dense unit ms`; the fixture of QSL-3324's evidence). One
object `c` with `phase` (initially 0), `late` (initially false) and clock
`x` (initially 0). `step` is guarded by `phase = 0 and x >= 3 ms` and sets
`phase = 1` and `late = true`; the time invariant `x <= 3 ms` applies while
`phase = 0`. While `phase = 0` the invariant applies, so no behaviour ends
there (R2) and `step` happens at exactly 3 ms. Its post-state is quiescent.
The positions are position 0 at 0 ms (`late` false), the `step` post-state
at 3 ms (`late` true) and stutter positions after 3 ms (`late` true). In the
drawn variant `step` is guarded by `phase = 0` only and declares
`delay M::Call::step ~ discrete { 3 ms: 1 };`: the draw is 3 ms with
probability 1, inside the window `[0, 3]` the invariant leaves, so the
positions are the same. No position has a time stamp in `[1, 2]`.

- `eventually[1 ms, 2 ms] not late`: no position in `[1, 2]`; value `0`.
- `always[1 ms, 2 ms] late`: no position in `[1, 2]`, vacuous; value `1`.
- `always[0 ms, 0 ms] eventually[2 ms, 2 ms] not late`: the only position at
  0 ms is position 0, and no position is at 2 ms; value `0`.
- The drawn variant's `always[0 ms, 0 ms] eventually[2 ms, 2 ms] late`: the
  same positions; value `0`.

## Rulings

Lead rulings of 2026-11-04 on the post-draw choice (QSL-1667), relayed from
the FSL plan lead (not an owner answer; Peter may veto). Each row is decided;
the last column names the fact that reopens it.

| Question | Ruling | Reason | Reopen when |
| --- | --- | --- | --- |
| How the post-draw choice is represented | As the MDP action `FreeDelays` (FR-196) at the pre-draw state, one action per function from given vectors to free assignments as the semantic choice set, built and evaluated row by row (FR-196), not as an intermediate chance-then-decision state with a new ProductKey member. | ADR-026 SD-3 names the choice; the factorization in Behavior shows the action form has the value of ADR-028 SCH-2's intermediate-state form for every objective EN-5 decides, so no new ProductKey tag is needed. | An objective whose one-step operator is not linear in the successor distribution is admitted at a mixed race; then a pending given-draw ProductKey member with canonical bytes replaces the row-factored operator. The built size is `s · w^k` row choices either way, so size is no reason to reopen. |
| Which free identities a row covers | Every free racing identity at the state; a row naming a subset refuses. Each `FreeDelays` action assigns one delay to every free identity for every given-delay vector. A mixed race has one row per given-delay vector; an all-free race has one row for the empty given-delay vector, with probability 1. The scheduler chooses the free delays; workload weights order only identities tied at the minimum, without replacement, and assign no probability to identities whose chosen delays differ. | SD-3 resolves all racing delays together and advances once by the least delay; workload weights only order identities tied at that minimum. The all-free case is the same row-factored action as the mixed case with an empty given-delay vector. | SD-3 is amended to let a workload exclude free identities from a race or assign probability to distinct free-delay outcomes. |
| Witness types in scope | `WitnessScheduler` and `WitnessEntry` (FR-202) are specified here; FR-202's separate `WitnessChoice` wrapper is removed, the choice is FR-196's `ProductAction`, of which `FreeDelays` is a member (author decision under this ruling). | One closed choice type gives one canonical body for the product edge, the witness entry and the certificate policy; a second enum with a second `free-delays` spelling would duplicate it. | A witness choice is needed that is not a product action. |

## Dependencies

- The post-draw `FreeDelays` action (AC-6 to AC-12) is implemented under
  QSL-1667, in the lane of the EN-5 provider ticket QSL-1498. That change
  replaces the mixed-state `WorkloadResolve` path in the digital product in
  the same PR; it is not a Layer 4 deletion-table unit.
- ADR-028 TA-1 to TA-7, TA-1a, RU-6, XV-4; ADR-026 TS-1, TS-2, TS-4, CK-4,
  CK-7, SD-1, SD-3, SD-4, CT-1, CT-3, EZ-10 (on its own draft branch).
- [FR-196](FR-196-build-the-probabilistic-product.md),
  [FR-197](FR-197-decide-finite-horizon-forms-by-exact-backward-induction.md),
  [FR-198](FR-198-decide-unbounded-reachability-and-expected-rewards.md),
  [FR-202](FR-202-replay-a-probabilistic-witness.md).

## References

- FSpec half, which owns the digital route's semantics: FSpec FR-421
  (Linear STD-139), with FR-420's given and free delays.
- ADR-026 (timed subjects, delay distributions and the race) is on its own
  draft branch: Linear QSL-373.
- Owning ticket: Linear QSL-371.
