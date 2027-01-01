---
id: FR-239
title: "Check a timed claim by symbolic zone search (EN-6)"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-026
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-026
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-014
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-018
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-075
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-101
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-126
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-231
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-232
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-234
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-238
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-249
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-255
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-331
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-364
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-415
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-418
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-419
    type: depends_on
---
# FR-239: Check a timed claim by symbolic zone search (EN-6)

## Description

FSL's native zone engine EN-6, module `zone_check` in layer A, crate
`fsl-analyze` (ADR-026 EZ-1), SHALL decide a timed
item over a timed subject by a passed/waiting search of symbolic states
`(s, q, Z)` (discrete state, claim-automaton state, zone), with
coverage by the aLU simulation, under caller-set budgets (ADR-026 EZ-1,
EZ-3 to EZ-5). It sits beside ADR-018's `model_check`, outside the
qualified core, runs at stage S6c over E10, and registers a provider
manifest advertising (`temporal-satisfaction`, `bounded`) and
(`temporal-satisfaction`, `unbounded`) for timed subjects. It decides TT-1
to TT-4, the deadlock-freedom item and the time-lock-freedom item, and
returns a counterexample (FR-241) or a certificate (FR-244).

## Use case

A verification operator requests a timed safety claim over a model with
real-valued clocks. The engine explores every reachable symbolic state
under a finite abstraction, proves the claim with a certificate, refutes
it with a concrete counterexample, or names the budget it reached. Two
runs with the same subject, item and budgets give the same outcome.

## Inputs

```rust
pub struct ZoneCheckRequest<'a> {
    pub subject: TimedSubject<'a>,          // FR-231 model or FR-249 task product
    pub item: ZoneCheckItem<'a>,            // Clause | DeadlockFreedom | TimeLockFreedom
    pub limits: ZoneCheckLimits,
}

pub enum TimedSubject<'a> {
    Model(ModelSubject<'a>),
    TaskAutomaton(TaskAutomatonSubject<'a>),
}

pub struct ZoneCheckLimits {
    pub max_symbolic_states: u64,   // default 1_048_576 (2^20)
        pub max_symbolic_transitions: u64, // retained symbolic edges; default 16_777_216 (2^24)
    pub max_automaton_states: u64,  // default 1_048_576 (2^20)
    pub max_zone_bytes: u64,        // default 1_073_741_824 (2^30)
}

pub fn check_timed_model(
    request: ZoneCheckRequest<'_>,
        cancel: &Cancel,                 // FR-276
) -> Result<ZoneCheckOutcome, ModelCheckRefusal>;
```

Cancellation reaches the engine through FR-276's `Cancel` handle, which
the caller owns.

## Outputs

`ZoneCheckOutcome` is one of `Holds(ZoneCertificate)`,
`Violated(TemporalCounterexample)`,
`Undecided(InconclusiveCause)` or `Stopped(IncompleteCause,
ZoneCheckLimit)`, each with the run's statistics: symbolic states, retained
edges, automaton states and stored zone bytes.

## Behavior

### Symbolic states and successors

- The initial symbolic state SHALL be the zero valuation of the present clocks (an absent or dropped clock is unconstrained, FR-230), let time elapse
  unless `s0` is urgent, intersected with `s0`'s time invariants, paired
  with the claim automaton's initial state.
- The successor by transition identity `t` SHALL intersect `Z` with one
  convex part of `t`'s guard, apply the resets, intersect with the target's
  time invariants, let time elapse unless the target is urgent, and
  intersect with the time invariants again. A guard with several convex
  parts SHALL give one successor per part. An empty zone SHALL give no
  successor.
- Transition identities and their discrete successors SHALL come from
  FR-120's successor relation, in FR-101 canonical transition order.
- **Task-automaton integration.** For `TaskAutomaton(subject)`, EN-6 SHALL
  obtain the product and successor relation from FR-249. FSpec FR-419 and
  FR-415 define the product and transition semantics. FSL SHALL preserve the
  checked product identity when constructing the search graph and shall not
  reinterpret task/job identity, demand, release, mode-change or
  bounded-subtraction rules.
- **Exact and bounded task search.** For the exact task-product class
  admitted by FSpec FR-418, EN-6 SHALL submit the complete refined product to
  the independent certificate checker and return `Holds` only if it accepts.
  Products outside that gate, including variable demand and mixed-criticality
  changes, remain admitted for sound bounded search. A concrete miss is a
  candidate until FR-237 replays it and FSpec FR-364 accepts its required
  time-divergent continuation. Queue overflow alone SHALL never refute.
- If bounded concrete task exploration reaches an effective resource limit
  before a complete proof or replayed refutation, EN-6 SHALL return `Stopped`
  with FSpec FR-331 `task_search` evidence. The FSpec FR-331 reader owns
  evidence validation; this requirement does not define a frontier record or
  allow bounded evidence to settle `Holds`. Exhaustion of the exact proof
  pass or certificate checker's `max_check_work` instead returns FSpec
  FR-418's typed `incomplete` / `limit-reached` naming the effective bound
  and `zone_check.max_check_work`, never `Holds`.

### Abstraction

- For each clock and discrete state, the engine SHALL compute lower and
  upper bounds `L` and `U` from the constants compared with that clock in
  the model and the claim automaton, by static analysis.
- The engine SHALL store zones unextrapolated and SHALL treat a new symbolic
  state as covered when a stored state with equal `s` and `q` has a zone
  whose aLU abstraction includes the new zone.
- This aLU rule remains the ordinary model-subject abstraction. For task
  products, EN-6 SHALL use the refined-region method and gate specified by
  FSpec FR-415 and FR-418; it SHALL NOT infer completeness for those products
  from the ordinary diagonal-free aLU argument. The FSpec certificate reader
  owns the independent coverage check.

### Search

- The engine SHALL explore breadth-first in canonical transition order. A
  covered symbolic state SHALL not be explored, and its covering edge SHALL
  be retained. Retained edges form the symbolic graph that FR-240 and
  FR-244 read.
- A `TimedInvariant` or `BoundedWindow` item whose claim declares no
  fairness, or a deadlock-freedom item, SHALL be decided by this search,
  with the admitted-behaviour checks below; a violation SHALL end the search
  and be concretized by FR-241. A claim that declares a fairness SHALL be
  decided on FR-240's liveness product, whatever its form, since this search
  reads no fairness. A TT-1 or TT-2 claim so decided SHALL keep a selected
  symmetry (FR-159): the engine SHALL check one instance of each orbit
  (FR-151) on that instance's product, explored unreduced, and a proof
  SHALL be reduced and carry no certificate (FR-160).
- **Admitted behaviour.** A violating symbolic state SHALL end the search
  only when some point of its violating set has a time-divergent
  continuation, which the engine SHALL check on the forward closure of
  that point by FR-240's test (a quiescent state or a time-divergent SCC is
  reachable). When no point has one, the violation lies only on
  time-locked states, holds vacuously (ADR-026 TD-1, TV-1), the search
  SHALL keep its violating part for the certificate as a `locked` node
  (FR-244), and the search SHALL continue; the time-lock-freedom item reports the time-lock.
- EN-6 SHALL decide every item it receives by this search; it SHALL never
  digitize (ADR-026 EZ-10).
- **Budgets.** When a count would exceed `max_symbolic_states`,
  `max_symbolic_transitions`, `max_automaton_states` or `max_zone_bytes`, the engine
  SHALL stop and return `Stopped(LimitReached, limit)` naming the limit, its
  value and its setting. When the `Cancel` handle is cancelled, it SHALL
  return `Stopped(Cancelled, …)`.
- **Covered states and budgets.** A covered symbolic state is not stored, so
  it SHALL count against neither `max_symbolic_states` nor `max_zone_bytes`.
  A search whose stored states fill either bound exactly SHALL accept each
  further covered state, and SHALL stop only at a state it would have to
  store. The coverage test therefore precedes counting or reserving the state.
- **Budget sources.** EN-6's bounds SHALL take the caller's `zone_check.*`
  values, otherwise the FR-255 defaults of those settings, and SHALL never
  take the value or the default of a `model_check.*` setting. A timed item's
  own `temporal.limits.max_states` and `max_transitions` bound its symbolic
  states and symbolic edges; its `max_check_work` is the discrete search-visit bound. The
  task-product proof pass and independent checker share the published
  `zone_check.max_check_work` default of 10000000 search visits; an explicit
  positive admitted bound is used as supplied, including a bound above the
  default (FSpec FR-461). This bound is independent of concrete task-product
  expansion. A bound
  stated both by an item member and by the caller's `zone_check.*` setting is
  refused as FR-255 states. On an item that reads no timed model these
  members bound its own engine and state no `zone_check.*` setting.
- **Liveness visit count.** An explicit `zone_check.max_check_work` bound from
  the caller or item SHALL also bound the liveness product before
  certification or replay. Its counter is shared by the claim and
  admission products across all instances. Count one visit for each expanded
  vertex, idle check, guard part, proposed vertex and coverage comparison,
  polling the original request's cancellation handle before those operations.
  The product and the independent certificate checker each measure their own
  visits against the supplied bound. Without a supplied
  bound the product uses the published symbolic budgets and cancellation,
  and the checker keeps its published visit bound.
- **Task-product symbolic pass.** The symbolic pass over a task product SHALL
  count each symbolic state and transition against its search bound, reserve
  each stored zone byte and retained byte (`analysis.retained_bytes`) before
  storing it, count each distinct discrete task location against
  `zone_check.max_automaton_states`, and count each search visit against
  `zone_check.max_check_work`. A reached bound returns a typed stop naming the
  setting, bound and needed amount before the denied state, transition or
  storage is admitted.
- If an atom of the claim evaluates `Undefined` at a point of a symbolic
  state the search creates, no fairness is declared, and that point has a
  time-divergent continuation, then the engine SHALL end the search with
  `Violated` at the first such symbolic state in canonical breadth-first
  order, concretized by FR-241 to such a point, with `kind:
  UndefinedEvaluation{where, cause}`, `where` naming the position, its
  time stamp, the discrete state key, the clock valuation and the
  expression's locus (ADR-026 TV-1, ADR-018 UE-1). An undefined position
  SHALL rank like any other violation.
- Under a declared fairness, an `Undefined` reading refutes only when an
  admitted behaviour, time-divergent and fair (FSpec FR-161, FR-416),
  passes through it. FR-240's product SHALL enter the point as an undefined
  position, which reads no claim automaton state, is in every automaton
  acceptance set and keeps taking the model's steps. The engine SHALL
  return that `Violated` exactly when a fair component lies past such a
  position, with the prefix of a fair behaviour up to it, ahead of any
  violating cycle.
- An expansion that stops on an undecided contract conjunction SHALL return
  `Undecided(UndecidedSuccessor)`; a subject with no initial state,
  `Undecided(NoInitialState)`.
- **Undecided nodes in one search.** Within one search, a node whose
  expansion or reading ends `Undecided(UndecidedSuccessor)` or
  `Undecided(InsufficientData)` SHALL stay unexpanded, and the search SHALL
  keep the first such cause in breadth-first order and go on. A violation a
  later node gives SHALL end the search with `Violated`. When no violation
  is found, the search SHALL end `Undecided` with the kept first cause and
  never `Holds`. `Undecided(LassoNotConcretized)`,
  `Undecided(NoAdmittedBehaviour)` and `Undecided(DeadlockAfterDelay)` SHALL
  end the search with their own cause as they do without a node of that kind.
  This rule applies to a clause and to the deadlock-freedom item, whose
  search judges each node alone; the time-lock-freedom item and the
  liveness product read the whole graph and end at such a node.

### Instances and orbits

- A clause's instances SHALL be those of FR-125 in canonical instance order.
  Without a selected symmetry, one search SHALL hold every instance, each
  with its own monitor state, and the rule of "Undecided nodes in one
  search" is its combination of instances. With a selected symmetry
  (FSpec FR-430, FR-151 "Instances"), EN-6 SHALL run one search for each
  orbit of the `over` binding in the order of its first member in the
  instance order, bound to that first member and run under its stabiliser,
  and SHALL combine the searches as FR-126 "TP-4 items" and FSpec FR-361
  "Instancing" state for bindings: a refuted orbit refutes the item and ends
  the combination; an orbit that ends `Undecided(..)` or on
  `max_automaton_states` does not end it, and the next orbit is decided; a
  run-level end ends it, and after an earlier orbit that is not proved gives
  that orbit's outcome (otherwise its own); otherwise the first orbit that is
  not proved gives the outcome, and the item holds reduced only when every
  orbit is proved.
- The run-level ends SHALL be `max_symbolic_states`,
  `max_symbolic_transitions`, `max_zone_bytes`, `max_clocks` and cancellation.
  `max_symbolic_states`, `max_symbolic_transitions` and `max_zone_bytes` SHALL
  each be one cumulative count for the item's whole run, including every
  orbit's search and its divergence checks. `max_clocks` is a property of
  the subject, the same for every orbit. `max_automaton_states` SHALL count
  the automaton states of one orbit's search and end only that orbit. A
  cancellation SHALL give `Stopped(Cancelled, …)` whatever an earlier orbit
  gave.
- An unbounded population root SHALL refuse `RequiresBound` before any
  state is explored, as FR-126 states.
- **Vacuity.** Before returning `Holds`, the engine SHALL check that some
  initial symbolic state reaches a quiescent state or a fair time-divergent
  cycle (FR-240 "Vacuity"); when none does, it SHALL return
  `Undecided(NoAdmittedBehaviour)` (ADR-026 TD-6). With no fairness
  declared, every time-divergent SCC of the retained graph is fair. With a
  fairness declared, the check SHALL precede the claim's products, so no
  position of a subject with no fair behaviour, an undefined one included,
  refutes.
- A run that completes with no violation and passes the vacuity check SHALL
  return `Holds` with the certificate FR-244 builds from the retained
  graph, including its `admitted` path.

### Determinism

- The outcome, counterexample and certificate SHALL be functions of the
  subject, the item and the limits.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-239-AC-1 | Over `Rpc` with `T = 4 ms`, `NoLateReply` (under `model-steps`, read over the timed subject) returns `Holds` with a certificate; with `T = 3 ms` it returns `Violated` at `trace_position` 3. The deadlock-freedom item returns `Holds` under both values. | Test (TC-694) |
| FR-239-AC-2 | ADR-026 §9's retry model (heartbeat while `x < 1`, retry when `x > 1 and y < 1`) returns `Violated` for `always holds(not retried)`, though the same model read over integer clocks has no reachable retry. | Test (TC-694) |
| FR-239-AC-3 | A model whose clock `x` is compared only with 5 and grows without bound in a loop reaches a finite number of stored symbolic states, and the same model with the constant `10^12` reaches the same number. | Test (TC-694) |
| FR-239-AC-4 | `Settles` over `Rpc` with `max_symbolic_states` 2 returns `Stopped(LimitReached, MaxSymbolicStates)` naming the value 2; with a cancelled `Cancel` handle, `Stopped(Cancelled, …)`; a subject with an unbounded population root refuses `RequiresBound` with no state explored. Two runs of each request give equal outcomes and byte-equal certificates and counterexamples. | Test (TC-694) |
| FR-239-AC-5 | Over a `Ticker` model (`time dense`; object `t` with `n: Int[0, 2]` and clock `x`; operation `step` with precondition `self.n < 2`, guard `x >= 1`, reset `x` and postcondition `self.n = pre(self.n) + 1`; time invariant `when self.n < 2 { x <= 1 }`; initial `n = 0`) and `always holds(mod_defined(t.n))`, with the function `mod_defined using v(n: Int[0, 3]): Boolean pure { 6 mod (2 - n) >= 0 }` whose body is checked under `Kernel` (FR-495-AC-3; S3 refuses a possibly-zero `mod` written in a declared clause, FR-337-AC-7), under `model-time`, the state with `n = 2` is quiescent and diverges by its idle tail, and the search returns `Violated` with the timed prefix `step` after delay 1, `step` after delay 1, and `kind: UndefinedEvaluation{where, cause: division-by-zero}`, `where` naming position 2, time stamp 2, the state with `n = 2`, `x = 0` and the locus of the atom `mod_defined(t.n)`. With the unconditional invariant `x <= 1`, the `n = 2` state is a local time-lock: the search returns `Undecided(NoAdmittedBehaviour)` for the claim, since no behaviour diverges, and the time-lock-freedom item is refuted. | Test (TC-710) |
| FR-239-AC-6 | EN-6 passes a task product within its exact visit-count bound to the FSpec FR-418 reader and returns `Holds` only on its accepted complete certificate. For a product outside that exact gate, a limit stop returns `Stopped` with the FSpec FR-331 task-search record; FR-235 settles it incomplete. A candidate miss without the FSpec FR-364 checked continuation does not settle `Violated`. | Test (TC-704) |
| FR-239-AC-7 | A timed item with no stated limit and no caller setting runs EN-6 with `max_symbolic_states` 1048576, `max_symbolic_transitions` 16777216, `max_automaton_states` 1048576 and `max_zone_bytes` 1073741824, and with `max_check_work` 10000000 discrete search visits for a task product; changing a `model_check.*` setting changes none of them. | Test |
| FR-239-AC-8 | Over a task set of one task with period 2, worst-case execution time 1 and deadline 2, the task-product symbolic pass with `max_symbolic_states` 1 stops with `LimitReached{limit: max_symbolic_states, value: 1, setting: zone_check.max_symbolic_states}` having stored at most one symbolic state. | Test |
| FR-239-AC-9 | An `analyze` request over a timed item accepts `--limit zone_check.max_symbolic_states=2` and `--limit zone_check.max_check_work=2`, and each bounds that item; either setting given twice is refused before any item runs. | Test |
| FR-239-AC-10 | On the closed timed subject with one `Call` initially at `phase = 0`, operations `block` (`phase = 0` to `phase = 2`) and `go` (`phase = 0` to `phase = 1`), clock `x`, and invariant `Locked when phase = 2 { x <= 0 ms }`, the claim `always holds(c.phase = 1)` with `options.method` absent routes to EN-6 and returns `refuted` at `trace_position: 0`. Its finite bad-prefix counterexample has empty `prefix` and `loop`, and its replay is reproduced; it carries no terminal-stutter marker. | Test |
| FR-239-AC-11 | Over a `Call` model (`time dense`; object `c` with `phase: Int[0, 1]` and clock `x`; operation `go` with precondition `self.phase = 0` and postcondition `self.phase = 1`; operation `bad` with precondition `6 mod (1 - self.phase) >= 0`; initial `phase = 0`), `bad`'s precondition has no value at the state `go` reaches. The search returns `Violated` with the timed prefix `go` and `kind: UndefinedEvaluation{where, cause: division-by-zero}`. `where` names position 1, the state with `phase = 1`, the locus of the precondition and the transition `bad`. This holds for `always holds(c.phase <= 3)`, for `eventually holds(c.phase = 0)` with no fairness, and for the deadlock-freedom item, whose kind is never `Deadlock`. None returns `Holds` (ADR-018 UE-6). With the unconditional invariant `x <= 1` and no idle tail at `phase = 1`, the safety claim returns `Undecided(NoAdmittedBehaviour)` and the time-lock-freedom item is refuted, as in AC-5. | Test (TC-710) |
| FR-239-AC-12 | FR-239-AC-11's `eventually holds(c.phase = 0)` under a weak fairness constraint on `go` never returns `Holds`: it returns `Undecided` until the refutation through a fair time-divergent behaviour lands, and then `Violated` with FR-239-AC-7's `kind` and prefix (ADR-018 UE-3, UE-6). | Test (TC-710) |
| FR-239-AC-13 | A refuted orbit is reported past an earlier undecided orbit. Over the timed subject of `Call` objects `t1`, `t2`, `t3` (population `symmetric`, class `[[t1, t2]]`; only `t3` initially `inflight`; every `phase` 0; no time invariant) with operation `aprobe` (guard `self.inflight` and a pure function; post `phase = 1`), whose successor's expansion refuses the contract conjunction `Probe` (FR-120's `ContractUndetermined` with a refused evaluation and no undefined value, as a scripted expansion gives it), which precedes `lag` in FR-101's canonical transition order, and `lag` (guard `self.inflight`, post `not self.inflight and self.late`), the claim `always holds(not t.late)` over `t` returns `Violated` bound to `t3` with the one-step prefix `lag`: the orbit of `t1` expands the initial state to the `aprobe` successor, whose expansion is refused and so undecided, and ends `Undecided(UndecidedSuccessor)`; the orbit of `t3` reaches the quiescent `lag` successor, where `t3.late` holds. With `t1` the inflight object and the class `[[t2, t3]]` it returns `Violated` bound to `t1`; with `t2` and `t3` both inflight and the class declared `[t3, t2]` it returns `Violated` bound to `t2`, the orbit's first member in instance order. | Test (TC-694) |
| FR-239-AC-14 | The symbolic-state budget is one budget for the run. On AC-13's subject with `max_symbolic_states` 7 the budget of 7 is not exhausted by the orbit of `t1` alone, whose search stores 3 symbolic states (`R`, the `aprobe` successor and the `lag` successor) and whose admitted-behaviour check stores at most 4 more, and the orbit of `t1` ends `Undecided(UndecidedSuccessor)`; the orbit of `t3` is then denied its second state by the budget, the run ends, and the item returns the first not-proved orbit's `Undecided(UndecidedSuccessor)`, not the `Violated` that `t3` would give under a budget of its own. | Test (TC-694) |
| FR-239-AC-15 | An undecided node does not end the search while a violation can follow. Over AC-13's subject with every instance in one search (no symmetry) and `lag` giving `not self.inflight and self.phase = 2` followed by `finish` (guard `self.phase = 2`, post `self.phase = 3 and self.late`), `always holds(not t.late)` returns `Violated` with the prefix `lag`, `finish` bound to `t3`, though the search meets the undecided expansion of the `aprobe` successor first in breadth-first order. With the claim `always holds(not t.retried)`, which no state falsifies, it returns `Undecided(UndecidedSuccessor)` after storing the four symbolic states `R`, `aprobe`-successor, `lag`-successor and `finish`-successor; with a second operation `peek` whose guard is refused at the `lag` successor it names the guard `Probe` of `aprobe`, the first cause in breadth-first order. | Test (TC-694) |
| FR-239-AC-16 | Over an item whose search's last stored state has only covered successors, `max_symbolic_states` and `max_zone_bytes` equal to what its search and divergence checks store give the outcome of the default budgets, and one fewer of either returns `Stopped(LimitReached, …)` naming it. With either budget equal to what the search alone stores, the search retains every edge, covered ones included, before the divergence check is denied. | Test (TC-694) |
| FR-239-AC-17 | On the source and package routes, FR-124-AC-10's terminal-state readings under dense time with unbounded delay retain their classes: a false object yields a deadlock counterexample, an otherwise undefined predicate yields an undefined-evaluation counterexample at the terminal declaration, and all true yields a proof. FR-124-AC-11's unknown declaration with no true sibling yields `Undecided(UndecidedSuccessor)` retaining its terminal site; a true sibling still intends the state. A terminal-predicate evaluation stopped by a value, storage or discrete visit bound yields `Undecided(UndecidedSuccessor)` retaining the original typed stop with its setting, bound and needed amount, never `Holds`. | Test |
| FR-239-AC-18 | With one clock `x` bounded by the real time invariant `x <= 2 ms`, an already retained nonempty zone `x = 1` is covered by a candidate `x = 0`, while that candidate is not covered by the retained zone. Inserting the candidate for the same discrete state and automaton position stores it as a new node rather than subsuming it based only on the reverse coverage relation. | Test |

## Dependencies

- ADR-026 §8 EZ-1, EZ-3 to EZ-5; ADR-018 EN-1, S6c and E10; ADR-014 B-5.
- [FR-126](FR-126-check-a-temporal-clause-over-every-behaviour-of-a-model.md),
  [FR-101](FR-101-explore-finite-models-with-canonical-order-and-the-fspec-sampler.md),
  [FR-075](FR-075-compute-candidates-from-registered-backends.md) (the
  provider manifest registers through it),
  [FR-231](FR-231-read-a-timed-subject-s-behaviours-as-timed-traces.md),
  [FR-232](FR-232-derive-the-time-lock-freedom-item-and-read-deadlocks-over-time.md),
  [FR-234](FR-234-check-timed-intervals-and-classify-timed-property-forms.md),
  [FR-238](FR-238-represent-zones-as-difference-bound-matrices.md).

## References

- Engine placement (layer A, `fsl-analyze`) relative to the qualified
  core: ADR-029 CB-2, CB-3 and RU-2, Linear QSL-390.
- G. Behrmann, P. Bouyer, K. G. Larsen and R. Pelánek, 2006; F. Herbreteau,
  B. Srivathsan and I. Walukiewicz, 2012 (ADR-026 References).
