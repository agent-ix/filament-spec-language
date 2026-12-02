---
id: FR-921
title: "Check a timed-product certificate without the engine"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-023
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-920
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-201
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-028
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-751
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-038
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-421
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-125
    type: depends_on
---
# FR-921: Check a timed-product certificate without the engine

## Description

`fsl_replay::check_probability_certificate_document`, the wire form
`check_probability_certificate` and the binary `fsl-probability-check` SHALL
check a `timed-product/v1` document by rebuilding the timed product from the
checked subject and claim with qualified-core code only (ADR-028 CE-7), and
SHALL accept it only when FR-201's conditions, with FR-922 to FR-924's and
FR-877's timed rules, hold on that product. The checker links no
`fsl-analyze` code and reuses no EN-5 product, value or classification.

## Use case

A certificate whose values were computed by an engine that dropped a
`discrete` distribution from a race reaches the checker. The checker rebuilds
the race from the `delay_distribution` node, finds the drawn outcome with
probability `1/2` the certificate's values ignore, and rejects the
certificate `InequalityFails` at the first such state; the item settles
`inconclusive`, `CertificateRejected`.

## Inputs

- The document, the `ModelSystem` over the checked package and the claims
  (checked-subject form), or FR-098's wire and byte provision (wire form).

## Outputs

- `ExactProbabilityCertificateCheck` (`Accepted`, `AcceptedInfinite`,
  `Rejected`, `NoInitialState` or `NoInstance`) or a
  `ProbabilityDocumentError` refusal.

## Behavior

### Re-derived by the checker

The checker SHALL compute, with code in the qualified core that EN-5 does not
share (excepted: the one concrete timed run, which is exact clock values,
delay admissibility, the discrete step, positions and outcome types, and the
one type of a product state key with its validator and encoder, ADR-038 RL-1,
RL-2, RL-5; and, as data only, the route admission table, being its rows and
the names of the conditions each row tests, and the mapping of FSpec FR-416
"How claims read a time-lock" from a claim monitor's kind and reading to a
value, ADR-038 RL-7):

1. the route: the checker establishes every condition a row of FSpec FR-421
   "Closed and strict conditions" (ADR-038's route admission table) tests with
   its own code (the subject's closedness, its delay class, whether the claim
   states a fairness set, whether a
   time-lock is reachable where no delay is given, from the dense subject and
   never from the digital product, the claim form and the position it is read
   from; the transform's `M < c` counts as strict) and then looks the route up
   in the shared table; every claim the table does not admit is region;
2. the unit, the scale (FR-196's least common denominator) and each clock's
   cap;
3. the digital moves, or each region's time successor and each guard's
   reading on regions, the TS-5 tail moves and, for boundary regions, each
   delay edge's elapsed time;
4. each race's drawn vectors with their exact probabilities, conditioned on
   their windows, from the checked `delay_distribution` nodes, and the
   scheduler's remaining choices (FR-923); under every scheduler, the one race
   choice of a race state and each tie decision state with its picks (FR-204
   "The every-scheduler race" and "Ties under every scheduler"), by a race
   enumeration of its own;
5. the maximal end components whose actions take zero time, their exits, their
   progress and the time-locks, each found by its own code (FR-924); a locked
   state's value is the shared mapping's. Each end component with an exit is
   valued at its best exit for the objective by one checker function, which
   every form's check calls; and with each such component taken as one state
   whose choices are its exits, except for the conditional long-run rule
   below, every state SHALL reach a terminal state under
   every choice with probability 1 (each state has, for every choice, an edge
   of positive probability into the states already known to reach one), and a
   rebuilt product where some state does not is refused as unsupported,
   never accepted for the ordinary finite absorbing-product profile. For
   FR-201-AC-81's TS-5 expected-elapsed witness, the checker SHALL instead
   verify the offered policy's almost-sure first observation and its
   admissible recurrent observation/time progress on the original product
   (FR-202), without absorbing the goal for that continuation check. A
   minimum-side partial lower proof SHALL check every enabled action at
   each named state under FR-1042, and SHALL NOT infer global terminal
   reachability or finite expectation from its prefix;
   for a clock-reading expected-elapsed lower profile, first-hit boundaries
   are independently rederived observation edges, not a target Boolean
   cached on a physical key. A discrete no-op can observe the goal at a key
   previously reached by a delay. That edge contributes zero remaining
   value and rank. An initially holding goal contributes elapsed zero;
   complete clock-reading `exact` and `upper` documents remain unsupported
   outside this observation-aware lower profile;
6. the deadline and elapsed clocks, activation, completion, censoring and the
   quantile transform's terminal reward (FR-877); and, for a
   `time-window-measure` document, the window clock, each position's
   membership of the window, the measure's phase, its amount or its sums `t`
   and `T`, its completion and censoring, the value of each time-locked state
   and the terminal payoff, by FR-920's rules and a monitor EN-5 does not
   call;
7. the claim monitor of every other bounded-window formula, nested interval
   operators included: its readings at positions only and the pending target
   times it keeps, giving FSpec FR-416's pointwise value (FR-204 "Form
   shapes" and "Positions") and FR-196's `["window",residual]` key member,
   by code EN-5 does not call, sharing no monitor, progression or
   deadline-advance function with EN-5 (such as fsl-eval's
   `advance_nested_timed_deadline`), so a defect in the producer's monitor
   is not certified; and, by FR-196 "Idle tail of a timed window monitor",
   each tail-entry state, its tail folding, its layered tail search and its
   tail value, by its own search code, together with that rule's end
   components of undecided states (its item 7, FR-924). A tail-entry row
   whose value differs from the checker's tail value rejects
   `InequalityFails` at that key. The checker computes that rule's item 6
   count (complete deciding layers, the document's optimization only, no
   transition capacity spent by tail moves). When it exceeds the limit the
   checker checks under, the check stops with
   FR-203's typed `Incomplete(LimitReached{…})` before any truth value, as
   any limit reached before checking completes does; it neither accepts nor
   rejects the document;
8. FR-201's targets, decided states, `Prob0`, `Prob1` and tight actions.

For a mixed elapsed-quantile objective, the checker SHALL independently
enumerate the conditioned given vectors, joint classes and every positive
operation outcome, and derive the elapsed clock and signed terminal reward.
Its component and exit analysis SHALL normalize each given row's weighted
kernel before using it; missing probability `1-P(g)` SHALL NOT become an
invented exit. The checker SHALL NOT read a producer-computed class set,
source-progress fact, lock classification or optimum. Omitting or repeating
a row or an outcome SHALL NOT restrict the independently rebuilt product.

For an elapsed-quantile objective:

- the checker SHALL accept a value-free `conditional` document with
  `conditional: {"mode": "vacuous"}` only after independent product
  enumeration finds no reachable activated state (FR-921-AC-16);
- the checker SHALL reject numeric evidence when activation is unreachable
  (FR-921-AC-17);
- the checker SHALL reject a `vacuous` document when activation is reachable
  as `InequalityFails` at the initial product key (FR-921-AC-18);
- an incomplete or limit-stopped enumeration SHALL NOT establish vacuity
  (FR-921-AC-19);
- when an elapsed `<=` claim's ordinary route does not admit a digital
  product, the checker SHALL independently rebuild the region product before
  accepting a `region` vacuous certificate, and the document's route SHALL
  match that product (FR-921-AC-20);
- the checker SHALL read a `FreeDelays` free entry as a bare integer on a digital
  document and as a class delta `{steps, rank}` on a region document, refusing
  the other form as `Malformed` (FR-204 "Class rows", FR-196);
- on a region document the checker SHALL rebuild each free identity's class
  set itself, as the regions of the chain over the model clocks and the race
  timer `w` (reset at the state, the given support points as constants, the
  unit the plain least common denominator of the clock constants and the
  supports), from the state's region until the identity's window closes or the
  region saturates, and SHALL recompute each class's conditioned window from
  the region reached with `w` reset: an identity with an empty window does not
  race, and a free delta outside the identity's classes refuses;
- the checker SHALL check the completeness of a state's action set, not only a
  witness row: one row per vector of the conditioned given support, every
  class of every free identity in every row, nothing pruned by dominance, no
  row repeated, and a row missing a class refuses;
- the canonical encoding of a class delta is `{steps, rank}` with `rank`
  numbered densely from 0 among the identities of equal `steps` (equal delays
  share one rank, so every identity in an integer-point region has rank 0, and
  a saturated region's identities are numbered by their weak order); the row
  order is by the given vector (numeric, FR-196), and within a row by the
  free deltas in `free` identity order, each read as the pair `(steps, rank)`
  in ascending numeric order, so `{1, 0}` precedes `{1, 1}` precedes `{2, 0}`;
  a body out of that order, or a rank with a gap, refuses;
- the `tie` member of a row is present exactly where the row's race ties (two
  or more identities at the least delay: a given identity at its drawn delay
  against a free class, or free identities of equal `steps` and equal `rank`),
  and names a tied identity (FR-923); and
- in a saturated region the checker SHALL treat the identities placed there as
  one of the weak orders of them (before, equal, after: 3 for two identities,
  13 for three), the equal order being the tie decision state of
  FR-204-AC-35 whose members fire in the scheduler's order.
- the writer SHALL serialize an elapsed-quantile document as `conditional`
  with `mode: "vacuous"` only when `targets`, `values`, and `ranking` are all
  empty (FR-921-AC-21).

### Independent finite delay-weighted window check

For the finite Delay accumulator in
[FR-920](FR-920-emit-a-timed-product-probability-certificate.md), the checker
SHALL authenticate the original weighting, scheduler, Given laws, initial
roots, predicates, time unit and scale before using supplied sums or values.
It SHALL derive the held last-position truth, clipped delay durations,
quiescent suffix, time-lock disposition, zero-weight reading and completion
with its own transition rules, not the producer's window implementation.
The native key owner supplies the one closed Delay tuple grammar; semantic
reconstruction still rejects structurally valid keys with incorrect units,
physical sums, phase or original weighting. Existing actual work, storage,
scalar, state and edge limits and cancellation remain the caller's settings.
This finite-window arm changes no General or reset-position long-run family.

### Independent U0 expected-elapsed check

For [FR-198](FR-198-decide-unbounded-reachability-and-expected-rewards.md)'s
bounded U0 profile, the checker SHALL establish eligibility from the original
admitted subject and selected claim/binding with its own code. The ordinary
exact value-document check is the only U0 certificate entrypoint. A
minimum-side partial `lower`, a maximum-side `lower` witness, a chain
refutation or a different timed form SHALL NOT inherit U0 eligibility; their
existing independently owned profiles remain unchanged.

After the existing identity, member-set and instancing checks, the checker
SHALL compare the document's complete fairness objective with the original
checked claim before using U0 numeric values or authenticating their source.
The comparison resolves each constraint's actual declaring model-operation
identity, kind and granularity; display names, an empty replacement set or
producer eligibility data do not establish equality. The existing form,
optimization, unit, scale and route comparisons continue to apply. U0 reads
the region route even when the source constraints are closed.

The checker SHALL independently reconstruct the complete U0 reset-root and
interval-law kernel: one original zero-clock initial state, fixed live
places, finite complete discrete and scheduled-identity support, all free
delays, every positive draw and its single post, every effective full reset,
and the full legal delay partition with its guard/post boundaries and
constant laws. It SHALL inspect every reachable legal pretarget waiting
state for a lock or idle escape, not only states reached by the offered
policy or completed operations. A retained-clock-only scan is insufficient.

From that kernel the checker SHALL re-establish FR-198's all-action descent
condition and uniform properness, and the quiescent target suffix with every
named fairness group disabled over all future nonnegative delays. It SHALL
establish [FR-922](FR-922-certify-strict-clock-verdicts-over-clock-regions.md)'s
corner/control correspondence and legal-tight-action attainment for the
claim's selected side before accepting its arithmetic. Supplied ranks,
selected policies, target labels and a producer's source graph establish
none of these facts. The comparison is with the actual original initial
state, never the first of several or a private progress seed.

U0 authorization is private, model-dependent checker state, not a public
eligibility flag or a new wire member. The declared `region_built(Fairness)`
capability remains false. At the explicit unbuilt Fairness route decision,
only this successful independent authentication permits the selected
attained exact check. A failed premise or selected unattained side cannot
establish numeric acceptance; it does not promote another form or a generic
`ObjectiveMismatch` into U0. General fairness, mixed, elapsed-quantile and
long-run obligations remain with their existing routes.

The checker SHALL charge each U0 premise, properness, suffix, correspondence
and attainment pass to the existing cumulative work/storage/scalar/state/edge
scope and poll the original cancellation. A stopped pass SHALL propagate its
actual typed cause, bound and setting; it SHALL NOT become outside-profile,
nonattainment, a sentinel success or an accepted partial scan. Retaining or
repeating source facts does not reset the allowance. An actual admission
refusal remains its original refusal. FR-198's producer stop and the existing
checker refusal/settlement rules continue to own their respective outcomes.

### Independent reset-position long-run check

For the exact conditional family in
[FR-920](FR-920-emit-a-timed-product-probability-certificate.md), the checker
SHALL first establish `on origin` from the original checked claim, not from
the document's null instance/activation keys; it SHALL NOT certify an
`on each` claim through this unconditional family. Such claims retain their
required general-route outcome under
[FR-204](FR-204-check-probabilistic-timed-automata-through-digital-clocks.md).
The checker SHALL establish that requirement's
entire R premise scan with its own code, including every authored operation,
full positive draw support, every feasible post choice, next-live-clock reset,
whole-flow conditions and terminal payoffs. It SHALL reconstruct
[FR-196](FR-196-build-the-probabilistic-product.md)'s complete R/B/D/L
expansion independently of supplied policies, rows or component groupings.
It SHALL reject missing/extra keys, predicates or component members before
checking arithmetic. Source predicates are read only at actual R positions;
B/D inherit their held bit. The existing undefined-position contract applies.

Within each independently rebuilt maximal nonterminal component C, the
checker SHALL check transported gain=value=rho and normalized signed biases.
For maximum it SHALL reconstruct
`h_D=max_internal_posts h_R`, `h_B=sum_draw p*h_D`, and check
`h_R >= (b-rho)*d+h_B` for every internal endpoint action; for minimum it
SHALL use min and reverse the inequalities. It SHALL require equality under
each selected internal policy action. Internal bias choices do not include
exits; combination values below do. Because the full law is constant on the
interval, these endpoint inequalities cover every interior delay and every
causal post-draw choice. The checker SHALL independently solve the selected
finite chain's bottom classes and confirm each ratio equals rho with positive
elapsed weight. Zero-time equality alone is no evidence of a timed ratio.

Finite component bias rows have a bounded interpretation, without a slope
on a saturated coordinate. The checker SHALL enforce the exact three-stage
expansion and [FR-924](FR-924-certify-time-divergent-verdicts.md)'s tau/3
progress lift. A raw arbitrarily fine delay graph or an extra zero-time
stage cannot substitute for that proof.

The checker SHALL check the expected terminal-reward combination, including
component exits, using all enabled expanded actions. Component values are
constant across C; a component is committed exactly when its combination
value equals rho_C. Committed keys use their component policy. Every other
nonterminal key SHALL have exactly one top policy/rank row, value equality
under its selected action, the appropriate bound over every action, and a
positive-probability successor of smaller natural rank. Rank zero destinations
are decided payoffs or committed components. In this finite selected graph a
closed noncommitted bottom set would contradict its least rank; thus routing
reaches a commit/payoff almost surely. The universal stopping rule in item 5
continues to govern the other timed families, not recurrent long-run keys.

The checker SHALL validate FR-920's exact recipe, complete scoped anchor
coverage, same-interval feasibility, current-draw causality and operation-only
counter advancement. For a fixed recipe all selected endpoints are included.
For reset-epsilon it SHALL apply
[ADR-038](../decisions/ADR-038-one-timed-run-layer-and-route-admission.md)'s
causal full-reset coupling proof, independently establishing every premise;
it SHALL NOT accept a strict endpoint as a literal enabled delay. This check
establishes sharpness as well as a one-sided bound. A concrete refuting timed
chain SHALL replay its actual rational choices and have its bottom-class
ratios solved independently; an expected-target-time solve is insufficient.

Every scan, cell/branch/key construction, graph pass, exact solve and codec
SHALL use the existing request work/storage/scalar/state/edge limits and
cancellation, with allocation admitted before it is made. A stopped check
SHALL settle typed Incomplete before acceptance or threshold comparison.
The checker shares only the concrete run layer and declared wire/key types,
not the producer's premise scan, graph, optimizer, monitor or progress code.

### Infinite expected time

For route admission, a checked dense-time model with no invariant declaration and
no urgency declaration admits unbounded time passage from every valuation.
The producer and checker MAY each establish time-lock freedom directly from
those checked empty declaration sets, without enumerating an auxiliary
divergence-clock graph. This fact SHALL NOT establish target reachability,
finite expected time or policy admissibility; those checks remain separate.
For a tick source, an absent timed model or either nonempty declaration set, the existing independent time-lock
search and its resource and cancellation limits SHALL still apply.

For an `expected-elapsed` document the checker SHALL compute, on its own
rebuilt product and with its own graph code, the states from which some policy
reaches a target with probability one: the greatest set whose members reach a
target through choices that never leave the set. A quiescent state (FR-231:
no time invariant and not urgent) keeps the steps enabled at it, which the
checker derives for it as for any state; only a state with no enabled step is
dead, and no target is reached from it. When the initial state
is outside that set, the least expected time is `+infinity` (ADR-028 CE-3).
The checker SHALL then accept the document as `AcceptedInfinite` only for a
`>=` bound with no `values` row and no `ranking` row, rejecting it
`ThresholdMissed` for a `<=` bound and `Malformed` when it has a row. When the
initial state is in the set under every scheduler, the expected time is finite
and the conditions above apply, so a document without rows is rejected
`Malformed`; a rebuilt product that then holds a quiescent state is refused as
unsupported by the ordinary finite absorbing-product profile. This refusal
does not apply to the admitted TS-5 witness route above: quiescence keeps
IdleDelay and IdleObserve, and the checker SHALL validate the offered
policy's original continuation rather than discard those choices. A
finite lower document alone SHALL NOT establish `AcceptedInfinite` or an
exact supremum.

Under a workload the checker SHALL certify only an infinite expected time. It
computes the set first over the every-scheduler product: the workload is one
of those schedulers, so an initial state outside the set proves the infinity,
and the document's `targets` SHALL be among that product's targets. Otherwise,
on the digital route, it builds its own workload product of the unbounded
`until` (FR-204's race and weight rules), whose `targets` the document's SHALL
equal, and computes the set over that product; an initial state in the set
rejects the document `Malformed`. It refuses as unsupported a claim with a
fairness set, a region-route workload product, and a predicate that holds at a
position inside a step but not at its end.

### Not trusted

The stated `route`, `unit`, `scale` and `form` SHALL only be compared; a
difference refuses `ObjectiveMismatch` before any value is read. Every
reachable state of the rebuilt product SHALL have a row in an `exact` or
`upper` document, except a document of an infinite expected time ("Infinite
expected time"), which has none; a missing row, or a row for a key the rebuilt product does
not reach, rejects `Malformed` at `values`. A key with a wrong cap, clock
set, unit or scale rejects `Malformed` at `values`. For the old timed families,
no transition, race, component, time-lock or phase is read from the document,
because those documents have none. The conditional long-run family reads
FR-920's candidate component value/gain/bias/policy pairs; the checker SHALL
independently reconstruct the actual components and compare their complete
membership before checking those pairs. No supplied grouping, policy or row
is trusted as a component, transition, race, lock or phase classification.

### Order

Identity, then member set, then FR-201's instancing outcomes, then objective
comparison, then rebuild, then the conditions in canonical key order, then the
threshold; the first failure or instancing outcome is the result.

### Independent observed reset-position reconstruction

For `observed-reset-position/v1` the checker SHALL independently derive the
FSpec FR-725 least retained-field closure from the original checked subject,
including every authored branch and selectable clock parameter, then all live
slots. It SHALL re-establish the unchanged initial-zero and remaining class-R
premises, require every retained next live age to reset, and reconstruct all
actual operations, draws and post choices. It SHALL accept neither a supplied
retention mask nor the producer's eligibility result. The complete rebuilt key
set excludes extra unrelated fully reset clocks as well as omitted observed
clocks. The old projection continues its full-source reset scan.

### Complete reset-constant reconstruction

When rebuilding a timed delay-ratio document's LCD, the checker SHALL read
the normalized constants of every direct reset and nested static
`Written::Fresh` provenance node independently of the producer. It SHALL
retain constants behind disabled branches and in currently absent slots.
An omitted constant cannot justify a coarser claimed scale.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-921-AC-1 | FR-920-AC-1's document with one value altered is rejected `InequalityFails` at a `ProbabilisticProductState`; with its identity changed it is refused `IdentityMismatch` before the product is rebuilt. | Test (TC-2490) |
| FR-921-AC-2 | The same document with `route` set to `"region"`, or `scale` set to `"2"`, is refused `ObjectiveMismatch`; with the cap of `x` in one key changed from 3 to 2 it is rejected `Malformed` at `values`. | Test (TC-2490) |
| FR-921-AC-3 | The same document with one reachable row removed, or with one added row for a key the product does not reach, is rejected `Malformed` at `values`. | Test (TC-2490) |
| FR-921-AC-4 | `fsl-probability-check`, a separate process with no `fsl-analyze` linkage, accepts the documents of FR-922-AC-1, FR-923-AC-1, FR-924-AC-1 and FR-877-AC-1 from their bytes and the byte provision, and rejects each with one value altered. | Test (TC-2495) |
| FR-921-AC-5 | For each row of the route admission table and each entry of the locked-run value mapping, EN-5 and the checker each give the route or value the test states by hand, none derived from the shared declaration. | Test (TC-2490) |
| FR-921-AC-6 | FR-920-AC-5's document with one value row added, or with one ranking row added, is rejected `Malformed`; the document of the proved claim `expected elapsed until holds(c.late) >= 1 ms`, whose least expected time is `10/9 ms`, with its `values` and `ranking` emptied is rejected `Malformed`. | Test (TC-2490) |
| FR-921-AC-7 | Under a workload, FR-204-AC-24's delay-independent infinite expected-time documents are accepted `AcceptedInfinite` only when the checker independently rebuilds the workload product and proves the target unreachable for every scheduler-chosen free delay, including `ClosesBeforeFiring` and `ManyFreeEnabled`; a false-infinity document for a workload that can reach the target is rejected `Malformed`, and a value row added to a value-free infinity document is rejected. | Test (TC-2490) |
| FR-921-AC-8 | FR-204-AC-27's document for `mean of (fraction holds(c.phase = 1) over [0 ms, 5 ms] weighted by cost) <= 0.25` with its initial value set to `1/2` is rejected `InequalityFails`; with one key's window clock `w` raised by 1, and the document of AC-27's `steps ... within 12 ms <= 2` with one key's phase `complete` replaced by `censored`, each is rejected `Malformed` at `values`, naming a state the checker did not rebuild; with `form` set to `deadline` or `elapsed-quantile` it is refused `ObjectiveMismatch`, and with `optimization` set to `minimum` it is refused `OptimizationMismatch`, before any value is read. | Test (TC-2490) |
| FR-921-AC-9 | The every-scheduler document of TC-709's `Send` for `probability >= 0.5 [steps from holds(c.phase = 0) until holds(c.phase = 2) within 12 ms <= 2]` with `optimization` `workload`, and FR-204-AC-30's (`r = 1`) `>= 0.7` document, whose `optimization` is `minimum`, stating `maximum`, are each refused `OptimizationMismatch` before any value is read. | Test (TC-2490) |
| FR-921-AC-10 | FR-204-AC-33's `>= 2` document (with `retry`) with one member of the `retry` self-loop valued 0, where the member's best exit gives 1, is rejected `InequalityFails` at that member. | Test (TC-2490) |
| FR-921-AC-11 | FR-204-AC-34's `<= 0.8` document with the state of `phase = 1`, `x = 3` and window clock 2 valued 1 is rejected `InequalityFails` at whichever of that state and its predecessor at `x = 2` comes first in canonical key order: the checker values the first `max(3/4, 0) = 3/4`, and the second's maximum reads the forged 1. | Test (TC-2490) |
| FR-921-AC-12 | FR-204-AC-35's accepted `<= 0.6` document for `retried`, with one tie decision state key's `remaining` made empty, put out of canonical order, given an identity the race did not tie (`send`), or with `retry` named at the state `reply` reached (`phase = 2`, where `retry` is not enabled), is rejected `Malformed` at `values`, naming a state the checker does not rebuild; with a `pending` member that mixes FR-920's alternatives (`["tied",remaining,random]`, or `["drawn",remaining,random]` with an array of schedules in the schedule's place) it is refused `Malformed` when the key is read. | Test (TC-2490) |
| FR-921-AC-13 | FR-204-AC-30's (`r = 1`) `<= 0.78` refutation whose witness picks `reply` first at the tie decision state, inducing the value `3/4`, which is not past `0.78`, and FR-204-AC-34's (with `retry`) `>= 0.5` refutation whose witness takes `retry` at a member of the self-loop, inducing a chain that is not absorbing, each settle `inconclusive`, `replay-parity`; the honest `<= 0.78` subsystem certificate stated `upper` is rejected `Malformed` at `kind`. | Test (TC-2490) |
| FR-921-AC-14 | Item 5's stopping check on hand-built products: a chain and a leaky self-loop pass it; a state whose only choice, or one of whose choices, is a positive-time self-loop is named outside it (the state item 5 refuses as unsupported); a zero-delay end component with an exit passes once taken as one state whose choices are its exits, and is named outside it on the raw graph; a component with no exit is named outside it. | Test (TC-2490) |
| FR-921-AC-15 | Item 5's best-exit value on a hand-built component `{0}` with an internal loop, the exits to a target (value 1) and a non-target (value 0), and the leaky exit `{0: 1/2, target: 1/2}` (exit value `(1/2 · 1)/(1 - 1/2) = 1`) is 1 for the maximum and 0 for the minimum, and a member choice of mass `1/2` rejects `InequalityFails` at that member. | Test (TC-2490) |
| FR-921-AC-16 | The checker accepts a value-free `conditional` `vacuous` document with empty `targets`, `values`, and `ranking` only after independent enumeration finds no reachable activated state. | Test |
| FR-921-AC-17 | The checker rejects numeric evidence when elapsed-quantile activation is unreachable. | Test |
| FR-921-AC-18 | The checker rejects a `vacuous` document when elapsed-quantile activation is reachable as `InequalityFails` at the initial product key. | Test |
| FR-921-AC-19 | An incomplete or limit-stopped elapsed-product enumeration does not establish vacuity. | Test |
| FR-921-AC-20 | For an elapsed `<=` claim whose ordinary route does not admit a digital product, the checker independently rebuilds the region product before accepting the `region` vacuous certificate and requires the document route to match the checked product. | Test |
| FR-921-AC-21 | The writer serializes an elapsed-quantile document as `conditional` with `mode: "vacuous"` only when `targets`, `values`, and `ranking` are all empty. | Test |
| FR-921-AC-22 | For a `time-window-measure` document, a rebuilt graph in which some state does not reach a terminal state with probability 1 under every choice after the lock pre-pass is refused unsupported, never accepted; a member of a zero-time end component with no exit whose time-lock value the checker did not derive is refused unsupported; a graph whose states all reach a terminal state, a cyclic one included, passes. | Test (TC-2490) |
| FR-921-AC-23 | Each graph pass of a `time-window-measure` check (the end-component enumeration, item 5's stopping check and the best-exit value) charges the checker's meter for the edges it reads: over a hand-built product with a work budget of 0 units, each stops with the meter's work-unit refusal. | Test (TC-2490) |
| FR-921-AC-24 | The standalone checker accepts FR-204-AC-41's honest minimum/maximum documents without fsl-analyze linkage; altered rho, transported gain, signed bias, held bit, endpoint side, interval, current draw, unit/scale or semantic reading rejects at the corresponding objective/member/state boundary. | Test |
| FR-921-AC-25 | Omitting any positive current draw, any feasible post alternative, or an unselected reachable R/B/D/L row cannot be accepted. A selected policy does not restrict premise enumeration; forged reset/carry/new-clock or terminal classifications fail independently. The checker independently detects colliding collection-slot clock identities and stops on the required general route; forged aliases cannot establish representability. | Test |
| FR-921-AC-26 | Honest component policies pass all internal endpoint and current-post inequalities with the tau/3 lift; a forged saturated slope h(x)=1-x at rho=0 on all-true residence is never an accepted bounded potential. The honest constant saturated potential at rho=0 fails a positive-delay inequality. | Test |
| FR-921-AC-27 | A top continuation that can remain forever outside a committed component/payoff fails the rank/routing check; omitting/adding a top row at an uncommitted/committed key is malformed. Existing non-long-run positive-time self-loop stopping refusals remain unchanged. | Test |
| FR-921-AC-28 | The checker accepts the strict two-phase minimum's feasible history recipe and rejects a literal fixed d=1, a wrong/noninterior anchor, a missing transient or unvisited-component anchor, and a counter advanced at B-to-D. Its concrete rational threshold-crossing chain is accepted only after ratio replay. | Test |
| FR-921-AC-29 | With zero work or insufficient storage/scalar/state/edge capacity, and cancellation in the actual premise/expansion/component/solve/recipe/codec phases, the checker stops with the corresponding typed outcome before a verdict or acceptance. This includes U0 source/law reconstruction, all-action ranks, complete future target windows, corner correspondence and legal-tight attainment: the actual configured cause, bound and setting are retained, never converted to outside-U0, nonattainment or a successful partial scan, and repeated passes spend the same cumulative allowance. | Test |
| FR-921-AC-30 | The checker accepts the honest observed-reset-position two-phase lower/upper documents and independently rebuilds exactly x when unread y carries and unread z fully resets. Omitted observed clocks, extra z, a forged literal-reset discriminator or an unreset retained age cannot establish acceptance; all actual source operations/draws/posts remain checked. | Test |
| FR-921-AC-31 | FR-196-AC-27's honest scale-2 evidence is accepted after independent static provenance reconstruction. Changing the claimed scale to 1 cannot be accepted; disabled fresh constructors and absent slots do not remove their constants from the LCD. | Test |
| FR-921-AC-32 | General native key admission uses FR-196's closed control/COMMIT codec and rejects malformed stage, role, reference, clock-place, fraction, corner and pending shapes before numerical rows. A structurally valid key still requires independent original-subject reconstruction; it cannot establish source coverage or lawful race commitment by itself. | Test |
| FR-921-AC-33 | General evidence is accepted only after independent original-source region/law reconstruction, complete key/edge and all-draw/post coverage, physical lock/idle classification, original activation/fairness and actual-observation progress, proper transient routing and all-action component inequalities. Omitted or invented reachable rows, altered held bits, commitment/Given/tie/current-draw context, forged source effects or limiting realization cannot establish acceptance. Abstract continuation rows are never substituted for concrete region-wide values. Existing work/storage/scalar/state/edge limits and cancellation stop the actual affected phase before acceptance. | Test |
| FR-921-AC-34 | The checker independently accepts FR-877-AC-20's honest mixed quantile evidence. An omitted or repeated class row or positive given/outcome branch cannot establish its Bellman bound. Each P(g)-weighted choice is normalized before component/exit analysis; its missing mass is not an escape, and complete scheduler functions are not materialized as the premise graph. The checker derives the elapsed clock and signed terminal values independently. | Test |
| FR-921-AC-35 | A mixed elapsed-quantile source jump crossing a private tick is checked without adding an observation, rereading a given draw or emitting a private clock key. A false time-lock inferred from measure absorption or a nonprogressive self-loop valued as a legal infinite stay cannot be accepted. Actual checker work/storage/state/scalar limits and cancellation stop before numeric or vacuous acceptance. | Test |
| FR-921-AC-36 | FR-198-AC-6's honest U0 minimum and maximum documents retain their original fairness objectives and pass the separate checker. Removing a fairness record or replacing it by a well-formed record with a different operation declaration, name, kind or granularity is refused `ObjectiveMismatch` before U0 source reconstruction or numeric use. A different obligation identity retains `IdentityMismatch`; existing optimization/route mismatches retain their own checks. Recasting U0 evidence as a minimum-side partial `lower`, a maximum-side `lower` witness or a chain does not acquire U0 exact eligibility; those entrypoints retain their existing independently established profiles. | Test |
| FR-921-AC-37 | The checker independently accepts the attained sides of FR-198-AC-11's complete `Reset`, but accepts no U0 numeric evidence after the missing reset or second-original mutations, from FR-198-AC-12's finish-only policy that hides retry, from FR-198-AC-13's completed-operation scan that hides a waiting lock, or from FR-198-AC-14's zero-time-only target label that hides future enabledness. It independently reconstructs FR-922-AC-15's operation-law/corner-reward correspondence, and FR-922-AC-16's strict-only unattained minimum cannot be accepted while the additional included tight identity permits the minimum 2 ms. Offered roots, ranks, suffix flags or an excluded endpoint never substitute for the complete source and legal-tight scan. | Test |
| FR-921-AC-38 | The checker independently accepts FR-204-AC-59's honest 3/5 Delay-window evidence and rejects a reward-weighted objective offered Delay keys, an altered authenticated unit or scale, an omitted or changed clipped-duration row, wrong held truth, and a collecting phase in place of completion. The scale-2 sums are physical 3/2 and 5/2, not 3 and 5. A lock before the horizon is not a legal quiescent suffix, and a zero-duration window cannot acquire denominator one. Actual work/storage/scalar/state/edge exhaustion or cancellation stops the affected reconstruction before acceptance; source and objective authentication are not inferred from supplied values. | Test |

## Dependencies

- [FR-920](FR-920-emit-a-timed-product-probability-certificate.md) defines
  the document; [FR-201](FR-201-check-a-probability-certificate.md) the
  general conditions and entry points.
- FSpec FR-751 is the standard's half.
