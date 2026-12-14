---
id: FR-920
title: "Emit a timed-product probability certificate"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-023
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-201
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-196
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-204
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-028
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-725
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-322
    type: references
---
# FR-920: Emit a timed-product probability certificate

## Description

EN-5 SHALL certify every exact proof over a timed subject (FR-204) with a
document in the closed profile
`"filament.probability-objective/timed-product/v1"`, FSpec FR-725's
timed-product certificate, and SHALL emit the proof only after FR-921's
checker accepts it. The document attests that its initial value is the
claim's value on the dense-time semantics, over the time-divergent behaviours
ADR-026 TS-4 and TS-5 admit, read through digital clocks or clock regions.

The profile covers every timed form FR-204 decides: reachability, until and
`always` over state predicates, deadline events, every other bounded-window
formula over its monitor, expected elapsed time and quantiles of an elapsed
measure; under a workload and under every scheduler; on the digital and the
region route; with `discrete` delays, free delays, zero-time cycles and
time-locks. No timed proof is emitted `uncertified` or in another profile.

## Use case

A reviewer receives `proved` for `Retx`'s `Deadline` with the guard
`self.x > 1 ms`. The certificate says `route: "region"`; the reviewer runs
`fsl-probability-check` on it and the emitted package, which rebuilds the
region MDP itself, finds the minimum `99/100` at the initial region and
accepts. Had EN-5 read the strict guard through digital clocks, the checker
would have refused the certificate before reading a value.

## Inputs

- An EN-5 exact result over a timed subject (FR-204) and the checked claim.

## Outputs

- The document below, carried as the record's exact certificate bytes
  (`TerminalRecord::exact_certificate_document`).

## Behavior

### Document

- Except for the conditional delay-weighted long-run family below, the
  document SHALL carry FR-201's `identity`, `objective`, `kind`,
  `values`, `ranking` and, where FR-201 requires one, `policy`, and no other
  member. `kind` SHALL be `exact`, `lower` or `upper`.
- For every other timed form, `objective` SHALL carry `profile`, the targets or measure of the form,
  `optimization` (`minimum`, `maximum`, `workload`, `workload-minimum` or
  `workload-maximum`), `fairness`, and `timed`. `optimization` SHALL be
  `workload` when the checker's product has exactly one choice at every state;
  otherwise it SHALL be `workload-minimum` for a `>=` bound and
  `workload-maximum` for a `<=` bound, the residual choices being FR-204's
  free-delay choices and the time-passing choices (a unit delay against the
  idle delay), so that a bound is decided on the extremum of the choices the
  workload leaves the scheduler. The checker derives the spelling from its own
  product, and a document that states another spelling is rejected. `timed` is
  `{"route": "digital" | "region", "unit": <UnitId>, "scale": "<n>", "form": <form>}`
  with `form` one of `reach`, `until`, `always`, `deadline`, `bounded-window`,
  `expected-elapsed`, `elapsed-quantile`, `time-window-measure`. The checker compares these with its
  own derivation and never uses them to build the product (FR-921).
- Except for that family's checked component candidate pairs, the document
  SHALL carry no component, exit, time-lock, race, region
  successor, activation or transition member. A list of these would be a
  second, unchecked statement of what the checker computes.
- For `expected-elapsed` whose least expected time is `+infinity`,
  `optimization` SHALL be `minimum` under every scheduler and `workload` under
  a workload, `values` and `ranking` SHALL be empty arrays (no finite value or
  rank exists, and FR-921 rederives the infinity), and `targets`, which MAY be
  empty, SHALL be the complete target set of the product the engine built.
- For FR-201-AC-81's finite TS-5 expected-elapsed witness, a `lower`
  document SHALL retain the maximum objective of the original `AtMost`
  claim, its finite policy values and observation-progress ranking. FR-202
  SHALL check the offered policy's admissible infinite continuation on the
  original product. This witness ranking is required in addition to the
  numerical lower inequalities; it does not make ordinary expected-reward
  lower bounds require a ranking. A minimum-side partial lower document
  instead follows FR-1042's named-row lower rules, without claiming that
  its prefix establishes global properness or an infinite exact value.
- A minimum-side expected-elapsed `lower` SHALL omit `ranking` and
  `policy`. AC-81's maximum-side finite witness SHALL carry both: its
  `values` and `ranking` name the pretarget states, while `policy` also
  names every state reachable under its support on the original infinite
  continuation, including goal-observation states. Each `choice` SHALL be
  FR-196's canonical product-action body, or FR-202's existing randomized
  body `{"type":"randomized","choices":[{"choice":<action>,"probability":<rational>},...]}`.
  Every randomized weight SHALL be positive, the actions distinct and the
  weights sum exactly to one. The first idle delay from a running state is
  the `enter-idle-delay` action; subsequent idle delays are `idle-delay`.
  The replayed witness scheduler SHALL equal this offered policy. Each
  pretarget supported successor SHALL be named or an independently
  rederived goal observation, whose terminal value and rank are zero.
  Each reachable bottom component of the original policy chain SHALL
  contain a positive-probability observation edge and a positive elapsed
  edge, establishing almost-sure recurrent observations and time divergence
  on this finite digital TS-5 route. Missing continuation rows, an offered
  delay-only continuation or a different witness policy SHALL NOT acquire
  a reproduced token, even when the pretarget equations hold.
- For a clock-reading expected-elapsed lower proof, first-hit completion
  SHALL occur on an actual observation edge whose checked predicate holds,
  including a discrete step that returns to the same physical product key.
  Its remaining value and rank are zero on that edge. A pure delay is not
  such an observation. The initial position is observed before any edge and
  has elapsed value zero when the predicate already holds. These first-hit
  boundaries SHALL NOT absorb the original policy chain used for TS-5
  continuation checking. Complete clock-reading `exact` and `upper`
  documents are outside this lower profile and SHALL remain unsupported
  until their checker independently accounts for observation edges.

### Conditional delay-weighted long-run document

For [FR-204](FR-204-check-probabilistic-timed-automata-through-digital-clocks.md)'s
class R only, the timed-product profile SHALL have the joint discriminator
`kind: "long-run"`, `timed.form: "delay-weighted-long-run"`,
`timed.route: "region"`, `timed.projection: "reset-position/v1"`, and the
original every-scheduler claim read `on origin`. The exact top-level members SHALL be
`identity`, `objective`, `kind`, `values`, `ranking`, `policy`, `components`,
`realization`, all required. Other form/kind combinations retain their exact
existing member sets and reject these additional long-run members.

`objective` SHALL have exactly `profile`, `optimization`, `fairness`,
`predicate_states`, `timed`. The profile remains
`filament.probability-objective/timed-product/v1`. `timed` SHALL have exactly
`route`, `unit`, `scale`, `form`, `semantics`, `reading`, `projection`.
`semantics` is `directional-limits/v1`; `reading` is `liminf` and optimization
`minimum` for a lower bound, `limsup` and `maximum` for an upper bound. Unit
and positive plain LCD scale are independently derived; fairness is the
original checked set, empty in R. The checker SHALL compare this semantic
metadata with the checked claim before reading numerical values.

The producer and checker SHALL bind this `on origin` boundary from the
original checked claim independently. The staged complete keys require null
instance and activation as
[FR-196](FR-196-build-the-probabilistic-product.md) states. The family carries
no `on each` activation/conditioning machinery; an admitted `on each` claim
requires its general route as FR-204 states, even when its guard is always
true. A document with origin-shaped keys does not establish that claim's
activation mode.

`values` SHALL contain every independently reachable R/B/D/L key of
[FR-196](FR-196-build-the-probabilistic-product.md)'s projection exactly once,
in canonical key order. `predicate_states` is exactly the set of keys whose
held bit is true. Each maximal nonterminal component SHALL have one entry
with exactly `value`, `gain`, `bias`, `policy`; its bias and internal
deterministic policy cover every key of that independently rebuilt component.
Entries are ordered by their least key. A candidate pair is not a trusted
statement of component membership.

Both transported `value` and `gain` SHALL be the component ratio rho, in the
existing exact-rational object encoding. The centered gain used in the
equations is derived as transported gain minus value, exactly zero. Bias is
signed and in the checked time unit, normalized to zero at the first canonical
component key. This is the conditional timed convention of FSpec FR-725/412;
ordinary long-run documents retain their existing encoding.

The combination values and top continuation SHALL obey
[FR-921](FR-921-check-a-timed-product-certificate-without-the-engine.md)'s
commit/routing rule. `policy` and `ranking` SHALL cover exactly the nonterminal
noncommitted keys, with empty arrays where none exists. They contain no row
for a terminal or committed key. Recurrent component policy rows are separate
from this proper transient continuation; no rank makes a recurrent component
stop.

### Long-run realization grammar

The document SHALL have exactly one top-level realization object, with no
duplicated policy or per-component realization member. Its closed grammar is:

```text
Fixed = {"kind":"fixed/v1"}
Epsilon = {"kind":"reset-epsilon/v1","anchors":[Anchor, ...]}
Anchor = {"scope":Scope,"state":KeyText,
          "choice":["post-state",KeyArray],"anchor":Rational}
Scope = ["quotient"] | ["component",KeyText]
Rational = {"numerator":IntegerText,"denominator":PositiveIntegerText}
```

`KeyArray` is the raw complete canonical product-key JSON array embedded in
the existing shared PostState action; it is not a quoted/base64 target.
`KeyText` is the existing URL-safe unpadded base64 of that array's JCS octets,
used in rows, source references and component scopes. Rational is the shared
reduced numerator/positive-denominator object with canonical integer strings,
not a new slash scalar. Endpoint bounds and rational anchors are in
LCD-scaled ticks; physical elapsed and bias are in the checked unit.

For each scoped policy, an anchor SHALL name an R key and exactly its selected
PostState-to-B action. Quotient scope refers only to top policy; component
scope names that component's independently derived least complete key. There
SHALL be exactly one anchor for every selected open endpoint, including each
component policy the top continuation does not visit; there SHALL be none for
closed endpoints, point intervals, B/D actions or unselected actions. The
anchor SHALL be strictly inside the same independently derived interval.
Rows are ordered by scope (quotient first, then components by least key), R
key, then canonical action bytes. Duplicate/missing/extra anchors, wrong
scope/state/action, noninterior anchors, unknown members and epsilon/counter
overrides SHALL be rejected. An empty anchor array is rejected; fixed/v1
SHALL have no anchors member and SHALL select only included endpoints.

For reset-epsilon/v1 the fixed recipe SHALL choose, before the current draw,
`d_n=(1-1/(n+2))*endpoint+(1/(n+2))*anchor` for an open selected endpoint and
the exact endpoint for a closed one. The counter starts at zero and increments
only at D-to-R actual operation completion; it is unchanged by flow/draw
stages and when top continuation commits to a component. Component sharpness
is checked from counter zero; a finite inherited shift has the same limit.
The recipe uses the current draw's feasible post choice without future draw
information. Its infinite schedule is defined by this finite grammar, not a
literal enabledness assertion about an excluded closure point.

### Keys

- A digital key SHALL be FR-196's complete product key with the model member
  `["digital",discrete,unit,scale,clocks,deadline,tail]`.
- A region key SHALL use the model member
  `["region",discrete,unit,scale,clocks,deadline,tail]` whose `clocks`
  entries are `[clock_identity,integer,cap,fraction]`: `integer` is the
  clock's integer part in scaled units, at most `cap`; a clock above its
  largest compared constant `c` (`cap` is `c + 1`) is saturated, whatever its
  fractional part, and is written with `integer` equal to `cap`; `fraction`
  is `"0"` when the fractional part is zero or the clock is saturated, and
  otherwise
  the canonical decimal position, from `"1"`, of its fractional part in the
  increasing order of the state's nonzero fractional parts, equal fractions
  sharing a position; only clocks at most their constant have a fractional
  part that counts. `deadline` is `["deadline",D,t,fraction]` with the same
  reading, saturated above `D` (`t` is then `D + 1`). Clock identity, order and caps are FR-196's.
- For `bounded-window`, whose route is always `"region"` (FR-204 Admission
  "Route"), the key SHALL be the region key with the monitor member FR-196's
  `["window",residual]`. Each obligation's `[kind,o,integer,fraction]` reads
  `integer` and `fraction` as a region clock entry does, and the obligation
  clocks are among "the state's nonzero fractional parts" that order every
  `fraction` of the key: model clocks and obligations alike. Its
  `deadline` member is `null`: the obligations hold every clock the claim
  adds. Two keys whose residuals differ in any byte are different
  states. Its `objective.timed.scale` and the `scale` of every key's model
  member SHALL be FR-204's plain least common denominator of the model's and
  the claim's constants, with no further subdivision. Any finer grid on which
  a side walks time between regions is that side's own: the document does not
  state it, and the checker chooses its own from its own limits.
- A bounded-window document SHALL hold a row for every tail-entry state of
  FR-196 "Idle tail of a timed window monitor": the region key with `tail`
  `"idle-entry"` and every other member, the unfolded residual included,
  byte for byte that of the quiescent state it is entered from, valued with its tail value for the document's
  optimization (0 or 1). It is a decided state: an entry of value 1 is a
  target and one of value 0 a rejecting decided state (FR-201), neither
  expanded, each with FR-201's decided-state rank 0. The document SHALL carry no stutter time, tail path, layer or
  tail-search member, and no row for an `"idle-ready"` or `"idle-delayed"`
  state of that product; the checker computes the tail value itself. A
  `policy` names a state's move to its tail-entry state by the action body
  `["enter-idle-tail"]` (FR-196 `ProductAction::EnterIdleTail`), never a
  stutter time.
- For a `deadline` form on the region route, the `scale` of the model
  member SHALL be FR-204's plain least common denominator of the model's and
  the claim's constants, with no further subdivision, and the key SHALL
  carry its tail-entry rows as a bounded-window document does: the region
  key with `tail` `"idle-entry"`, valued from the key alone by FR-196's
  plain-deadline tail rule, and the `["enter-idle-tail"]` action body. The
  checker computes the tail value itself.
- For `expected-elapsed` on the region route, the key SHALL be the region key
  with the model member's tag `"boundary-region"` and a trailing `corner`, one
  canonical integer string per clock entry in entry order, then the deadline
  clock: a vertex of the closure of the region the state approaches. Each
  delay edge between boundary-region states carries the exact elapsed time
  between their corners.
- For `elapsed-quantile`, the model member's `deadline` slot SHALL be
  `["elapsed",W,e]` (or `["elapsed",W,e,fraction]` on the region route), `e`
  the elapsed clock: `null` before activation, reset to 0 at activation,
  advanced by every delay while active, frozen at completion or censoring,
  capped at `W + 1`. The monitor member SHALL be FR-196's
  `["measure",remaining,phase]` with `remaining` `null`, because the measure's
  window is the clock, not a count of positions.
- For `time-window-measure` (FR-204 "Time-window measures", digital route
  only), the model member's `deadline` slot SHALL be `["window",H,w]`: `H` is
  the scaled horizon `scale · h` and `w` the window clock, 0 at position 0,
  advanced by every delay move while the measure is undecided, capped at
  `H + 1`, reset by no step and frozen once the measure is decided. The
  monitor and accumulator members SHALL be FR-196's alternatives with the
  monitor's `remaining` `null`, the window being the clock and not a count of
  positions: the monitor is `["measure",null,phase]` for `steps` and
  `accumulate`, `phase` exactly one of `inactive`, `active`, `complete`,
  `censored` and `unactivated`, and `["fraction",null,phase]` for the
  weighted fraction. With a reward weight, `phase` is `collecting` until the
  reward of the step leaving the window's last position has been read and
  `complete` after it; delay weighting completes at the horizon as below.
  The accumulator is `["steps",activated,amount]` for `steps`,
  `["reward",activated,reward,unit,amount]` for `accumulate` and
  `["weighted-fraction",weight,unit,true_sum,total_sum]` for the weighted
  fraction, each member in FR-196's encoding: `amount` the exact amount
  reached since `a`, or `["above-bound"]` for every amount above the claim's
  threshold `c`, and `true_sum` and `total_sum` the exact weighted count `t`
  and total weight `T` of the window's positions read so far. Censoring is a
  phase, never an amount. Both sides derive these members by these rules,
  each with its own code (FR-921):
  - A discrete post-state reached while `w <= H` is a position of the window;
    a delay move reads no position.
  - `steps` and `accumulate`: at position 0, `A` makes the measure `active`
    (`complete` with amount 0 when `B` holds as well), otherwise `inactive`.
    A discrete step taken while `active` adds 1 (`steps`) or the step's `R`
    (`accumulate`) to the amount; a window post-state then completes the
    measure where `B` holds, and activates an `inactive` one where `A` holds
    (`complete` where `B` holds too). A post-state outside the window, or a
    delay that takes `w` past `H`, censors an `active` measure and leaves an
    `inactive` one `unactivated`. Entering the idle tail does the same, its
    stutters repeating a state where `B` (and, while `inactive`, `A`) is
    false. `activated` is whether `A` has held at a window position.
  - Weighted fraction: the step leaving a window position, taken at any
    window clock, adds its `R` to `total_sum` and, where `P` holds at that
    position, to `true_sum`. The window's positions are fixed when it
    completes, but its last position weighs the reward of the step that
    leaves it, which lands past `H`: the fraction stays `collecting` until
    that step is taken, then is `complete`. Entering the idle tail completes
    it, the last position being left only by the zero-reward stutter step.
    Over FSpec TC-374's `Send` with `reward cost` 1 on `send` and 3 on
    `reply`, the window `[0, 5]` completes at 5 ms and the fraction at 12 ms,
    when `reply` leaves the position stamped 2 ms: `3/(1 + 3)`.
  - A time-locked state (FR-204 "Zero-delay cycles" and "Time-locks") is read
    from its own `w` and monitor: `inactive` gives `unactivated`, `active`
    gives `censored`, a `collecting` fraction with `w < H` has value 0, and
    one with `w >= H` is `complete` with its sums, the locked position
    weighing 0 (FSpec FR-407-AC-27).
  - Delay-weighted fraction: `weight` in the existing weighted-fraction
    accumulator is the literal `"delay"`; `unit` is the original timed
    objective's time UnitId. The sums are physical durations in that unit,
    encoded as exact reduced nonnegative rationals, never scaled tick counts.
    A legal delay adds only its duration before the horizon to the total and,
    where the predicate held at the last actual position, to the true sum.
    Private delay subdivisions add no observation. A discrete post updates
    that held reading and adds no duration; a post at the endpoint has zero
    remaining duration. The fraction is complete at the horizon. A legal
    quiescent suffix fills the remaining duration with its held reading; a
    time-lock before the horizon retains the preceding time-lock rule and
    is not filled as though time continued. A zero-duration window retains
    two zero sums and the existing undefined zero-weight reading. The
    declared-reward array alternative keeps its original bytes. This literal
    is not admitted as a reward identity, untimed fraction, or long-run key.
  - Terminal payoff: `probability op θ [M op c]` pays `[amount op c]` for a
    complete measure, `[+infinity op c]` for a censored one and 0 for an
    unactivated one; `mean of (fraction ...)` pays `t/T`, and
    `probability op θ [fraction ... op θ']` pays `[t/T op θ']`, a time-locked
    value 0 reading as `t/T = 0`. A complete fraction with `T = 0` has no
    value, a division by zero (FSpec FR-407-AC-28).
  - A quantile of a time-window measure (FR-204 "Time-window measures") is
    certified by FR-1043's documents over this same digital product, and
    every key such a document or its witness names SHALL be this
    time-window-measure key, byte for byte: FR-196's untimed measure key is
    never written around it, the monitor's `remaining` stays `null`, and a
    censored state keeps its amount. Both sides write and read the key
    through the one digital key type (ADR-038 RL-5).
- Over every scheduler, a tie decision state (FR-204 "Ties under every
  scheduler") SHALL be keyed by the complete key of the state it is, with
  FR-196's `pending` member `["tied",remaining]`: `remaining` is the
  non-empty array of the tied identities not yet applied that are still
  enabled at that state, each written as FR-196's `schedule`
  `[operation,receiver,arguments]`, in FR-187's canonical order. The drawn
  delay is not a member, because the clocks and the deadline, elapsed or
  window clock of the key already include it. `["tied",remaining]` is the
  third alternative of the `pending` member, beside `null` and FR-196's
  `["drawn",schedule,random]` (an identity with its random vector); a key
  outside a tie decision state keeps its `pending` member byte for byte as
  FR-196 states it, so no existing key moves. A key whose `remaining` is
  empty, out of canonical order or names an identity that race did not tie
  or that is not enabled there names a state the checker does not rebuild,
  and a `pending` member that mixes the alternatives (a `"tied"` tag with a
  `random` vector, or a `remaining` array in the drawn form) is malformed.
- Two keys differing in any member are different states; replacing any key
  with its model state key alone, or a region key with the digital key of the
  same integer parts, fails comparison.

A mixed elapsed-quantile policy SHALL retain FR-196's existing class-row
wire form and FR-877's signed transform optimization, independently derived
from the complete objective product. Its transient race and source-progress
clocks SHALL NOT appear as public model/claim clocks or pending states.

### Carriage

- The document SHALL travel in the FR-286 result and the FSpec FR-331
  terminal record, as every EN-5 certificate does. S4 SHALL NOT emit it into
  the checked package (FSpec FR-322): the package carries the timed-model
  nodes, `delay_distribution` nodes and claim the checker rebuilds from.

### Observed reset-position discriminator

The conditional delay-long-run family SHALL also admit the existing projection
member value `observed-reset-position/v1` defined by FSpec FR-725. Its identity,
semantics/reading, R/B/D/L control, component and realization member sets are
unchanged. This value requests independent reconstruction of the canonical
retained-clock closure; it does not supply a mask. Unknown projection values
and extra members remain malformed, and neither projection falls back to the
legacy probability family.

### General shared key codec

The `region-corner-envelope/v1` family SHALL use FR-196's shared General key,
COMMIT and seven typed controls, with the exact closed transport contract in
FSpec FR-725. Writers and readers SHALL use the same native control and Schedule
owners. A generic JSON monitor or an ordinary timed-key parser SHALL NOT admit
this family implicitly. Structural codec admission establishes neither a
source transition nor a numerical certificate condition.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-920-AC-1 | Over `Retx` (ADR-028 §15.5) with the guard `self.x >= 1 ms`, the exact proof of `Deadline` at 0.99 over every scheduler retains a `timed-product/v1` document whose `objective.timed` is `{route: "digital", unit: ms, scale: "1", form: "deadline"}`, whose keys give `x` the values 0 to 2 and the deadline clock 0 to 5, and whose initial value is `99/100`; `check_probability_certificate_document` accepts it. | Test (TC-2489) |
| FR-920-AC-2 | With the guard `self.x > 1 ms`, the proof of `Deadline` retains a document with `route: "region"` and region keys; two of its keys that differ only in the `fraction` of `x` and of the deadline clock survive a write and read as distinct keys. | Test (TC-2489) |
| FR-920-AC-3 | AC-1's document with an added `components` member is rejected `Malformed` at `components`; the package S4 emits for AC-1's unit contains no certificate node. | Test (TC-2489) |
| FR-920-AC-4 | Over a workload whose product has a delay choice (a free `tick` guarded `self.x >= 1 ms` racing `send` given 1 or 2 ms under a workload weighing both 1), the proof of a `>=` bound retains `workload-minimum` and of a `<=` bound `workload-maximum`, each with the value of that extremum; a bound strictly between the extrema is refuted with the checker's recomputed mass of the witness scheduler; a document that states `workload` or the other extremum's spelling is rejected. A workload whose product has one choice at every state retains `workload`, and a residual spelling is rejected there. | Test (TC-2489) |
| FR-920-AC-5 | Over `Retx` with the guard `self.x >= 1 ms`, the proof of `expected elapsed until holds(false) >= 3 ms` under every scheduler retains a `timed-product/v1` document whose `objective.timed.form` is `expected-elapsed`, whose `optimization` is `minimum` and whose `targets`, `values` and `ranking` are empty; `check_probability_certificate_document` returns `AcceptedInfinite`. | Test (TC-2489) |
| FR-920-AC-6 | The accepted two-phase maximum encodes value and transported gain as the exact rational object {numerator:"3",denominator:"4"}; its centered gain is 0. Changing transported gain alone to 0 rejects. Existing ordinary long-run round trips remain byte-identical. | Test |
| FR-920-AC-7 | The conditional long-run document requires the exact member sets and directional projection metadata above. Old reach/deadline/expected-elapsed/window forms continue rejecting components or realization. A quoted PostState key target, slash-rational anchor, foreign key scope, missing/extra member or mismatched reading is rejected. | Test |
| FR-920-AC-8 | A reset-epsilon document has exactly one scoped anchor for each open selected root action in both top and every component policy, none for closed or intermediate actions. Missing, duplicated, unselected, wrong-interval or noninterior anchors reject; an empty anchors array rejects while the corresponding closed-only fixed/v1 document accepts. | Test |
| FR-920-AC-9 | Nonnull instance or activation in a staged raw key is rejected. An otherwise honest origin-shaped certificate offered for either on-each claim of FR-204-AC-46 is rejected by independent original-claim binding before numerical checks; the on-origin counterpart retains its accepted result. | Test |
| FR-920-AC-10 | Both declared reset-position projection values round trip through the typed conditional codec; reset-position/v1 preserves its existing bytes and premises. Unknown values still reject at projection, with no extra clock mask or legacy-family fallback. | Test |
| FR-920-AC-11 | The seven General controls and distinct COMMIT role use one shared native codec with original activation and authenticated clock-place identities. Malformed controls, roles, key references and pending shapes reject without falling back to the ordinary or reset-position family; their legacy round trips retain their bytes. | Test |
| FR-920-AC-12 | General long-run evidence uses the exact published original identity/objective, values, ranking, policy, components and fixed corner-limit/v1 realization member sets. Its conditional form uses the existing ratio/optimum/vacuous roles without outer components or realization. All five optimization labels and the original liminf/limsup direction round trip through shared typed owners; unknown fields, wrong family/role or recipe payload reject, and the old timed/reset families continue rejecting General-only forms. | Test |
| FR-920-AC-13 | On TC-709's `Send` (send at 2 ms, reply at 12 ms, costs 1 and 3), every value and ranking key of the FR-204-AC-56 quantile certificate of `steps from holds(c.phase = 0) until holds(c.phase = 2) within 12 ms <= 2`, and every key of the replayed witness refuting `steps from holds(c.phase = 1) until holds(c.phase = 2) within 11 ms <= 5` (which reaches the censored phase), is byte for byte the time-window-measure key the one digital key type writes from its own members: the model member is the digital state key with `["window",H,w]`, the monitor `["measure",null,phase]` and the accumulator `["steps",activated,amount]`, never `["censored"]`. The same document with one key rewritten to carry FR-196's untimed measure key around it, or with the monitor `["measure","0",phase]`, names a key the rebuilt product does not reach and is rejected `malformed` at `values`. | Test (TC-709) |
| FR-920-AC-14 | The mixed quantile documents of FR-877-AC-20 retain their class-row representation and independently derived workload-minimum/workload-maximum spelling through write/read. No private race or source-progress clock becomes a public certificate clock or pending state. | Test |
| FR-920-AC-15 | FSpec FR-725-AC-23's Given Send certificates use the existing `time-window-measure` objective and accumulator `["weighted-fraction","delay",unit,["3","1"],["5","1"]]`, with the original ms UnitId, and have initial value 3/5. Its scale-2 variant in FSpec FR-725-AC-24 encodes sums `["3","2"]` and `["5","2"]`, not tick counts. The one borrowed native shape validator rejects an unknown weighting literal, numeric weight, null Delay unit and wrong arity; complete funded key admission and independent reconstruction reject noncanonical rational sums and semantic mismatches with the existing malformed-key disposition. No unmetered scalar parsing or separate quota is introduced. Reward-array bytes and all long-run key families remain unchanged. | Test |
| FR-920-AC-16 | On a digital subject whose origin satisfies A and whose action guarded x >= 1 ms reaches B, the elapsed-comparison event `elapsed from holds(A) until holds(B) within 10 ms <= 5 ms` has maximum probability 1. A zero-valued document for its zero-horizon counterpart, canonically rebound to that claim with form `deadline`, refuses `ObjectiveMismatch` before enumerating the deadline product; it cannot prove the false upper probability bound 1/4 by censoring at time zero. The honest zero-horizon elapsed document remains accepted and round-trips canonically. | Test |

## Dependencies

- [FR-201](FR-201-check-a-probability-certificate.md) supplies the
  certificate conditions and the checker entry points.
- [FR-196](FR-196-build-the-probabilistic-product.md) supplies the digital
  key; [FR-204](FR-204-check-probabilistic-timed-automata-through-digital-clocks.md)
  the readings.
- FSpec FR-725 is the standard's half.
