---
id: FR-1042
title: "Certify value bounds with lower and upper certificates"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-023
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-201
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-197
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-198
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-203
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-1041
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-1043
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-204
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-202
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-412
    type: depends_on
---
# FR-1042: Certify value bounds with lower and upper certificates

## Description

For an EN-5 probability, expected-reward, or timed expected-elapsed claim from
a dyadic interval (`ValueBounds`, FR-203), evidence writing for a complete
interval emits two documents in the closed profile
`"filament.probability-objective/value-bounds/v1"`: a `lower` document whose
claim value ("Pairing, side and results") is the interval's lower end and an
`upper` document whose claim value is its upper end. A sound lower proof found
on a partial product emits only its `lower` document; its `upper` is the base's
least upper bound as specified below and needs no counterpart document. Each
document wraps, as its `base`, the objective of the exact profile the claim
would otherwise be written in. Supplied-evidence checking is selected
independently and checks the supplied documents by FSpec FR-412's `lower` or
`upper` conditions over the product that base defines. Evidence writing alone
does not invoke the checker. A result is `certified` only when a selected
check accepts the required evidence; otherwise a mathematically established
result is `uncertified`. A value whose exact rational is too long to carry
(§15.1's has 23,254 bits) can still be proved from the interval without
writing that rational as a result value.

## Use case

§15.1's no-fault probability `(9999999/10000000)^1000` exceeds
`max_rational_bits` 1,024. EN-5 reruns backward induction over 64-bit dyadic
intervals and settles `proved`, `ValueBounds{…, BackwardInduction{64}}`. The
item carries a `lower` document, ranked by remaining horizon, whose initial
value is above 0.999, and an `upper` document. When checking is selected,
`fsl-probability-check` accepts both, so the reported interval is certified
at both ends.

## Inputs

- An EN-5 `Bounds` result (FR-197 dyadic backward induction, or FR-198
  interval iteration) with its lower and upper vectors and, over every
  scheduler, its policy. FR-204 may provide timed expected-elapsed bounds
  with a `timed-product/v1` base.
- With no fairness set and outside the derived TS-5 case, FR-198's exact
  policy iteration is not a source of a `Bounds` result: a solve past
  `max_rational_bits` keeps no value, and the bounds are interval iteration's
  own, with its `precision_bits` and `sweeps` (FR-198, "Rational budget").
  [FR-1041](FR-1041-certify-unbounded-fair-eventual-verdicts.md) states the
  fair bounds.

## Outputs

- When evidence writing is requested for a complete interval, EN-5 writes
  `lower` and `upper` documents; for a sound lower proof on a partial product,
  it writes only the `lower` document. Evidence checking is independently
  requested and checks supplied documents; writing alone does not invoke the
  checker. Without evidence writing, EN-5 writes no documents and the
  mathematically established interval remains eligible for settlement.

## Behavior

### Bases

- `base` SHALL be the complete objective, `profile` member included, of
  one of these exact profiles, admitted by that profile's own rules:
  FR-201's `reachability/v1` (both subsets, with the bounded event forms of
  FR-201's bounded subset), `state-predicate/v1`, `cyclic-dtmc-eventual/v1`,
  `cyclic-mdp-eventual/v1` and `bounded-fair-eventual/v1`; FR-1041's
  `cyclic-mdp-fair-eventual/v1`; FR-1043's `finite-horizon-measure/v1`
  with any of its payoffs; and FR-201's expected-reward profiles
  `expected-reward/v1`, `dtmc-expected-reward/v1` and
  `cyclic-mdp-expected-reward/v1`, whose bounds FR-198's interval iteration
  produces, and FR-920's `timed-product/v1` when the objective is expected
  elapsed time and FR-204 admits the timed claim. The checker SHALL compare every member of `base`
  with its own derivation, as that profile does, before reading a value.
- An exact-only timed proof that does not produce timed expected-elapsed
  bounds keeps FR-920's profile, which admits `lower` and `upper` itself.
  Long-run values are solved exactly (FR-199) and have no dyadic
  method; when such a value exceeds `max_rational_bits`, EN-5 SHALL settle
  the item
  `Incomplete(LimitReached{MaxRationalBits, value, exact_prob.max_rational_bits})`,
  which raising that setting resolves, with no certificate and no truth
  value.

- A `finite-horizon-measure/v1` base with payoff `shifted` uses the exact
  objective shape FR-1043 defines: `profile`, `payoff`, `measure`,
  `optimization` and `fairness`; `measure` retains `kind`, `window`,
  `reward`, `unit`, `comparison`, `threshold` and `level`. In particular,
  `lower` and `upper` ValueBounds documents for a quantile do not rewrite
  `shifted` as `event`, `ratio` or another payoff. Their complete product keys,
  values, ranking and optional policy use this profile's rules; the checker
  rederives the complete base objective from the checked claim.

- A dyadic interval document SHALL use `scalar_bits = max(max_rational_bits,
  16 * max_precision_bits)`, where `max_rational_bits` and
  `max_precision_bits` are the request's `exact_prob` limits. The producer and
  replay checker SHALL apply this same bound to every encoded rational scalar
  in both documents, including the objective's `base`; the scalar's reduced
  numerator and denominator SHALL each fit within `scalar_bits`. The
  `16 * max_precision_bits` term bounds exact rational interval arithmetic
  and dyadic endpoints while preserving a larger caller rational bound. When
  the rational term is greater than or equal to the precision term, a scalar
  size refusal SHALL name `exact_prob.max_rational_bits`; otherwise it SHALL
  name `exact_prob.max_precision_bits`. Equality selects the rational setting.
  The checker SHALL receive both original request values so it can reproduce
  the same cap and setting provenance rather than treating the derived
  `scalar_bits` as a caller setting.

### Document

- The objective SHALL have exactly `profile` and `base`. The document SHALL
  have exactly `identity`, `objective`, `kind` (`"lower"` or `"upper"`),
  `values`, the `ranking` the table below requires, and optional `policy`
  hints for its existential choices, in
  FR-201's strict canonical JSON, `Rational` and `Count` encodings with
  complete product keys as the base profile writes them. A dyadic value is
  an ordinary reduced `Rational` whose denominator is a power of two; no
  precision member is written, since `ValueBounds.method` records it.
- `values` of an `upper` document SHALL cover exactly the base's stopped
  graph. A `lower` document MAY name any subset of the stopped graph. An
  unnamed successor or initial key counts as the base's least value
  (FSpec FR-412): 0 for a probability or reward base, `−level` for a
  measure base whose payoff is `shifted`, so an unnamed state never raises
  the bound. A `lower` document may cover only the part of the product explored
  before a limit stopped exploration (FSpec FR-411 "Evidence on a partial
  product"). `ranking` rows SHALL cover exactly the states the table
  names among the covered states; `policy` hints MAY omit any such state.
- A present `policy` hint SHALL use the existing `{state, choice}` row and
  an enabled action in the base profile's existing `TransitionIdentity`,
  reset or randomized-choice vocabulary, only where that base admits the
  form. It SHALL NOT invent an operation identity for an implicit terminal
  stutter or a post-state choice. A nonexistent or disabled hinted action
  SHALL reject `InequalityFails` at that state, even if another action
  would satisfy the bound. Duplicate, extraneous or structurally malformed
  rows SHALL retain FR-201's `Malformed` rejection and member locus.
- At a decided state, the exact value SHALL equal its payoff: 1 for targets
  and accepting decided states, 0 for non-target terminals, rejecting decided
  states and states of FR-1041's `U`, the payoff computed from the key for a
  measure base (FR-1043), and 0 for a reward base's target states. A bound
  document SHALL contain that payoff directionally: a `lower` value SHALL be
  at most the decided payoff and an `upper` value SHALL be at least the
  decided payoff. In particular, a measure bound document need not equal the
  decided payoff when outward rounding extends beyond it.
- Exact values of a probability base SHALL lie in [0,1]; exact values of a
  measure base with payoff `shifted` SHALL lie in `[−level, 1 − level]`.
  These exact-value ranges do not constrain entries in `lower` or `upper`
  documents: an outward-rounded entry MAY extend beyond the exact range only
  when it satisfies the applicable Bellman inequalities and other certificate
  conditions, the decided-state containment above, and, for the claim-side
  document, the threshold condition below. A reward base's values are
  nonnegative rationals in its comparison unit.

### Conditions

`Q_a(x, s)` is FR-201's one-step value of action `a`; under a workload, the
single resolved distribution. "Progress" at `s` means a positive-probability
successor of strictly smaller rank whose value is positive (FSpec FR-412
`lower`), or, for the fair-minimum upper, of any value (FSpec FR-412 "Fair
minimum"): it is required at every state outside `U` whose value is below
1, and `U`, the targets and the states with `y = 1` need none, so a cycle
that leads back to a positive state is ranked through its exit.

| Base optimization | `lower` (`x` at most the value) | `upper` (`y` at least the value) |
| --- | --- | --- |
| workload | `x(s) <= Q(x, s)`; `ranking`; progress at each named non-target state with `x > 0` | `Q(y, s) <= y(s)` |
| minimum | for every action `a`, `x(s) <= Q_a(x, s)` and progress under `a`; `ranking` | selected action `σ`: `Q_σ(y, s) <= y(s)` |
| maximum (with or without fairness) | selected action `σ`: `x(s) <= Q_σ(x, s)` and progress under `σ`; `ranking` | for every action `a`, `Q_a(y, s) <= y(s)` |
| expected reward, any optimization | `x(s) <= c(s) + Q(x, s)`, under every action for a minimum, under selected action `σ` for a maximum; no `ranking` | `c(s) + Q(y, s) <= y(s)`, under every action for a maximum, under selected action `σ` for a minimum; `ranking` for properness: a successor of positive probability and smaller rank under the workload, `σ`, or every action for a maximum |
| fair minimum (FR-1041) | for every action `a`, `x(s) <= Q_a(x, s)`, `x = 0` on `U`; no `ranking` | selected action `σ`: `Q_σ(y, s) <= y(s)` and progress under `σ` toward `U`, the targets and the states with `y = 1`; `ranking` |

- For timed expected elapsed time, an every-scheduler `AtLeast` claim SHALL
  retain the minimum objective and an `AtMost` claim SHALL retain the maximum.
  A finite lower on the maximum used to refute an `AtMost` claim SHALL carry
  FR-201's observation-progress ranking and FR-202's admitted continuation
  policy. Its initial value SHALL NOT be reported as a lower on the minimum.
  A partial lower on the minimum SHALL instead check the expected-reward
  lower inequalities under every enabled action, with unnamed successors at
  zero; its interval's upper end is `+∞`.

- For an `upper` on a minimum or a `lower` on a maximum, the checker
  SHALL independently rebuild every enabled action at each undecided
  covered state. A present hint SHALL select the action to check, and that
  action SHALL satisfy every applicable per-state condition together: its
  inequality and any progress, properness or rank condition required by
  the base. A failing hint SHALL reject with the applicable
  `InequalityFails` or `RankBroken` at that state even when another action
  satisfies all conditions; the checker SHALL NOT replace the hint.
- With no hint at that state, the checker SHALL accept the existential
  choice if and only if some rebuilt action satisfies every such condition,
  selecting and retaining the first satisfying action in canonical
  full-product-action order in its independently checked policy. If no
  action satisfies the inequality, it SHALL reject `InequalityFails` at
  that state; if some satisfy the inequality but none meets the required
  progress or rank conditions, it SHALL reject `RankBroken` there.
  Terminal-stutter-only states and intermediate states with multiple
  post-state choices SHALL use their existing semantic actions in this
  search without a policy row or a new wire action/carrier. The checker
  SHALL report the selected policy through its accepted check outcome;
  this adds no certificate field. Universal-action conditions elsewhere
  in the table SHALL still check every action.
- Over a bounded base (FR-201's bounded subset, the bounded fair profile,
  FR-1043's measure product) the undecided product is acyclic and decided
  states are absorbing. There the inequalities alone bound the value by
  induction on the remaining horizon, and a `lower` document's `ranking`
  SHALL instead equal the independently rederived remaining horizon, as
  FR-201's bounded rank rule states; no positive-value progress rule
  applies, so a measure's negative shifted payoffs are admitted.
- Why the conditions are sound: the value is the least fixed point of the
  one-step operator with the boundary values above. An `upper` vector is a
  pre-fixed point of the operator the table names (every action for a
  maximum, a policy's for a minimum, whose value is at least the minimum),
  so it dominates that least fixed point. A `lower` vector is a post-fixed
  point whose ranking makes the policy or every action reach the targets
  from every positive state with positive probability within its rank,
  which excludes the greatest-fixed-point solutions a cycle admits
  (FSpec FR-412, Funke, Jantsch and Baier). For the fair minimum the roles
  swap through `w = 1 − v` (FR-1041). For an expected reward they swap
  again: an improper scheduler has value `+∞` (FR-198), so a post-fixed
  point bounds every proper policy's unique fixed point from below with no
  ranking, while an upper vector needs the properness ranking, because a
  closed non-target class of cost 0 has the finite pre-fixed point 0
  although its value is `+∞` (FR-201's cyclic reward profiles use the same
  ranks). A non-target terminal has no continuation to a target and SHALL
  reject a finite expected-reward `upper` with `RankBroken` at that key,
  before a vacuous progress check or a zero boundary value can accept it.
- A `Lower` vector from interval iteration from below, or from dyadic
  backward induction rounded down, satisfies its inequalities, and its rank
  is the first iteration or position at which a state's value becomes
  positive; an `Upper` vector rounded up satisfies its own. EN-5 SHALL check
  construct evidence that satisfies these conditions when evidence writing is
  requested. Evidence writing does not invoke the independent checker.

### Pairing, side and results

- For a `finite-horizon-measure/v1` base, a `lower` or `upper` document is a
  bound on the exact values, not an exact-value document; its entries MAY be
  outside the payoff's exact range only under the conditions above.
- A document's claim value is read over every initial product key the
  checker derives from the checked subject, as FR-203 aggregates initial
  states: the least of the document's values at those keys under `AtLeast`
  and the greatest under `AtMost`, for the claim-side document and for its
  counterpart, whatever order the initial states are given in. An initial
  key that a partial-product `lower` does not name
  counts as the base's least value ("Document"). The checker SHALL keep each initial key's value with its acceptance,
  and EN-5 SHALL write one `ValueBounds` entry per initial state and binding
  with that pair's two values.
- The document on the claim's side SHALL meet the threshold inclusively at
  its claim value, so at every initial product key: `lower` for `AtLeast`
  (and for the `<= c` quantile's
  shifted payoff, at least 0), `upper` for `AtMost` (and for the `>= c`
  quantile's shifted payoff, below 0, or 0 with FR-201's tight-action
  search finding no activated state). At exactly 0, a search that reaches an
  activated state is not a missed threshold: the claim-side document is a
  rejected certificate, `InequalityFails` at FR-201's locus, the first
  activated state breadth-first, and EN-5 does not raise the precision for
  it. FR-201's checker checks one document
  at a time, told whether it is the claim side: the claim-side document
  meets its conditions and the threshold, and a claim-side document of the
  wrong kind is rejected `Malformed` at `kind`; the counterpart meets its
  conditions and no threshold.
- A `ValueBounds` result settles `proved` from the mathematically established
  interval. Evidence writing emits available `lower` and `upper` documents;
  independent checking, when explicitly requested, validates supplied
  documents and reports its own accepted or rejected result. Writing alone
  does not check, and checking does not require evidence writing. A proved
  result is `certified` only after an explicitly requested check accepts its
  evidence; otherwise it is `uncertified`. A `lower` proof found on a
  partial product (FSpec FR-411) SHALL settle `ValueBounds` with
  `exploration: Partial`, which FSpec FR-331 writes as
  `"exploration": "partial"`, and with `upper` the base's least upper
  bound: 1 for a probability base, `1 − level` for a `shifted` measure base,
  1 for a `fraction` payoff, and `+∞` for a reward or timed expected-elapsed
  base, written `"infinity"`
  as FSpec FR-418 writes an absent bound. The marker, not the value of
  `upper`, is what exempts the proof from its counterpart, so a fully
  explored `lower` whose upper end is 1 still carries one. The claim-side document missing its
  threshold SHALL make EN-5 raise the precision, up to
  `max_precision_bits`, and then settle `Incomplete(PrecisionBudget{lower,
  upper})` (FR-203). FR-1041's fair bounds are rounded at
  `max_precision_bits`, so a fair claim-side miss settles `PrecisionBudget`
  with no further raise. A rejection SHALL settle `inconclusive`,
  `CertificateRejected{rule, at}` with FR-201's rules and loci. The checker
  SHALL obey the caller's byte, state, edge, work, storage, representation
  and arithmetic limits and cancellation; a stop SHALL settle
  `incomplete` with its limit and no truth value.
- Identity SHALL be FR-201's structural `{node_id, model, ordinal}`; both
  documents carry the item's identity, and a mismatch in either SHALL
  refuse before enumeration. A changed `base` member SHALL refuse objective
  mismatch.

## Shared runtime

Every reported interval SHALL retain its exact endpoints, method and completeness. A request to write a partial bound cannot promote it to a checked equality. See [FR-127-AC-22](./FR-127-settle-a-model-check-verdict-as-a-terminal-record.md).

## Acceptance Criteria

Criteria that inspect emitted documents select evidence writing, and criteria
that assert checker results select independent checking. Without those
selections, the criteria cover the mathematical value and do not require an
artifact or check.

Certificate production and checking assertions below apply only when the
corresponding independent selectors are enabled.

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-1042-AC-1 | Over the cyclic `link` chain (from the undelivered state `s`, `1/3` each to `s`, delivered `g` and the stopped terminal `f`; value `1/2`) under `Even`, `probability >= rational(2,5) [eventually holds(m.delivered)]` with `max_rational_bits` 1 settles `proved`, `ValueBounds{lower, upper, …}` with `lower <= 1/2 <= upper`, and its `lower` and `upper` documents, `base.profile` `cyclic-dtmc-eventual/v1`, are each accepted by an independent `fsl-probability-check` invocation; changing one value in either document makes that checker reject it. | Test (TC-2065) |
| FR-1042-AC-2 | Over AC-1's chain, offered documents: `lower` `s` `7/16`, rank 1, with counterpart `upper` `s` `9/16` is accepted for `>= rational(2,5)`; `lower` `5/8` and `upper` `7/16` are rejected `InequalityFails` at `s`; `lower` `7/16` for `>= rational(1,2)` is rejected `ThresholdMissed` at `s`; `lower` without `ranking` is rejected `Malformed` at `ranking`; an `upper` document offered as the claim side of that `AtLeast` proof is rejected `Malformed` at `kind`; `f` at `1/16` in the `upper` document is rejected `InequalityFails` at `f`. | Test (TC-3151) |
| FR-1042-AC-3 | Over `W` (FR-1041-AC-1) with no fairness set, maximum `1/2`: for `probability <= rational(3,5)`, `upper` `s` `3/5` (both actions satisfy `Q_a(y) <= y`) with counterpart `lower` `s` `7/16`, policy `go`, rank 1, settles `proved`; `lower` `s` 1 with policy `wait` is rejected `RankBroken` at `s`; the `lower` `s` `7/16`, rank 1, without `policy` is accepted with independently selected `go`, because `wait` fails progress while `go` satisfies inequality and rank. For the minimum (0), `upper` `s` `1/4` with policy `wait` is accepted and with policy `go` rejected `InequalityFails` at `s`. | Test (TC-3151) |
| FR-1042-AC-4 | Over `W` under `fair strong go` (fair minimum `1/2`), `lower` `s` `2/5` with no ranking and counterpart `upper` `s` `3/5` with policy `go` and rank 1 prove `probability >= rational(2,5)`; `upper` `s` `1/4` with policy `wait` is rejected `RankBroken` at `s`. | Test (TC-3151) |
| FR-1042-AC-5 | A `Health` chain whose `ok` state stays `ok` with `9/10` per step (otherwise a fault): `probability >= 0.75 [always[0,2] holds(ok)]` (exact `81/100`) is proved by `lower` values `25/32` and `7/8` at the undecided keys of remaining horizon 2 and 1, ranks 2 and 1, with counterpart `upper` `7/8` and `15/16`, settling `ValueBounds{25/32, 7/8}`; the `lower` rank 2 changed to 3 is rejected `RankBroken` at that key, and `upper` `13/16` at horizon 2 is rejected `InequalityFails` there (`(9/10)(15/16) = 27/32 > 13/16`). | Test (TC-3151) |
| FR-1042-AC-6 | §15.1 with `max_rational_bits` 1,024 and `precision_bits` 64 (FR-197-AC-3, FR-203-AC-1) settles `proved`, `ValueBounds{…, BackwardInduction{64}}`, whose `lower` document (base `reachability/v1`, bounded `always`) ranks every undecided key by its remaining horizon and whose initial lower value is above `999/1000`; both documents are accepted by `fsl-probability-check` from the emitted package. | Test (TC-2066) |
| FR-1042-AC-7 | FR-201-AC-27's `Steady` long-run claim (exact `1800/1801`) with `max_rational_bits` 4 settles `Incomplete(LimitReached{MaxRationalBits, 4, exact_prob.max_rational_bits})` with no certificate, and not `proved`, `unsupported` or `failed`. A settlement handed a `lower` proof with no counterpart over a fully explored product settles `failed`, `runtime_invariant`/`established-invariant-broken`. | Test (TC-3151) |
| FR-1042-AC-9 | Over FR-201-AC-35's retry chain (`s` to itself and to `B` with `1/2` each, cost 1 on both; value 2), base `dtmc-expected-reward/v1`: `lower` `s` `15/8` with no ranking and counterpart `upper` `s` `9/4` with ranks `s` 1, `B` 0 prove `expected accumulate R until holds(B) >= 3/2` (`15/8 <= 1 + (1/2)(15/8)`, `1 + (1/2)(9/4) = 17/8 <= 9/4`); `upper` `s` `7/4` is rejected `InequalityFails` at `s`; `upper` without `ranking` is rejected `Malformed` at `ranking`. Over a closed non-`B` zero-cost self-loop reachable beside `B`, an `upper` row 0 there is rejected `RankBroken` at that state. | Test (TC-3151) |
| FR-1042-AC-10 | Over FR-1043-AC-2's `fast`/`slow` model at level 0.5 (shifted minimum `−1/16`), a `lower` document naming only the initial key at value 0 is rejected `InequalityFails` there: each unnamed successor counts as `−1/2`, so both actions give `−1/2`. | Test (TC-3151) |
| FR-1042-AC-11 | A `lower` proof found before `max_states` stopped exploration settles `ValueBounds` with `exploration: Partial` and no counterpart: over AC-1's chain with `upper` 1, over FR-1043-AC-2's level-0.4 `shifted` base with `upper` `3/5`, and over AC-9's reward chain with `upper` `+∞` written `"infinity"`; each result passes the backend-provider schema. Over FR-204-AC-2's no-operation cap-2 `MeanTime` oracle, let G be the checked bound-object clock predicate x >= 1 ms. The every-scheduler minimum is 1 ms: when `max_states` stops exploration after the lower proof is established, `expected elapsed until holds(G) >= 1 ms` settles certified `ValueBounds` with `exploration: Partial`, finite lower 1 ms, upper `"infinity"` and no counterpart; the executable fixture records the producing limit. Separately, FR-201-AC-81's finite maximum-side Lower document has initial value 5 ms and no finite upper: FR-202 replay at `expected elapsed until holds(G) <= 3 ms` settles `refuted` only when replay accepts that finite document and its matching geometric observation continuation, carries the replayed witness, and emits no infinite or fabricated finite `ExactValue`. Fresh independent `fsl-probability-check` invocations accept every emitted finite lower document, and the results pass the backend-provider schema. A fully explored `lower` proof over a base whose interval's upper end is 1 settles `proved` only with its counterpart. | Test |
| FR-1042-AC-8 | Pre-cancellation, cancellation during either document's check, and exhaustion of each caller limit settle `incomplete` with the actual limit and no truth value; either document with another identity refuses before enumeration, and either with a changed `base` member refuses objective mismatch. | Test (TC-3151) |
| FR-1042-AC-12 | For a bounded fraction mean over an initial terminal state with a false fraction predicate and window 2, the base's only continuation is terminal stutter and its value is 0. An `upper` minimum document with every value 0 and no policy rows, and a `lower` maximum document with every value 0, the rederived remaining-horizon ranks and no policy rows, are accepted. The checker retains the existing stutter action at each undecided key; no fabricated operation identity or new wire form is required. | Test |
| FR-1042-AC-13 | At an intermediate state with two enabled post-state choices `a` and `b`, their successors reach event success with probability `1/4` and `3/4`, respectively. With correct successor values and ranks, a minimum `upper` initial bound `1/2` with no hint is accepted selecting `a`, and a maximum `lower` bound `1/2` with no hint is accepted selecting `b`. Initial bounds `1/8` for the upper and `7/8` for the lower reject `InequalityFails` there because no action satisfies. Post-state selection needs no fabricated TransitionIdentity row. | Test |
| FR-1042-AC-15 | For `max_rational_bits = 128` and `max_precision_bits = 16`, both producer and replay accept interval-document scalars whose reduced numerator and denominator are at most 256 bits and refuse a scalar requiring 257 bits, naming `exact_prob.max_precision_bits`; with `max_rational_bits = 512` and `max_precision_bits = 16`, they accept a 512-bit scalar and refuse a 513-bit scalar, naming `exact_prob.max_rational_bits`; with `max_rational_bits = 256` and `max_precision_bits = 16`, they accept 256 bits and refuse 257 bits, naming `exact_prob.max_rational_bits` on equality. | Test (TC-2066) |
| FR-1042-AC-14 | In AC-3, minimum `upper` `s` `1/4` with hint `go` rejects `InequalityFails` although `wait` satisfies, and the same document without that hint accepts selecting `wait`. A nonexistent hint rejects `InequalityFails` even when an enabled action satisfies. Maximum `lower` `s` 1 with hint `wait` rejects `RankBroken`; removing the hint does not accept it, since no action satisfies both inequality and progress. When several actions satisfy every condition, an omitted hint selects the first in canonical full-product-action order. | Test |
| FR-1042-AC-16 | Over AC-1's chain, `lower` `s` `7/16` for the claim `probability >= rational(2,5)` is accepted when checked as the claim side; its `upper` counterpart `s` `9/16` is accepted when checked with the claim-side flag unset. The `lower` checked as claim side for `>= rational(1,2)` rejects `ThresholdMissed`, and the `upper` offered as claim side of the `AtLeast` claim rejects `Malformed` at `kind`. | Test (TC-3212) |
| FR-1042-AC-17 | Over AC-3's `W`, with no fairness set, for `probability <= rational(3,5) [eventually holds(delivered)]` under every scheduler, the maximum-probability `upper` document with `s = 3/5` and no policy is accepted as the claim-side document (both actions satisfy `Q_a(y) <= y`) with objective Maximum. Offering the minimum-probability `upper` document with `s = 1/4` and policy `wait` for this claim rejects objective mismatch, as the source Every AtMost claim maps to Maximum; the same minimum objective is not an admitted Every AtMost source mode (FR-201, closed cyclic-MDP eventual profile). The maximum-probability `lower` counterpart `7/16`, rank 1 and policy `wait` rejects `RankBroken`, while policy `go` is accepted with the claim-side flag unset. When no policy is supplied the checker retains its first satisfying action in canonical full-product-action order. | Test (TC-3212) |
| FR-1042-AC-18 | Over AC-1's chain, when exploration stops at `max_states`, a partial-product `lower` document for the initial key with value `7/16`, rank 1 and the correct identity is accepted as the claim side for `>= rational(2,5)` without a counterpart; settlement is `proved`, `ValueBounds` with `exploration: Partial` and `upper` 1. A fresh independent `fsl-probability-check` invocation accepts the emitted document; lowering its initial value below the threshold or changing its identity prevents proof. | Test (TC-3212) |
| FR-1042-AC-19 | In an expected-reward model where initial `s` pays 1 and moves to `r`, `r` pays 1 and moves to itself or terminal `B` with probability 1/2 each, the exact value is 3. A `lower` document naming `s` at 1 and boundary `B` at 0, but omitting undecided successor `r`, is accepted as the claim side for `expected total >= 1/2` because the omitted successor uses the base's least value 0. A full-product counterpart `upper` with values `s = 3`, `r = 2`, `B = 0` and properness ranks is accepted; changing the lower value at `s` to 2 rejects `InequalityFails`. | Test (TC-3212) |
| FR-1042-AC-20 | On FR-201-AC-35's retry chain, `expected accumulate R until holds(B) >= rational(3,2)` has exact value 2. With `max_rational_bits` 1 and `max_precision_bits` 16, EN-5 settles `proved`, `ValueBounds` whose interval encloses 2 and whose lower end meets 3/2; both emitted expected-reward documents are accepted by fresh independent `fsl-probability-check` invocations, and a one-value mutation is rejected. | Test (TC-3212) |
| FR-1042-AC-21 | Over FR-198-AC-3's one-action `Loop`, unbounded `probability >= rational(2,5) [eventually holds(goal)]` under every scheduler has exact value 1/2. With `max_rational_bits` 1 and `max_precision_bits` 16, EN-5 settles `proved`, `ValueBounds` enclosing 1/2 with the lower end meeting 2/5; both documents are accepted by fresh independent `fsl-probability-check` invocations, and a one-value mutation is rejected. | Test (TC-3212) |
| FR-1042-AC-22 | Over FR-1041-AC-1's `W` under `every scheduler fair strong go`, `probability >= rational(2,5) [eventually holds(delivered)]` has exact value 1/2. With `max_rational_bits` 1 and `max_precision_bits` 16, EN-5 settles `proved`, `ValueBounds` enclosing 1/2 with the lower end meeting 2/5; the `cyclic-mdp-fair-eventual/v1` documents are accepted by fresh independent `fsl-probability-check` invocations, and a one-value mutation is rejected. | Test (TC-3212) |
| FR-1042-AC-23 | Over FR-1043-AC-5's `Retry` under its workload, `mean of fraction holds(delivered) over [0, 2] >= rational(2,5)` has exact value 5/12. With `max_rational_bits` 1 and `max_precision_bits` 16, EN-5 settles `proved`, `ValueBounds` enclosing 5/12 with the lower end meeting 2/5; both `finite-horizon-measure/v1` fraction documents are accepted by fresh independent `fsl-probability-check` invocations, and a one-value mutation is rejected. | Test (TC-3212) |
| FR-1042-AC-24 | Over FR-1043-AC-2's `fast`/`slow` model under every scheduler, `quantile 0.4 of (steps from holds(true) until holds(delivered) within 4) <= 2` has shifted value `3/80`. With `max_rational_bits` 1 and `max_precision_bits` 16, EN-5 settles `proved`, `ValueBounds` with interval `[lower, upper]` satisfying `0 <= lower <= 3/80 <= upper`, where `lower` meets the claim-side threshold. The emitted `lower` and `upper` documents each retain `base.profile = "finite-horizon-measure/v1"`, `base.payoff = "shifted"`, `measure = {kind: "steps", window: 4, reward: null, unit: null, comparison: "le", threshold: 2, level: 2/5}`, the source-derived `minimum` optimization and empty fairness set; their initial values equal the reported interval endpoints. Canonical read/encode/read preserves both complete documents, and fresh independent `fsl-probability-check` invocations accept each. In the `lower` document, replacing only the `value` in the row keyed by the initial complete product key `K0` with the valid dyadic `1/16` is rejected `InequalityFails` at `K0`. | Test |
| FR-1042-AC-25 | Over the acyclic chain under a workload in which the undelivered `s` moves `1/2` each to delivered `g` and to the stopped terminal `f` (value `1/2`), `probability >= rational(2,5) [eventually holds(m.delivered)]` takes the unbounded `reachability/v1` base: `lower` `s` `7/16`, rank 1, and counterpart `upper` `s` `9/16` are accepted; `lower` `5/8` is rejected `InequalityFails` at `s`; the `lower` with `s` at rank 0 is rejected `RankBroken` at `s`; a `lower` without `ranking` is rejected `Malformed` at `ranking`. Where `max_states` stops exploration past a target but admits the graph that stops there, EN-5's `lower` keeps that base, names that graph's states alone and settles `exploration: Partial` with no counterpart. | Test (TC-3151) |
| FR-1042-AC-26 | Over a graph that fits `max_states`, for AC-1's chain, AC-25's chain and AC-1's chain under `probability >= rational(1,4) [eventually[0,1] holds(m.delivered)]` (value `1/3`), a `lower` that leaves a state of value 0 out of `values` and keeps its `ranking` row is rejected `Malformed` at `ranking`, and the same document without that row is accepted; over the bounded base each remaining rank is the named state's remaining horizon. Where `max_states` stops exploration and the offered certificate leaves a state of that graph out, EN-5's `lower` ranks its named states alone and is accepted. | Test (TC-3151) |
| FR-1042-AC-27 | Over a `finite-horizon-measure/v1` base, a claim-side document of the wrong kind is rejected `Malformed` at `kind`, whether it covers the whole stopped graph or part of it: a `lower` for `probability <= θ [C]` or for a `>= c` quantile, and an `upper` for `probability >= θ [C]` or for a `<= c` quantile. | Test (TC-3151) |
| FR-1042-AC-31 | With `max_rational_bits` 1, an every-scheduler `mean of fraction` claim with `<=` that holds, over a `finite-horizon-measure/v1` base, is settled by interval documents with `upper` as the claim-side document: it settles `proved`, `ValueBounds` whose interval encloses the exact mean and whose upper end meets the threshold. | Test (TC-3212) |
| FR-1042-AC-32 | Over FR-1043-AC-6's cyclic `link` model under every scheduler, with `max_rational_bits` 1 and `max_precision_bits` 16, a `quantile 0.9 of (steps from holds(true) until holds(m.delivered) within 4) >= 2` claim that holds, over a `finite-horizon-measure/v1` base with the `shifted` payoff, is settled by interval documents with `upper` as the claim-side document: it settles `proved`, `ValueBounds` whose interval encloses the exact shifted value `-17/30` and whose upper end is below 0, and fresh `fsl-probability-check` invocations accept the claim-side `upper` and the counterpart `lower`. | Test (TC-3212) |
| FR-1042-AC-33 | Over AC-25's acyclic chain without a workload, `probability >= rational(2,5) [eventually holds(m.delivered)]` under every scheduler uses the unbounded `reachability/v1` minimum base, and `probability <= rational(3,5) [eventually holds(m.delivered)]` uses its maximum base. The exact value is `1/2` for each. `fsl-probability-check` accepts the minimum claim-side `lower` and its `upper` counterpart, and accepts the maximum claim-side `upper` and its `lower` counterpart. | Test |
| FR-1042-AC-34 | For an acyclic `state-predicate/v1` base with nontrivial value `1/4`, the `lower` and `upper` value-bounds documents are each accepted by an independent `fsl-probability-check` process; the `lower` retains its required ranking and the `upper` carries none. Changing one value in the `lower` document is rejected. For `bounded-fair-eventual/v1` with value `24/25`, both documents are independently accepted, the `lower` retains the base's remaining-horizon ranking, the `upper` carries no ranking or policy, and the checked fairness set remains part of the complete base objective. Changing one value in the `lower` document is rejected. | Test (TC-3212) |
| FR-1042-AC-35 | Over FR-1041-AC-8's cyclic retry model `R` with `go`'s weights changed to reach `f`, `g` and `t` with `1/3` each and `t` returning to `s` with `1/3` (fair minimum `x = 1/3 + (1/3)(1/3)x = 3/8` at `s`) under `every scheduler fair strong go`, with `max_rational_bits` 1, `max_precision_bits` 16 and the product fully built (`max_states` 4 or 100), `probability >= rational(1,3)` and `probability >= rational(3,8)` `[eventually holds(g)]` settle `proved`, `ValueBounds` enclosing `3/8` with the lower end meeting the threshold: the fair-minimum `upper` is accepted because every state outside `U` whose value is below 1 has a successor of smaller rank under its action, `t` through `f` although `t` leads back to `s`. That `upper` with `s` alone lowered to value and rank 0 still meets `Q_wait(y) <= y` but is rejected `RankBroken` at `s`, because a zero value does not exempt a state outside `U` from progress; with `t`'s rank alone lowered to 0 it is rejected `RankBroken` at `t`. | Test (TC-3212) |
| FR-1042-AC-36 | Under a workload over two initial states whose expected costs to the target are 40 and 10 (retry loops paying 20 at probability 1/2 and 1 at probability 1/10), with `max_rational_bits` 5 and in both orders of the two states: `>= rational(5,1)` settles `proved`, `ValueBounds` with `lower <= 10 <= upper` and one entry per initial state whose interval encloses that state's value; the accepted `lower` document restated for the false claim `>= rational(15,1)` is rejected `ThresholdMissed` at the key of the state of cost 10; `>= rational(15,1)` does not settle `proved`; and `<= rational(15,1)` does not settle `proved`. Over two initial states with different reachability values, in both orders, an interval or exact document restated for a threshold between the two values is rejected `ThresholdMissed` at the least favourable initial key. | Test |
| FR-1042-AC-37 | Over AC-36's two-root reward subject, the public settlement constructors refuse two acceptances checked only as counterparts, a counterpart used as a partial proof, and any bound acceptance used as an exact proof. A full pair requires a checked claim-side acceptance and an opposite-kind counterpart for the same obligation and the same ordered initial-state identities: pairing different claims, different subjects with the same numeric indices, or different initial-state orders is refused even when row counts, bindings and numerical intervals agree. The matching claim/counterpart pair and a checked claim-side lower partial proof remain admitted. | Test |

## Dependencies

- [FR-201](FR-201-check-a-probability-certificate.md) supplies the base
  profiles and the rejection rules; [FR-197](FR-197-decide-finite-horizon-forms-by-exact-backward-induction.md)
  and [FR-198](FR-198-decide-unbounded-reachability-and-expected-rewards.md)
  the dyadic results; FSpec FR-412 the `lower` and `upper` conditions.

## References

- F. Funke, S. Jantsch and C. Baier, farkas certificates and minimal
  witnesses for probabilistic reachability constraints, TACAS 2020;
  S. Haddad and B. Monmege, interval iteration, 2018.
- Ticket: Linear QSL-2158.
