---
id: FR-198
title: "Decide unbounded reachability and expected rewards"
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
---
# FR-198: Decide unbounded reachability and expected rewards

## Description

EN-5 SHALL decide `Reach`, `ExpectedReward` and `MeanTime` forms (ADR-028 XF-4, XF-5)
using exact methods selected from the admitted product's structure. It SHALL
propagate deterministic chains and acyclic components directly, and SHALL use
a stationary quotient only when it proves the quotient preserves the objective
and its exact value. It SHALL apply sparse exact solving only to residual cyclic
strongly connected components. For MDPs, it SHALL perform qualitative
precomputation and maximal end-component analysis, then use exact policy
iteration on unresolved components, with exact policy evaluation and action
improvement, stopping at a policy no action improves or at
`max_policy_iterations`. Exact values within `max_rational_bits` decide the
claim, including equality with the threshold. When an exact route does not
decide within that budget, the applicable fallback applies as specified below
and in UR-1 to UR-7. Plain value
iteration with a convergence threshold SHALL never decide a verdict.

## Use case

EN-5 decides `Terminates` over every scheduler. The graph step finds that
the scheduler can keep the coin unflipped forever, so the minimum is 0 with
no arithmetic, and the item is refuted by the scheduler that always waits.

## Inputs

- FR-196's product for a `Reach`, `ExpectedReward` or `MeanTime` claim, and the
  fairness set when the claim states one (FR-200 transforms the objective).
  Digital timed subjects additionally retain ADR-028 §13a's derived TS-5
  observation admissibility, even with an empty authored fairness set.
- FR-203's limits: `max_iterations`, `precision_bits`,
  `max_precision_bits`, `max_rational_bits`, `max_policy_iterations`.

## Outputs

```rust
pub enum UnboundedResult {
    Exact { values: Vec<ExtRational>, policy: Option<Vec<(ProductKey, WitnessEntry)>> },   // UR-4
    Bounds { lower: Vec<Dyadic>, upper: Vec<Dyadic>, precision_bits: u32, sweeps: u64, policy: Option<Vec<(ProductKey, WitnessEntry)>> },
    PrecisionBudget { lower: Vec<Dyadic>, upper: Vec<Dyadic> },   // per product state
    Stopped(ExactProbLimit),
}
pub enum ExtRational { Finite(Rational), PlusInfinity }
```

## Behavior

### Derived timed observation admissibility

For FR-204 digital timed subjects, EN-5 SHALL apply ADR-028 §13a instead of
unrestricted memoryless extremum attainment. Results are infima/suprema over
almost-surely observation-admissible schedulers and the actual authored
fairness set, if any. Initial observation, resolved discrete steps and
IdleObserve check predicates; pure delays do not. Targets/failures are
observation edges; analysis absorption is not a public monitor/key. Recompute
the original digital continuation graph and its observation-admissible end
components before absorption. R is the almost-sure winning region for
reaching their union. Retain finite-prefix choices exactly when all
positive-probability successors stay in R. No waiting bound, clock-cap
inflation, fairness declaration or altered workload probability is added.

For Reach, maximize in R for the supremum; obtain the infimum by the
complement reachability of observation-admissible target-avoiding components,
with actual FR-200 fairness refinement where applicable. For elapsed-until,
minimize the target-reaching stochastic shortest path in R. For the
supremum, graph-recompute +infinity both for admitted positive-probability
target nonreachability and for any reachable pretarget positive-reward waiting
end component in R with an admissible exit. Its infinite wait may be
inadmissible; arbitrary finite waits followed by that exit make the
supremum unbounded. Otherwise collapse zero-reward waiting components and
use the finite exact methods below. Empty admissible continuations cannot
serve as a witness or be silently treated as an unrestricted extremum.

The objective's one-step operator uses the actual elapsed reward and a
terminal continuation0 on a goal observation edge, V(post-key) otherwise
(Reach uses terminal1). An equal post-key reached by pure delay is not a
goal. Initial B true terminates before reward. Recurrent admissibility is
checked on the original subject continuation, not an absorbed goal sink.

### Fairness over an expected elapsed claim with a quiescent goal

An origin `expected elapsed until holds(B)` claim under every scheduler with a
nonempty fairness set, over the `inf` profile, is decided like
the same claim without the fairness set when all the following premises hold,
because the two claims then have the same set of achievable values (below).
EN-5 SHALL establish each premise from the original admitted subject and the
selected binding before it reads a value:

- `B` reads discrete state only, never a clock. Every delay is free.
- Exactly one original initial state exists and every live model clock is zero
  there. Every live model clock is zero at every pretarget root: each
  operation effectively resets every live clock to zero, with the concrete
  reset-over-carry precedence, whether or not the objective reads it.
- Every feasible scheduled identity, a no-op included, has its full finite
  draw support enumerated, and each positive-probability draw has exactly one
  concrete post-state. The scheduler fixes an operation's total delay before
  that operation's draw. The legal total delays of each identity are
  completely partitioned into rational interval pieces, punctual pieces
  included, with one constant full draw/post law on each piece, and every
  window is bounded with a positive lower end.
- No reachable pretarget root is a lock, and none has an idle tail, including
  a state reached while waiting before an operation.
- Every reached target root is a quiescent tail: no operation is enabled at any
  nonnegative future delay and time can pass without end. Disabledness only at
  delay zero does not suffice.
- Every pretarget root passes the all-policy properness scan, for every
  `over` binding separately.

For properness, EN-5 SHALL start with target roots at rank zero and repeatedly
add a root only when **every** available macro action has **some**
positive-probability successor in an earlier rank. The scan covers every
reachable pretarget root, not a selected policy's support. If `n > 0`
pretarget roots all rank and `p` is the least positive branch probability then
`eta = p^n` gives `Pr(N > m*n) <= (1-eta)^m` for every causal policy, where
`N` counts operations before the first target observation. An initially true
target has value zero.

Fair schedulers are a subset of the schedulers the unrestricted claim ranges
over. Conversely, by properness every unrestricted scheduler reaches the
target after finitely many operations almost surely, with finite expected
elapsed time because every window is bounded. Following the target by idle
delays without end gives a scheduler with the same prefix and the same
elapsed value. It is fair with probability 1: no operation is enabled at any
instant of the idle tail, the instants inside its delays included
([FSpec FR-416](https://github.com/agent-ix/filament-specification)'s strong
fairness over time), and the paths that never reach the target have
probability zero. The two sets of achievable values are therefore equal, not
only their extrema, so every comparison the existing MeanTime route decides
on the unrestricted claim has the same truth value here. Fairness adds no
waiting bound and changes no draw law.

EN-5 SHALL settle such a claim exactly as it settles its fairness-free twin:
the same route, the same certificate scale, the same value and the same
`timed-product/v1` document, which retains the claim's fairness records. Where
the twin's own route is not built, the claim keeps the twin's stop. A
fair claim whose bound fails, or whose twin would search a refuting chain,
settles `Incomplete`, `RegionCause::Fairness`, `region_built=false`; no
refuting chain is built for a fairness set. Existing initial-state and
instance precedence remains that of
[FR-203](FR-203-bound-an-exact-run-and-settle-its-verdict.md).

Where a premise fails, the claim keeps the existing unbuilt fairness-region
stop: `Incomplete`, `RegionCause::Fairness`, `region_built=false`, with no
numeric verdict. This replaces no obligation for other forms, mixed or given
delays, or any other fairness behavior. The independent checker SHALL
establish the premises with its own code
([FR-921](FR-921-check-a-timed-product-certificate-without-the-engine.md)).
Both sides SHALL charge the source reconstruction, the retained vectors and the
scan to the request's work and storage limits (each pass has its own allowance of
them) and poll the original cancellation: a real exhausted limit, a source
refusal (an undefined read included) or a cancellation keeps its actual typed
cause, never `Fairness` and never `Unsupported`.

### Reachability

- EN-5 SHALL compute by graph algorithms alone `Prob0` and `Prob1` under a
  workload, and `Prob0A`, `Prob0E`, `Prob1A` and `Prob1E` over every
  scheduler, and fix the value 0 or 1 at those states.
- Over every scheduler, for a maximum it SHALL decompose the remaining
  states into maximal end components and collapse each one with no target
  state into one state that keeps the actions leaving it.
- EN-5 SHALL resolve deterministic chains and acyclic components by direct
  exact propagation, and SHALL reduce stationary equivalent states only when
  it establishes that the quotient preserves the objective and exact value.
  It SHALL solve only residual cyclic components with sparse exact arithmetic.
  Over every scheduler, it SHALL use exact policy iteration on unresolved
  components: evaluate a memoryless deterministic policy exactly, improve it
  action by action, and stop at a policy no action improves, at most
  `max_policy_iterations` times. Under a workload, it SHALL solve only the
  residual cyclic components. A completed exact route whose values stay within
  `max_rational_bits` decides the claim, a value equal to the threshold
  included. The linear-solve algorithm is an implementation choice; Bareiss
  elimination is not required by this criterion.
- With no fairness set, when that solve passes `max_rational_bits`
  ("Rational budget"), it SHALL iterate the Bellman operator from 0 and from
  1 at once over dyadic intervals at `precision_bits`, rounding outward, and
  stop when the interval at every initial product state lies on one side of
  the threshold, or at `max_iterations` sweeps. With a fairness set, a fair
  reachability result is exact when every value fits `max_rational_bits`;
  when an exact fair value exceeds it, EN-5 SHALL round the exact values
  outward to dyadic bounds at `max_precision_bits`, and the rule that a
  solve past the budget keeps none of its values does not apply
  ([FR-1041](FR-1041-certify-unbounded-fair-eventual-verdicts.md)). The
  exact fair values decide the verdict. When they meet the bound and those
  bounds at the initial state lie on the claim's side of the threshold, an
  end point equal to it included, it SHALL settle `ValueBounds` with a
  `Lower` and an `Upper` certificate (a rejected document and a partial
  product's `lower` proof settle as
  [FR-1042](FR-1042-certify-value-bounds-with-lower-and-upper-certificates.md)
  states). When they meet the bound but those bounds do not lie on the
  claim's side, it SHALL settle `Incomplete(PrecisionBudget{lower, upper})`
  with those bounds and no certificate; `max_precision_bits` is already
  their precision. A bound they fail SHALL settle `refuted` with FR-202's
  fair witness, which replays under the request's limits; a witness or
  document whose rationals exceed those limits SHALL settle
  `Incomplete(LimitReached{…})`. On a partial product the solved values are
  a lower completion, not the fair value: they settle only FR-1042's partial
  `lower` proof and otherwise stop at the exploration limit.
- `holds(A) until holds(B)` SHALL fix 0 at states where neither holds and
  read `B` states as targets; `always holds(P)` SHALL be decided as
  `1 − Pr(eventually holds(not P))` with minimum and maximum exchanged.

### Expected rewards

- EN-5 SHALL give the value `+∞` at every state that reaches `B` with
  probability below 1 under some scheduler, for a maximum, or under every
  scheduler, for a minimum, decided by the graph alone; under a workload,
  at every state outside `Prob1`.
- On the remaining states it SHALL collapse end components of zero reward,
  run exact policy iteration first, as for reachability, and, when that
  solve passes `max_rational_bits`, obtain an upper starting vector as sound
  value iteration does and run interval iteration with the reward added to
  the operator.
- A `<= c` bound SHALL fail and a `>= c` bound SHALL hold at an initial
  state whose value is `+∞`.

### Rational budget

These rules cover exact policy iteration, for probabilities and expected
rewards, under a workload and over every scheduler, for a claim with no
fairness set outside the derived TS-5 case;
[FR-1041](FR-1041-certify-unbounded-fair-eventual-verdicts.md) and ADR-028
§13a state those.

- `max_rational_bits` SHALL bound the magnitude bit length of a reduced
  rational's numerator and, separately, of its denominator (ADR-028 LM-1). A
  value is within the budget when each fits. A probability `v` and `1 − v`
  share a denominator that neither numerator exceeds, so both are within the
  budget or neither is.
- The budget SHALL apply to every state value and every one-step action value
  the solve computes. A solve that completes with all of them within it SHALL
  return `Exact`, whatever interval preceded it.
- A solve that computes a value past the budget SHALL keep none of its
  values: EN-5 SHALL NOT return them as `Exact`, nor round them into `Bounds`
  or `PrecisionBudget`. It SHALL run interval iteration from its starting
  vectors at `precision_bits` and, while the interval after `max_iterations`
  sweeps still contains the threshold, double the precision, up to
  `max_precision_bits`, and run it again. `max_iterations` bounds the sweeps
  at each precision. A `Bounds`
  result SHALL carry the enclosure and `precision_bits` of the iteration that
  decided it, and as `sweeps` the number of sweeps the claim's interval
  iteration ran at that precision and every earlier one; a `ValueBounds` proof
  from it SHALL record the method
  `IntervalIteration{precision_bits, sweeps}`. When a solve passes the budget
  and no higher precision remains, so that the interval at
  `max_precision_bits` still contains the threshold, an end point equal to it
  included, EN-5 SHALL return `PrecisionBudget` with that interval.
- Over several initial product states the interval iteration SHALL go on while
  the interval at any of them contains the threshold, and `PrecisionBudget`
  SHALL keep the ends of every state. The claim's interval EN-5 reports in
  `Incomplete(PrecisionBudget{lower, upper})` is the least lower and least
  upper end over the initial states for `>=`, and the greatest of each for
  `<=`, as FR-203 aggregates initial states. It encloses the claim's value; it
  lies wholly past the threshold when another initial state is the one that
  straddles, and the claim stays incomplete.
- A claim whose exact profile is not an
  [FR-1042](FR-1042-certify-value-bounds-with-lower-and-upper-certificates.md)
  base, such as a cyclic until or always claim, has no interval document;
  [FR-201](FR-201-check-a-probability-certificate.md) states its stop.
- For `always holds(P)`, an `Exact`, `Bounds` or `PrecisionBudget` result
  SHALL give the claim's own value or interval, not that of
  `eventually holds(not P)`.

### Result

- For the derived TS-5 case, a finite threshold refutation SHALL use an
  actual admitted FR-202 WitnessEntry policy. Exact-rational randomized
  choices are permitted with no authored fairness set; independently check
  every reachable recurrent induced-chain component has observation edges
  and meets actual fairness. A nonattained supremum is not assigned an
  inadmissible attaining policy. A positive waiting component supplies
  finite threshold evidence by mixing its waiting choices with a checked
  admissible exit/progress policy, with positive rational epsilon; evaluate
  the chain exactly and decrease epsilon until the finite bound is crossed,
  or return the actual precision/rational/policy budget stop. No fixed
  epsilon or waiting cap is a semantic restriction. The unrestricted policy
  selection rules below apply outside this derived case.

- The witness policy SHALL be the final policy of policy iteration or, from
  interval iteration, the action attaining the bound at each state in the
  final upper iterate (maximum) or lower iterate (minimum), ties broken by
  canonical transition order.
- For a maximum, EN-5 SHALL choose the policy on UR-2's collapsed MDP and
  expand it on the product: at each collapsed MEC, the chosen leaving
  action at the MEC state that owns it, and at every other MEC state the
  first action, in canonical order, on a shortest path inside the MEC to
  that state (ADR-028 UR-7).
- A dyadic interval from interval iteration SHALL yield a `Lower` and an
  `Upper` certificate candidate at once (FR-201).

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-198-AC-1 | §15.6 `Terminates`: the live state is in `Prob0E`, so the minimum of `Pr(eventually holds(p.done))` is 0 with no iteration and the policy takes `wait`; the maximum is 1 (`Prob1E`). `probability >= 0.95 [eventually holds(m.delivered)]` over `Link` gives the minimum `24/25`. | Test (TC-633) |
| FR-198-AC-2 | `Link`'s `cost` claim (FR-195-AC-2): the target `delivered or attempts = 2` is reached with probability 1 under every scheduler; the minimum is `11/10` (`send_a`) and the maximum `6/5` (`send_b`), exact, and the `<= 6/5` bound is met at equality. `expected accumulate cost until holds(m.delivered) <= 3` has value `+∞` under every scheduler, decided by the graph alone. For FR-196's no-fairness quiescent x>=1/cap2 elapsed oracle, infimum1 and supremum+infinity follow from the finite-wait component; the randomized 3/4-delay, 1/4-observe witness has exact initial value5>3 and observes almost surely. A claimed maximum3 and a delay-forever attaining witness fail. | Test (TC-633) |
| FR-198-AC-3 | A `Loop` model whose live state steps to itself, to `goal` and to `fail`, each with probability `1/3`, over every scheduler with one action, has `Pr(eventually holds(goal)) = 1/2`. Interval iteration's lower bound at the live state rises and its upper bound falls at each sweep, each bounding `1/2`; with `max_iterations` 3 and threshold `1/2`, policy iteration decides `1/2` at equality. Under a workload the same value comes from one exact solve. | Test (TC-633) |
| FR-198-AC-4 | With `max_policy_iterations` 0 and AC-3's equality threshold, the result is `Stopped(MaxPolicyIterations)`. Two runs of one request return equal results and equal policies. Exhausting the derived component or randomized-evidence construction budget returns the actual stop; it does not substitute a deterministic policy or observation bound. | Test (TC-633) |
| FR-198-AC-5 | A `Mec` model whose live state has the actions `a_stay`, back to itself with probability 1, and `b_exit`, to `goal` or `fail` with `1/2` each: over every scheduler the maximum of `Pr(eventually holds(goal))` is `1/2`, and the witness policy takes `b_exit` at the live state, though `a_stay` comes first in canonical order and attains the same iterate value. `probability <= 0.25` over the same event settles `refuted` on that policy, and its evidence replays. | Test (TC-633) |
| FR-198-AC-6 | Over ADR-028 §15.5 `Retx`, with the checked fairness set `[fair strong Msg::send]`, `expected elapsed until holds(m.delivered) >= 1 ms` settles `proved` at the fair minimum `10/9 ms`, and `expected elapsed until holds(m.delivered) <= 3 ms` settles `proved` at the fair maximum `20/9 ms`. Both `timed-product/v1` documents retain exactly that fairness set and their respective `minimum`/`maximum` optimization; the independent checker accepts each. The time invariant forces each attempt by 2 ms, and each attempt succeeds with probability `9/10`; fairness does not add a waiting bound or change either extremum. | Test |
| FR-198-AC-7 | Over AC-3's `Loop` with `max_iterations` 3 and threshold `1/2`, `max_rational_bits` 2 returns `Exact` with `1/2`, whose numerator takes one bit and denominator two. Over AC-1's `Link` under every scheduler, `probability >= rational(24,25) [holds(m.attempts <= 2) until holds(m.delivered)]` and `probability >= rational(24,25) [always holds(m.attempts <= 1 or m.delivered)]`, each with `max_rational_bits` 8, `max_iterations` 3 and the default precision limits, settle `proved`, `ExactValue{24/25}`, with no counterpart document: each threshold is the value, so no interval decides it, and 24 and 25 take five bits each. | Test (TC-633) |
| FR-198-AC-8 | Over `Loop`, `probability >= rational(12,25) [eventually holds(goal)]` under every scheduler runs with `max_rational_bits` 1 (the denominator of `1/2` takes two), `max_iterations` 100 and `precision_bits` 4. With `max_precision_bits` 16 the result is `Bounds` at `precision_bits` 8 with `sweeps` 103 (100 at precision 4, then 3 at 8), `12/25 < lower <= 1/2 <= upper` and `lower < upper`, and the item settles `proved`, `ValueBounds` with method `IntervalIteration{precision_bits: 8, sweeps: 103}`. With `max_precision_bits` 4 the result is `PrecisionBudget{lower, upper}` with `lower <= 12/25 <= upper`, and the item settles `incomplete` with that precision budget and no certificate. | Test (TC-633) |
| FR-198-AC-9 | Over AC-1's `Link` under every scheduler, `probability >= 0.95 [always holds(m.attempts <= 1 or m.delivered)]`, with `max_rational_bits` 4, `max_iterations` 100, `precision_bits` 4 and `max_precision_bits` 4, settles `incomplete`, `PrecisionBudget{lower, upper}` with `lower <= 24/25 <= upper`, and no certificate. | Test (TC-633) |
| FR-198-AC-10 | Over AC-2's `Link` `cost` claim under every scheduler, a Markov decision process whose minimum is `11/10` and maximum `6/5`, each run with `max_rational_bits` 3 (11 takes four bits), `max_iterations` 100, `precision_bits` 4 and `max_precision_bits` 4: `expected accumulate cost until holds(m.delivered or m.attempts = 2) >= 1` settles `proved`, `ValueBounds` with method `IntervalIteration` at `precision_bits` 4, with `1 <= lower <= 11/10 <= upper` and accepted `lower` and `upper` documents; `expected accumulate cost until holds(m.delivered or m.attempts = 2) <= rational(6,5)`, at the maximum itself, settles `incomplete`, `PrecisionBudget{lower, upper}` with `lower <= 6/5 <= upper`, and no certificate. | Test (TC-633) |
| FR-198-AC-11 | Fixture `Reset`: one original state with `late=false` and clock x=0; `send` requires `not late` and 1<=x<=2 ms, resets x, and sets `late` with probability 1/2, otherwise retries; x<=2 ms while not late; `late` is a quiescent tail and `fair strong send` is stated. By hand the value of a constant delay d is `V = d + V/2 = 2d`, so the fair elapsed minimum is 2 ms and the maximum 4 ms, and each claim settles `proved` exactly as its fairness-free twin does, on the twin's route and scale, with a document the independent checker accepts. A second original initial state settles `Incomplete`, `RegionCause::Fairness`, as does omitting x's reset, a draw with two posts, and a goal that reads a clock. | Test |
| FR-198-AC-12 | At a zero-reset pretarget root, `finish` after 1 ms reaches the target and `retry` after 1 ms returns to the root, with the named fair operation disabled everywhere. Retry forever is a divergent fair policy, and the all-action scan leaves this root unranked even though a finish-only policy is proper: `Incomplete`, `RegionCause::Fairness`. In the positive variant every identity reaches the target with probability 1/2 and retries with probability 1/2: rank 1, `eta = 1/2`, expected elapsed 2 ms. An initially true quiescent target has value zero. With `over` ranging over two instances of the fair operation's object, the other instance's enabled operation leaves the goal non-quiescent: `Incomplete`, `RegionCause::Fairness`. | Test |
| FR-198-AC-13 | In AC-11's `Reset`, replace the attempt window by 1<=x<=1 ms while keeping the invariant x<=2 ms. Every completed attempt reaches the target with probability 1/2, but waiting to x=2 reaches a lock, so the claim settles `Incomplete`, `RegionCause::Fairness`. Restoring 1<=x<=2 ms restores AC-11's value. | Test |
| FR-198-AC-14 | A reached goal at x=0 has no applying invariant, and a named fair operation has guard x>=1 ms and can leave the goal. The goal is not a quiescent tail (an operation is enabled at a future delay) although nothing is enabled at delay zero: `Incomplete`, `RegionCause::Fairness`. Giving that operation a data precondition false throughout the held goal state makes the goal a quiescent tail and admits the claim. | Test |
| FR-198-AC-15 | On AC-11's `Reset` a storage limit reached while reconstructing or retaining the roots settles `Incomplete(LimitReached)` naming the actual configured limit and setting, with no numeric verdict; cancellation retains its actual source. A sufficient allowance admits the claim. Neither becomes `RegionCause::Fairness` or `Unsupported`. Over the same `Reset` a bound that fails (`<= 3 ms` on a maximum of 4 ms) settles `Incomplete`, `RegionCause::Fairness`, never `Unsupported`. | Test |

## Dependencies

- ADR-028 XF-4, XF-5, UR-1 to UR-7, AR-2.
- [FR-196](FR-196-build-the-probabilistic-product.md),
  [FR-197](FR-197-decide-finite-horizon-forms-by-exact-backward-induction.md)
  (dyadic arithmetic and precision doubling).

## References

- FSpec half, which owns the semantics of the unbounded forms and the
  `+∞` rule: FSpec FR-411 (Linear STD-137).
- Owning ticket: Linear QSL-371.
