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

EN-5 SHALL decide `Reach`, `ExpectedReward` and `MeanTime` forms (ADR-028 XF-4, XF-5) by
qualitative precomputation, maximal end-component collapse, exact policy
iteration with exact sparse linear solves while its values stay within
`max_rational_bits`, and, when that solve passes the budget, interval
iteration over dyadic intervals with outward rounding (UR-1 to UR-7). Plain value iteration with a
convergence threshold SHALL never decide a verdict.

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
    PrecisionBudget { lower: Dyadic, upper: Dyadic },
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

### Reachability

- EN-5 SHALL compute by graph algorithms alone `Prob0` and `Prob1` under a
  workload, and `Prob0A`, `Prob0E`, `Prob1A` and `Prob1E` over every
  scheduler, and fix the value 0 or 1 at those states.
- Over every scheduler, for a maximum it SHALL decompose the remaining
  states into maximal end components and collapse each one with no target
  state into one state that keeps the actions leaving it.
- It SHALL first run policy iteration in exact rationals: evaluate a
  memoryless deterministic policy by fraction-free elimination (Bareiss),
  improve it action by action, and stop at a policy no action improves, at
  most `max_policy_iterations` times. Under a workload it SHALL run one
  exact linear solve. A solve whose values all stay within
  `max_rational_bits` decides the claim, a value equal to the threshold
  included.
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

## Dependencies

- ADR-028 XF-4, XF-5, UR-1 to UR-7, AR-2.
- [FR-196](FR-196-build-the-probabilistic-product.md),
  [FR-197](FR-197-decide-finite-horizon-forms-by-exact-backward-induction.md)
  (dyadic arithmetic and precision doubling).

## References

- FSpec half, which owns the semantics of the unbounded forms and the
  `+∞` rule: FSpec FR-411 (Linear STD-137).
- Owning ticket: Linear QSL-371.
