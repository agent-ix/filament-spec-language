---
id: FR-199
title: "Decide long-run fractions by bottom components"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-023
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-028
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-196
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-198
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-407
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-204
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-921
    type: references
---
# FR-199: Decide long-run fractions by bottom components

## Description

EN-5 SHALL decide a `long-run fraction` claim, unweighted or `weighted by
R`, exactly (ADR-028 XF-6, LR-1 to LR-5): under a workload by the
stationary distribution of each bottom strongly connected component (BSCC),
over every scheduler by each maximal end component's (MEC's) optimal
fraction through Dinkelbach's parametric method over exact policy
iteration, and in both cases by combining the component values with §7's
reachability. EN-5 SHALL settle the result as a proof or a refutation that
carries no coverage.

The actual-delay timed form uses the duration-preserving projection and
independent certificate conditions below; an unproved dense abstraction is
not admitted by the finite-MDP numerical method alone.

## Use case

EN-5 decides ADR-024 §7.3's `LongRun` claim. It finds one BSCC, solves for
its stationary distribution exactly, gets `1800/1801`, and proves the claim
with a gain–bias certificate the checker verifies by two equalities.

## Inputs

- FR-196's product for a `LongRunFraction` claim, and FR-203's limits.

## Outputs

```rust
pub struct LongRunResult {
    pub components: Vec<ComponentValue>,
    pub value: Vec<ExtRational>,                  // per initial state and binding
    pub policy: Option<Vec<ActionChoice>>,
    pub gain_bias: Vec<GainBias>,                  // per component, for the certificate
}
pub struct ComponentValue { pub states: Vec<ProductStateId>, pub rho: Rational }
pub struct GainBias { pub gain: Rational, pub bias: Vec<(ProductStateId, Rational)> }
```

For the unweighted workload result, `gain` is the original indicator
reward's average `rho`, as in AC-1. FR-201's closed DTMC long-run document
retains that gain. Its checker subtracts the component value to obtain
ADR-028 CE-3's centered reward and zero gain; it SHALL NOT serialize zero
in place of the result's gain or require a second solver result format.

For a weighted workload result, the same transported `gain` is the
dimensionless ratio `rho = pi(R*[P])/pi(R)`, as retained by the existing
`LongRunResult`, rather than the numerator payoff `pi(R*[P])`. Its bias
uses the checked weight unit and the centered immediate reward
`E[R | s] * ([P(s)]-rho)`, with zero stationary mean. FR-201's separate
weighted document checks those equations and positive component weight;
the zero centered mean does not replace the transported ratio by zero.

## Behavior

- For a lower-bound claim, EN-5 SHALL read the expectation of the pathwise
  liminf fraction; for an upper bound it SHALL read the expectation of the
  pathwise limsup. Over every scheduler it SHALL compare the infimum and
  supremum, respectively, retaining all admitted history-dependent randomized
  schedulers. These are two directional quantities, equal to the ordinary
  limit where it exists (FSpec FR-407). The existing zero recurrent-weight
  fallback below applies before this reading; finite-window zero-weight
  semantics do not change. A timed locked run has long-run value 0.
- Under a workload, EN-5 SHALL decompose the DTMC into BSCCs and give each
  BSCC `C` the value `π_C(R · [P]) / π_C(R)`, with `π_C` its stationary
  distribution from an exact linear solve; unweighted, `R = 1`.
- Over every scheduler, it SHALL decompose the MDP into MECs and give each
  MEC its optimal fraction over the schedulers that stay in it: Dinkelbach's
  method, each round solving the mean-payoff problem for the reward
  `R · ([P] − ρ)` by exact policy iteration and updating `ρ`, until the
  optimal gain is 0.
- In a reward-weighted MEC with both positive-weight internal actions and
  zero-action end components, the positive-denominator optimization SHALL
  retain a positive recurrent attainer independently of zero-denominator
  policies. EN-5 SHALL also compute each maximal zero-action end component's
  exact minimum or maximum unweighted fraction and combine their extremum with the positive
  optimum by the item's minimum or maximum. It SHALL retain the primary
  proof policy separately from the scheduler attaining the combined result
  used for a refutation (FSpec FR-412-AC-33, AC-46 and AC-47).
- It SHALL combine the component values as an expected terminal reward with
  `ρ_C` at each component: `Σ_C Pr(reach C) · ρ_C` under a workload, and the
  minimum or maximum of it over every scheduler, by FR-198.
- A component in which every cycle has total weight 0 under `R` SHALL take
  the value of its unweighted fraction `π_C([P])`: the limit of
  `π_C((R + ε) · [P]) / π_C(R + ε)` as `ε → 0`, the one value that is
  continuous in the weights (FSpec FR-411). It is constant on the component,
  as every component value is, and it is certified by the component's
  unweighted gain–bias pair (FR-201). No component settles `unsupported` for
  its weights.
- The result SHALL keep, per component, the gain–bias pair that certifies
  its value (FR-201), and over every scheduler the policy that attains it.

### Actual-delay ratios on reset positions

For [FR-204](FR-204-check-probabilistic-timed-automata-through-digital-clocks.md)'s
class R, EN-5 SHALL optimize
[FR-196](FR-196-build-the-probabilistic-product.md)'s actual-delay numerator
and denominator, not a reward lookup or a count of symbolic transitions.
Within each maximal nonterminal component it SHALL use exact ratio policy
evaluation/Dinkelbach updates and SHALL combine the component values by the
expected terminal-reward quotient, including exits to better components.
Distinct recurrent outcomes SHALL be combined by their reach probabilities,
not by pooling their residence weights.

The transported gain SHALL equal the dimensionless component ratio rho, as
the existing result type does. Its centered gain is transported gain minus
rho, exactly 0; its signed bias is in the checked time unit. The producer
SHALL retain the component policies and the top continuation required by
[FR-920](FR-920-emit-a-timed-product-probability-certificate.md), and SHALL
emit a timed result only after
[FR-921](FR-921-check-a-timed-product-certificate-without-the-engine.md)'s
independent ratio and realization checks accept it. A zero-time timed
alternative cannot acquire the named-reward fallback in place of the
normative lock/progress reading.

### Positive-progress finite elapsed graphs

When optimizing a rebuilt finite elapsed graph, EN-5 SHALL exclude a recurrent
policy with zero elapsed denominator from ratio candidates, without rejecting
other positive-progress policies of the same MEC. It SHALL check every
internal action's centered Bellman inequality and select a tight policy with
positive elapsed in every reachable bottom class. A feasible bias whose tight
actions admit no such policy SHALL NOT end the bias search. A maximal MEC
whose internal actions all have zero elapsed SHALL offer only its exits in
the quotient, with no invented stay payoff. The source independently owns
lock classification; a closed zero-elapsed nonterminal graph supplies no
positive-progress numerical solution. These rules do not change the
unweighted or named-reward zero-weight fallback.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-199-AC-1 | `LongRun` under `Steady` has one BSCC `{up, down}` with `π = (1800/1801, 1/1801)` and value `1800/1801`; its gain–bias pair is gain `1800/1801` at both states, bias 0 at `up` and `−2000/1801` at `down`. | Test (TC-634) |
| FR-199-AC-2 | An `Avail2` variant with two repairs, `repair_fast(ok: Boolean)` with `random Server::repair_fast(ok) ~ { true: 9, false: 1 };` and `repair_slow(ok: Boolean)` with `random Server::repair_slow(ok) ~ { true: 1, false: 1 };`, has over every scheduler the minimum `1000/1001` (always `repair_slow`) and the maximum `1800/1801`; under a workload weighting both repairs 1 its value is `1400/1401`. | Test (TC-634) |
| FR-199-AC-3 | `long-run fraction holds(v.up) weighted by duration >= 0.999` over a variant of `Avail` with `duration` 1 on `tick` and 3 on `repair` weights each position by the step that leaves it, giving `π_up / (π_up + 3 π_down)`, exact. A variant whose only reachable cycle carries `duration` 0 gives that component its unweighted fraction, settles a verdict with a checked certificate, and never `Unsupported(ZeroWeightComponent)` (FR-199-AC-4). | Test (TC-634) |
| FR-199-AC-4 | Over the `Avail` variant of AC-3 whose only reachable cycle carries `duration` 0, `long-run fraction holds(v.up) weighted by duration >= 0.999` has the value of the unweighted `LongRun`, `1800/1801`, settles `proved`, and its certificate passes the independent checker `tools/fsl-probability-check`. | Test (TC-2177) |
| FR-199-AC-5 | The checker derives which bottom components have zero weight from the checked rewards and trusts no producer flag: over the `Avail` variant whose only reachable cycle carries `duration` 0, a document copied from the positive-weight variant (rebound to this claim) is not accepted, and the variant's own document is accepted only after the checker finds every weight of the component 0 and verifies its unweighted gain–bias pair. | Test (TC-2177) |
| FR-199-AC-6 | The `Avail2` variant of AC-2, with reward `cost` equal to 1 on `tick`, 1 on `repair_fast`, and 3 on `repair_slow`, decides `long-run fraction holds(v.up) weighted by cost` over every scheduler: the minimum is `1000/1003` (always `repair_slow`) and the maximum is `1800/1801` (always `repair_fast`). Each bound has an independently checked weighted MEC certificate. | Test (TC-2177) |
| FR-199-AC-7 | A unit-delay two-mode model with lower/upper readings and a history alternating true/false blocks of length 2^(2^k) has pathwise liminf 0 and limsup 1. Every history remains admitted; the two reading functions are defined, while convergent finite-chain results and the existing zero-reward fallback retain their values. | Test |
| FR-199-AC-8 | An initial equal-probability branch to cycles with true/false durations (1,3) and (6,2) gives expected delay ratio 1/2, not the pooled 7/12. Each component transports gain equal to its ratio and a bias in the checked time unit. | Test |
| FR-199-AC-9 | A finite two-state elapsed MEC with false t offering a zero move to true s or an elapsed-1 self-loop, and s offering a zero self-loop or an elapsed-1 move to t, has extrema 0 and 1. The minimum's first feasible bias h(t)=h(s)=0 has no proper tight route from s; the search continues to h(s)-h(t)=1 and selects the elapsed-positive route. The complementary maximum has the dual result, and a true state offering zero-self before elapsed-1-self selects positive progress at ratio 1. | Test |
| FR-199-AC-10 | A zero-elapsed MEC with a zero self-loop and a leaky exit of probabilities 1/2 back to itself and 1/4 each to decided payoffs 0 and 1 has elapsed value 1/2 under both extrema, no recurrent ratio component, and a proper exit policy. With one exit no strategy search is needed, so a zero policy-iteration budget does not invent a search stop. Its positional minimum remains 0. A closed zero-elapsed nonterminal graph does not acquire a numerical lock payoff. | Test |

## Dependencies

- ADR-028 XF-6, LR-1 to LR-5, RU-5; ADR-024 PF-6.
- [FR-196](FR-196-build-the-probabilistic-product.md),
  [FR-198](FR-198-decide-unbounded-reachability-and-expected-rewards.md).

## References

- FSpec half, which owns the long-run semantics and `ZeroWeightComponent`:
  FSpec FR-411 (Linear STD-137).
- Owning ticket: Linear QSL-371.
