# QSL-5100 native exact probability inputs, version 1

Each request names an FSL unit, a Semantic IR 2.0.0 model package and a
complete initial snapshot. Each exact request contains one item, so the
two MDP extrema can be timed in separate processes. The listed fractions are
the expected exact initial values. The ordinary requests leave independent
checking off.

| Native analyze request | Storm and PRISM input | Property | Exact initial value | Reachable states / transitions |
| --- | --- | --- | ---: | ---: |
| [Sparse chain](sparse-chain/analyze.json) | [LargeSparse](../../qsl-5088/large-sparse.prism) with [matched property](sparse-chain/reference.props) | `P=? [ F (step = 10000) ]` | `1` | 10,001 / 10,001 |
| [Cyclic DTMC](cyclic-dtmc/analyze.json) | [R-5](../../../it/external_oracle/golden/r05-cyclic-chain.prism) | `P=? [ F "target" ]` | `2/3` | 4 / 6 |
| [Expected reward](cyclic-dtmc/reward.analyze.json) | [R-5 with costs](cyclic-dtmc/reward.prism) | `R{"cost"}=? [ F "done" ]` | `8/3` | 4 / 6 |
| [MDP minimum](scheduler-mdp/minimum.analyze.json) | [R-6](../../../it/external_oracle/golden/r06-decision-reach.prism) | `Pmin=? [ F "target" ]` | `1/3` | 3 / 7 |
| [MDP maximum](scheduler-mdp/maximum.analyze.json) | [R-6](../../../it/external_oracle/golden/r06-decision-reach.prism) | `Pmax=? [ F "target" ]` | `1/2` | 3 / 7 |
| [Stationary sparse chain](stationary/analyze.json) | [NoFault-1000](../../qsl-5088/nofault-1000.prism) | `P=? [ G "healthy" ]` | `(9999999/10000000)^1000` | 2,001 / 3,001 in the horizon-expanded reference |

## Mapping

- **Sparse chain.** `Node.at` maps to the PRISM model's `step`. From positions
  0 through 9,999, the sole operation `advance` moves to the next position
  with probability one. Position 10,000 is the target. FSL's terminal stutter
  and PRISM's deadlock repair both add the same unit self-loop there. Both
  requests therefore have 10,001 reachable states and 10,001 transitions,
  and the exact initial probability of eventually reaching the target is 1.
  The FSL claim checks the exact lower bound `999/1000`; this is strictly below
  the exact value and avoids the language's equivalent `always` spelling for
  a threshold of 1.
- **Cyclic DTMC.** `Node.at` maps directly to `s`. The `Coins` workload
  selects the sole enabled operation at each nonterminal position. At 0,
  `first` sends equal mass to 1 and 2. At 1, `second` sends equal mass to 0
  and 3. Positions 2 and 3 stutter. Position 2 is the target. The proof
  threshold is exactly `2/3`.
- **Expected reward.** The cyclic graph charges 1 on departure from 0 and 2
  on departure from 1. Both absorbing states are targets. Starting at 0 or 1,
  the remaining costs satisfy `x0 = 1 + x1 / 2` and `x1 = 2 + x0 / 2`,
  giving `x0 = 8/3`. Target stutters carry zero reward.
- **Scheduler-sensitive MDP.** FSL positions 0, 2 and 3 map to field indices
  0, 1 and 2. At 0, `safe` (`c0_0`) gives masses `1/2`, `1/4`, `1/4`
  to native positions 0, 2 and 3. `risky` (`c0_1`) gives masses `1/3` and
  `2/3` to positions 2 and 3. Both end positions stutter and position 2
  is the target. An every-scheduler lower bound selects the minimum, and
  an every-scheduler upper bound selects the maximum. Each threshold
  is the exact extremum.
- **Stationary sparse chain.** The native physical state is healthy at 0
  and becomes absorbing at 1 after a fault. Every healthy tick has the same
  survival probability. The native event carries the 1,000-position horizon
  separately from the physical state. The reference unrolls that horizon
  into `step` and retains the step at which each absorbing fault occurs.
  Both claims require all 1,000 transitions to remain healthy.

The unbounded probability rows use infinite-path semantics. The inputs use
no fairness conditions or randomness apart from the declared probability
distributions.

## Delivery and protocol objectives

| Native analyze request | Matched reference | Objective | Exact initial value |
| --- | --- | --- | ---: |
| [Deliver minimum](link/minimum.analyze.json) | [Link](../../qsl-5088/deliver.prism) | `Pmin=? [ F<=2 "delivered" ]` | `24/25` |
| [Deliver maximum](link/maximum.analyze.json) | [Link](../../qsl-5088/deliver.prism) | `Pmax=? [ F<=2 "delivered" ]` | `99/100` |
| [DeliverEven](link/even.analyze.json) | [Even](../../qsl-5088/deliver-even.prism) | `P=? [ F "delivered" ]` | `391/400` |
| [Bounded retransmission](brp/analyze.json) | [Sender projection](brp/mapping.md) | Probability of sender non-success | `1 - (1 - (149/5000)^3)^16` |
| [Shared coin](consensus/analyze.json) | [Two participants](consensus/mapping.md) | Minimum probability that both decide one | `49/128` |

The link stops on delivery or after two attempts. Bounds on every scheduler
select the minimum for `>=` and the maximum for `<=`. The failure rates are
`1/5` and `1/10`. Equal action weights give `3/20` per attempt. Squaring
each failure rate and taking its complement gives the three exact values.

## Negative reward refusal control

[The refusal request](cyclic-dtmc/negative-reward.analyze.json) reuses the
cyclic graph with `first` reward `dest - 2` and `second` reward `1`.
FR-185 requires `invalid_probabilistic_model` / `negative-reward` at
`first(dest = 1)` before EN-5 runs. FR-187 applies the same refusal when a
domain first becomes finite during model admission. An accepted signed
mixed-reward workload requires a separate admission and evidence contract.

## Running the inputs

From this directory, run each request through the public writer:

```sh
fsl analyze --format json sparse-chain/analyze.json
fsl analyze --format json cyclic-dtmc/analyze.json
fsl analyze --format json cyclic-dtmc/reward.analyze.json
fsl analyze --format json scheduler-mdp/minimum.analyze.json
fsl analyze --format json scheduler-mdp/maximum.analyze.json
fsl analyze --format json link/minimum.analyze.json
fsl analyze --format json link/maximum.analyze.json
fsl analyze --format json link/even.analyze.json
fsl analyze --format json brp/analyze.json
fsl analyze --format json consensus/analyze.json
fsl analyze --format json stationary/analyze.json
fsl analyze --format json cyclic-dtmc/negative-reward.analyze.json
```

Record the exact result, process wall time and peak resident memory from the
ordinary product run. Compare the exact result with the expected value above
or the named refusal for the negative reward request. On matched rows, the
product wall time must be at most the exact Storm and PRISM wall times.
Record timeouts as misses.
