# QSL-5100 native exact probability inputs, version 1

Each request names its checked source inputs: an FSL unit, a Semantic IR 2.0.0
model package (version 1.0.0), and a complete initial snapshot for one
`Node` named `n` at `Node.at = 0`. Each exact request contains one item, so the
two MDP extrema can be timed in separate processes. The listed fractions are
the expected exact initial values. The ordinary requests leave independent
checking off; the sparse row also has an explicit checked request for
qualification evidence.

| Native analyze request | Storm and PRISM input | Property | Exact initial value | Reachable states / transitions |
| --- | --- | --- | ---: | ---: |
| [Sparse chain](sparse-chain/analyze.json) | [LargeSparse](../../qsl-5088/large-sparse.prism) with [matched property](sparse-chain/reference.props) | `P=? [ F (step = 10000) ]` | `1` | 10,001 / 10,001 |
| [Cyclic DTMC](cyclic-dtmc/analyze.json) | [R-5](../../../it/external_oracle/golden/r05-cyclic-chain.prism) | `P=? [ F "target" ]` | `2/3` | 4 / 6 |
| [MDP minimum](scheduler-mdp/minimum.analyze.json) | [R-6](../../../it/external_oracle/golden/r06-decision-reach.prism) | `Pmin=? [ F "target" ]` | `1/3` | 3 / 7 |
| [MDP maximum](scheduler-mdp/maximum.analyze.json) | [R-6](../../../it/external_oracle/golden/r06-decision-reach.prism) | `Pmax=? [ F "target" ]` | `1/2` | 3 / 7 |

## Mapping

- **Sparse chain.** `Node.at` maps to the PRISM model's `step`. From positions
  0 through 9,999, the sole operation `advance` moves to the next position
  with probability one. Position 10,000 is the target. FSL's terminal stutter
  and PRISM's deadlock repair both add the same unit self-loop there. Both
  requests therefore have 10,001 reachable states and 10,001 transitions,
  and the exact initial probability of eventually reaching the target is 1.
  The FSL claim checks the exact lower bound `999/1000`; this is strictly below
  the exact value and avoids the language's equivalent `always` spelling for
  a threshold of 1. The ordinary request leaves independent checking disabled.
  [The checked request](sparse-chain/checked.analyze.json) opts in separately
  for qualification acceptance and evidence.
- **Cyclic DTMC.** `Node.at` maps directly to `s`. The `Coins` workload
  selects the sole enabled operation at each nonterminal position. At 0,
  `first` sends equal mass to 1 and 2. At 1, `second` sends equal mass to 0
  and 3. Positions 2 and 3 stutter. Position 2 is the target. The proof
  threshold is exactly `2/3`.
- **Scheduler-sensitive MDP.** FSL positions 0, 2 and 3 map to field indices
  0, 1 and 2. At 0, `safe` (`c0_0`) gives masses `1/2`, `1/4`, `1/4`
  to native positions 0, 2 and 3. `risky` (`c0_1`) gives masses `1/3` and
  `2/3` to positions 2 and 3. Both end positions stutter and position 2
  is the target. An every-scheduler lower bound selects the minimum, and
  an every-scheduler upper bound selects the maximum. Each threshold
  is the exact extremum.

The four field properties use infinite-path semantics. Their proof subjects
carry no rewards or fairness conditions, and the inputs use no randomness
apart from the declared probability distributions.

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
fsl analyze --format json sparse-chain/checked.analyze.json
fsl analyze --format json cyclic-dtmc/analyze.json
fsl analyze --format json scheduler-mdp/minimum.analyze.json
fsl analyze --format json scheduler-mdp/maximum.analyze.json
fsl analyze --format json cyclic-dtmc/negative-reward.analyze.json
```

The requests use the linked product's published defaults. A qualification
run must record the effective limits and release identity and retain the phase
receipt, exact certificate, process wall time and resource observations. The
fixtures define inputs and expected semantics; qualification requires the
recorded public runs.
