# QSL-5100 native exact probability inputs, version 1

Each request names its checked source inputs: an FSL unit, a Semantic IR 2.0.0
model package (version 1.0.0), and a complete initial snapshot for one
`Node` named `n` at `Node.at = 0`. Each exact request contains one item, so the
two MDP extrema can be timed in separate processes. The listed fractions are
the expected initial values in the exact certificate.

| Native analyze request | Storm and PRISM input | Property | Exact initial value | Reachable states / transitions |
| --- | --- | --- | ---: | ---: |
| [Sparse chain](sparse-chain/analyze.json) | [LargeSparse](../../qsl-5088/large-sparse.prism) | `P=? [ G "healthy" ]` | `1` | 10,001 / 10,001 |
| [Cyclic DTMC](cyclic-dtmc/analyze.json) | [R-5](../../../it/external_oracle/golden/r05-cyclic-chain.prism) | `P=? [ F "target" ]` | `2/3` | 4 / 6 |
| [MDP minimum](scheduler-mdp/minimum.analyze.json) | [R-6](../../../it/external_oracle/golden/r06-decision-reach.prism) | `Pmin=? [ F "target" ]` | `1/3` | 3 / 7 |
| [MDP maximum](scheduler-mdp/maximum.analyze.json) | [R-6](../../../it/external_oracle/golden/r06-decision-reach.prism) | `Pmax=? [ F "target" ]` | `1/2` | 3 / 7 |

## Mapping

- **Sparse chain.** `Node.at` maps to the field model's `step`. For positions
  0 through 9,999 the sole operation `advance` goes to the next position with
  probability one. At 10,000 FSL has no enabled action, so its weighted
  kernel adds a unit stutter. Storm and PRISM repair the final deadlock with
  the same self-loop. The predicate `n.at >= 0` holds on the whole state
  domain, matching the constant `healthy` label. The FSL request asks for an
  exact certificate for the lower bound `9/10` under `Walk`, whose only
  possible choice is `advance`.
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
