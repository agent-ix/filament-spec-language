---
id: FR-188
title: "Draw weighted choices with the FSpec sampler"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-022
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-014
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-024
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-101
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-187
    type: depends_on
---
# FR-188: Draw weighted choices with the FSpec sampler

## Description

FR-101's sampler SHALL draw a step of a probabilistic model as a sequence of
weighted choices (ADR-024 ST-2): one for the operation by workload weight,
one for the scheduled identity uniformly within the operation, then one per
random parameter by its weights in declared order. Each choice SHALL select
by exact integer weights with rejection, from the
`filament.simulation.sampler/v1` generator, selected by its identity, whose
preimage carries a choice index within the step, so every draw is exact,
independent of the others and reproducible from the seed. A choice over one
item selects it without a draw and takes no choice index, so the indices
count the choices that draw. FSpec's generator definition owns the preimage,
the index rule and the vectors.

## Use case

EN-4 samples a `Service` behaviour from seed 7, trace index 12. At each step
it draws the operation, then `d`, then `outcome`, and records the drawn
values. A replay of the same seed and trace index draws the same values;
with every weight 1 and one choice per step the draw equals FR-101's uniform
selection.

## Inputs

- A seed, a trace index, a step number, a choice index and a list of
  positive exact rational weights.
- For a sample, the sampler's `DefinitionRef` (FR-101's `filament_semantic_value::selection`).

## Outputs

```rust
pub struct ChoicePoint { pub seed: u64, pub trace: u64, pub step: u64, pub choice: u32 }
pub struct TotalAboveDrawRange { pub total: Integer } // filament-exact; the scaled total N, above 2^256
pub enum WeightsRefusal {
    Empty,                                  // no weight: an empty item set is never a choice
    NotPositive { index: usize },           // the weight at `index` is zero or negative
    TotalAboveDrawRange(TotalAboveDrawRange),
}
pub fn weighted_choice(at: ChoicePoint, weights: &[Rational]) -> Result<usize, WeightsRefusal>;

pub fn sample_probabilistic(
    system: &ModelSystem, workload: &Workload, start: &ModelSimState,
    sampler: &DefinitionRef, seed: u64, trace: u64, positions: u64, cancel: &Cancel, // FR-276
) -> Result<SampledBehaviour, SampleStop>;

// SampledStep, SampledBehaviour and SampleStop are public items of fsl-eval's simulation module.
pub struct SampledStep { pub transition: TransitionId, pub post_key: StateKey, // the post-state key (canonical state bytes)
    pub choices: Vec<u32>, // selected item index of each choice that drew, in choice-index order
    pub random: Vec<Value>, pub probability: Rational, pub rewards: Vec<(Identifier, Value)> }
pub struct SampledBehaviour { pub trace: u64, pub start: StateKey, pub steps: Vec<SampledStep> } // start: the start state's key
pub enum SampleStop {
    GeneratorMismatch { supplied: DefinitionRef }, // FR-101's refusal, before any draw
    Expansion(ExpansionStop), NotMarkov(NotMarkov),
    UndecidedSuccessor,                           // a contract conjunction was undecided during a sampled step (FR-187); FR-189 settles it
    TotalAboveDrawRange(TotalAboveDrawRange),
    Cancelled(CancelCause),
}
```

## Behavior

- `weighted_choice` SHALL scale the weights by the least common multiple of
  their denominators to positive integers `n_1 … n_k` with total `N`, and
  select index `i` with probability exactly `n_i / N` by drawing from the
  generator at the choice point and accepting a draw `v` only when
  `v < N · ⌊2^256 / N⌋`, as the generator definition states, so `N = 2^256`
  accepts every draw.
- The sampler SHALL treat a choice over one item (one enabled operation,
  one enabled scheduled identity, a one-value support, or `weighted_choice`
  over one weight) as selecting index 0 with no draw and no choice index,
  and every other choice as taking the next choice index of its step, from 0
  at each step, so the next drawing choice takes the index the one-item
  choice would have taken, as the generator definition states.
- If the scaled total `N` exceeds 2^256, then `weighted_choice` SHALL refuse
  with `TotalAboveDrawRange{total}` before computing any draw, as FSpec
  FR-181-AC-14 states: the generator's acceptance test accepts no draw above
  that total, so a draw would never end.
- If the weights are empty, then `weighted_choice` SHALL refuse with
  `WeightsRefusal::Empty`.
- If a weight is zero or negative, then `weighted_choice` SHALL refuse with
  `WeightsRefusal::NotPositive{index}` naming the first such weight.
- If a choice of a step reports `TotalAboveDrawRange`, then
  `sample_probabilistic` SHALL stop with `SampleStop::TotalAboveDrawRange`.
  FR-189 settles that stop.
- If a choice of a step reports `Empty` or `NotPositive`, then
  `sample_probabilistic` SHALL stop with `SampleStop::Expansion` carrying
  `runtime_invariant`/`established-invariant-broken`, because the weights it
  builds are positive and every choice is over an enabled, non-empty set.
- If a contract conjunction is undecided during a sampled step, then
  `sample_probabilistic` SHALL stop with `SampleStop::UndecidedSuccessor`, which
  FR-189 settles as an undecided successor.
- The sampler SHALL be selected by identity only: `sample_probabilistic`
  runs a supplied `DefinitionRef` whose identity is
  `filament.simulation.sampler/v1`, and refuses any other with
  `SampleStop::GeneratorMismatch` (FR-101's `NotSimulated::GeneratorMismatch`)
  before any draw.
- Draw `d` of choice `c` at trace `t`, step `s` under seed `k` SHALL be
  SHA-256 of the JCS object
  `{"choice":"c","draw":"d","seed":"k","step":"s","trace":"t"}`,
  each member a decimal string, as FR-101 and FSpec FR-181 state, so two
  choices of one step use distinct preimages and FSpec TC-210's vectors
  reproduce.
- With unit weights and one choice per step, `weighted_choice` at choice
  index 0 SHALL select the index FR-101's uniform selection selects.
- `sample_probabilistic` SHALL start at the given state, with no draw
  selecting the start, and at each step choose the operation by workload
  weight over the enabled operations, then the scheduled identity uniformly
  over the operation's enabled identities in canonical order, then the
  random parameters in declared order, each by the rule above. With several operations the operation is choice 0
  and the identity, when it has several candidates, choice 1; with one
  operation and one identity the first random parameter with several values
  is choice 0.
  It SHALL then take the step FR-187 gives for that identity and drawn
  vector, and record the step with the selected item index of each choice that drew,
  in choice-index order (a one-item choice records none), its
  drawn values (including those of one-item choices), its exact step
  probability and its rewards: one per reward its operation declares, in
  ascending name order, and none on the terminal stutter step, every one of
  whose rewards is 0 (FR-187; FSpec FR-410 "Sampled witness"). A reward a
  step does not list is 0 on that step.
- `SampledStep` and `SampledBehaviour` SHALL be public items of `fsl-eval`'s
  simulation module, beside `sample_probabilistic`. `SampleStop` SHALL be
  one too, because it carries `NotMarkov` and `ExpansionStop`, `fsl-eval`
  outcomes that `filament-semantic-value`, a leaf with no dependency on
  `fsl-eval`, cannot name. None of the three is a `filament-semantic-value`
  item.
- At a terminal state the sampler SHALL take the terminal stutter step with
  no draw, so a window that reaches a terminal state continues on stutter
  steps (ADR-018 SM-4).
- A drawn identity and vector that FR-187 reports `NotMarkov` SHALL stop the
  sample with `SampleStop::NotMarkov`; an `ExpansionStop` SHALL stop it with
  its cause; a cancelled `Cancel` handle (FR-276) with `Cancelled`.
- The sampled behaviour SHALL be a function of the system, the workload,
  the start, the seed, the trace index and the number of positions.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-188-AC-1 | Every weighted-sampler conformance vector of the generator definition reproduces exactly: for each (seed, trace, step, choice, weights) the selected index equals the vector's. Every FSpec TC-210 uniform vector, run as unit weights at choice index 0, selects the same index as FR-101.  `sample_probabilistic` given a sampler `DefinitionRef` with another identity returns `SampleStop::GeneratorMismatch` before any draw, observed as a test-only draw counter (incremented once per draw the sampler computes) reading zero. | Test (TC-623) |
| FR-188-AC-2 | Over the weights `(1/3, 1/6, 1/2)` the scaled integers are `(2, 1, 3)` with `N = 6`. For one seed and 60,000 consecutive trace indices at step 0, choice 0, every index is selected and the selection at each point equals the reference computation of the generator definition. Choices 0 and 1 of the same step use different preimages, so their draws differ for at least one point among the first 100. | Test (TC-623) |
| FR-188-AC-3 | Sampling `Service` (with `Phase` as `Int[0, 2]`, `outcome` a `Boolean` and `d` typed `Millis`, as FR-187-AC-1 declares it) under `Steady` from its initial state with seed 7, trace 12 and 11 positions twice gives equal behaviours. Every step records its selected item indices, its drawn values inside their supports, a step probability equal to FR-187's for that transition, and its `duration`. A sample that reaches `Done` and then `Idle` continues; the `Health` variant with a non-unique post-state stops with `SampleStop::NotMarkov`. | Test (TC-623) |
| FR-188-AC-4 | FSpec TC-354's one-item vectors reproduce through `sample_probabilistic`, with the test-only draw counter. On `Lone` (one operation, one identity, no random parameter) a step selects item 0 of each one-item choice, leaves the draw counter at zero and records `choices = []`. On `Coin` (one operation, one identity, one random parameter whose support `false, true` in canonical value order has weights `(3, 1)`) at seed `424242`, trace 0, step 0 the parameter's choice is choice index 0 with preimage `{"choice":"0","draw":"0","seed":"424242","step":"0","trace":"0"}` (the TC-210 step-0 draw), and the draw's `v mod 4` is 2, below the first weight 3, so the choice selects index 0, `false`: the step records `choices = [0]` and `random = [false]`. `weighted_choice` over one weight returns 0 and the draw counter reads zero. | Test (TC-623) |
| FR-188-AC-5 | `weighted_choice` over weights whose scaled total is `2^256` accepts every draw and selects as the generator definition states. Over weights `(2^256, 1)` in canonical value order (scaled total `2^256 + 1`, FSpec TC-354 SM-09) it returns `TotalAboveDrawRange{total: 2^256 + 1}` and the draw counter reads zero. `sample_probabilistic` on `Wide` (an operation with a random parameter whose support `false, true` has weights `(2^256, 1)`) stops with `SampleStop::TotalAboveDrawRange` at that parameter's choice. | Test (TC-623) |
| FR-188-AC-6 | `SampledStep`, `SampledBehaviour` and `SampleStop` resolve as public items of `fsl-eval`'s simulation module, and the public items of `filament-semantic-value` include none of them. | Test (TC-623) |
| FR-188-AC-7 | `weighted_choice` over an empty list returns `WeightsRefusal::Empty`, over `(1, 0)` returns `NotPositive{index: 1}` and over `(1, -1/2)` returns `NotPositive{index: 1}`, each with the draw counter at zero. | Test (TC-623) |
| FR-188-AC-8 | Over `OrdersUndecided`, FR-120-AC-9's `test/orders` dispatch fixture with `pre Low { self.ready() }` on `ready` (a precondition whose dispatched query is undefined at `t1`, which `filament.model.complete/v1` admits), under the workload `workload Steady on M { weight A::ready = 1; }`, whose expansion records `ContractUndetermined` at the initial state: `actions` returns `UndecidedSuccessor{state}`, `weighted_steps` returns `Unsteppable::UndecidedSuccessor`, and `sample_probabilistic` stops with `SampleStop::UndefinedContract` (the query is undefined, ADR-018 UE-6), FR-189 settling it Rejected with the undefined contract; a refused conjunction stops with `SampleStop::UndecidedSuccessor`, settled as an undecided successor. The same fixture with a further operation `wobble` (no parameters, an empty postcondition, writing `flag`, added to the domain package) weighted `weight A::wobble = 1` returns the undecided result, not `NotMarkov`. | Test (TC-623) |

## Dependencies

- ADR-024 ST-2, RP-1, QS-8; ADR-014 TR-1, TR-6.
- [FR-101](FR-101-explore-finite-models-with-canonical-order-and-the-fspec-sampler.md)
  (generator, uniform selection, replay),
  [FR-187](FR-187-give-model-transitions-step-probabilities-and-rewards.md).

## References

- FSpec half, which owns the generator definition: FSpec FR-181 and TC-210,
  with FR-408's step order (Linear STD-137). The sampler definition
  (`filament.simulation.sampler/v1`: weighted selection, the choice index in
  the preimage, the one-item rule) and TC-354 (its vectors, SM-05 and SM-07
  for the one-item rule, SM-08 and SM-09 for the total bound) are read from
  FSpec, whose FR-181-AC-14 states the refusal of a total above 2^256 as
  `unsupported`, cause `total-above-draw-range{total}`.
- Owning ticket: Linear QSL-371.
