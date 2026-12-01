---
id: FR-193
title: "Keep and replay sampled witnesses"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-022
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-018
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-024
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-128
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-125
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-185
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-740
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-186
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-188
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-189
    type: depends_on
---
# FR-193: Keep and replay sampled witnesses

## Description

EN-4 SHALL keep, up to `max_witnesses`, the samples on the violating side
of the claim's bound as **sampled witnesses** (ADR-024 SV-6), the first in trace-index order. The layer-6 replay facade SHALL
replay a sampled witness through FR-128's re-execution steps plus two
checks, over the checked subject the sampler ran over: the replay reads that checked
package, which S4 also emits (FR-185, FR-740) and whose reader reproduces it,
so a replay given the emitted package reads the same subject and recompiles
nothing. The checks are that each drawn value is in its support, and that each draw recomputed from
the seed selects the recorded choice (SV-8). A sampled witness never changes
the item's `measured` value, and it SHALL replay as an ADR-018 counterexample
for the qualitative claim "the event holds on every behaviour" (SV-7).

## Use case

The `2 ms` latency claim is rejected. The operator opens the first sampled
witness: a request, then an attempt that drew `d = 3 ms` and `outcome = Ok`,
with step probability `343/5000`. Replay re-executes it through the model,
confirms both draws from the seed, and reproduces latency 3 ms. The same
trace refutes the qualitative claim that every behaviour meets 2 ms.

## Inputs

```rust
pub struct SampledWitness {
    pub test: u32,
    pub trace: u64,
        pub steps: Vec<SampledStep>,       // FR-188: transition, post-state key, choices, drawn values, probability; a timed step adds its delay (FR-254)
    pub path_probability: Rational,    // product of step probabilities
    pub value: WitnessValue,           // event false, the measure's value, or Undefined(UndefinedEvaluation)
}

pub struct WitnessReplay<'a> {
    pub system: &'a ModelSystem<'a>,                 // FR-125: the admitted subject the sampler ran over
    pub workload: &'a Workload,                      // FR-187: the claim's workload
    pub provenance: &'a StatisticalProvenance,       // FR-191: seed, sampler, and per test the initial state and binding
    pub cancel: &'a Cancel,                          // FR-276
}

pub fn replay_sampled_witness(
    replay: &WitnessReplay<'_>,
    witness: &SampledWitness,
    reader: &mut dyn WitnessReader, // built from the checked package, claim, sampler and replay context
) -> Result<SampledWitnessReplay, SampledWitnessRefusal>;
```

## Outputs

- `SampledWitnessReplay::Reproduced` when every check agrees, which includes the
  replay of the converted counterexample ("The qualitative claim") settling
  its TP-2 claim `refuted`, or `SampledWitnessReplay::Inconclusive(SampledParity)`.
- `SampledWitnessRefusal` with FR-128's catalog codes.

## Behavior

### Keeping witnesses

- EN-4 SHALL record a sample as a witness when its event evaluates false
  (a `>= θ` bound) or true (a `<= θ` bound), when a quantile claim's
  activated sample is on the violating side of its PF-4 event, a censored
  sample included, or when a mean-of-fraction sample's fraction lies below
  `θ` (a `>= θ` bound) or above it (a `<= θ` bound). A long-run fraction
  run SHALL keep no witness other than an undefined one.
- EN-4 SHALL record a sample on which the claim evaluates undefined as a
  witness with value `Undefined(UndefinedEvaluation)`, and SHALL keep it
  whatever `max_witnesses` is (ADR-024 SV-11).
- It SHALL keep at most `max_witnesses` other witnesses, the first in trace-index
  order across tests, each with its exact path probability.

### Replay

- `replay_sampled_witness` SHALL recompile no package: it takes the
  `WitnessReplay`, witness and `WitnessReader` inputs in "Inputs"; the reader
  is built from the checked package, claim and sampler. It takes no package
  reference or source for recompilation: the checked package, read in process
  or reproduced by the reader from the package S4 emits (FR-740), is the
  whole subject. It SHALL
  re-admit the initial state the provenance records for the witness's test from the
  subject's provision, and re-execute each step
  through FR-128's re-execution steps: enabledness, successor selection by
  post-state key, and SM-1 evaluation of the event or measure over the
  replayed positions.
- It SHALL check that each drawn random value lies in its parameter's
  support; a value outside SHALL refuse with `invalid_runtime_input`/
  `invalid-value`.
- Over an untimed and a timed subject alike it SHALL use the witness's
  recorded draws (choices, and over a timed subject delays) and run no
  sampler: the steps and the claim are read on the positions the replay of
  the record reaches. It SHALL still re-derive each draw from the recorded
  seed, trace index, step, choice index and, for a delay, `q` by FR-254's draw
  derivation and compare it with the recorded draw; a recorded value is never
  trusted, and a difference is `Inconclusive(ReplayParity)`. A claim reading
  that needs a step past the record is `Inconclusive(ReplayParity)` too.
- It SHALL recompute each recorded choice with FR-188's `weighted_choice`
  from the seed, the trace index, the step and the choice index, and check
  that it selects the recorded operation, scheduled identity and values; a
  `TotalAboveDrawRange` from `weighted_choice` SHALL refuse with
  `invalid_runtime_input`/`invalid-value`, since no sample takes such a step.
- It SHALL recompute the path probability exactly and compare it with the
  recorded one.
- For an `Undefined` witness, the replayed value SHALL be the first
  undefined evaluation along the replayed positions (ADR-018 UE-5), and it
  equals the recorded value when its position and cause are the recorded
  ones.
- When every check agrees and the replayed value equals the recorded value,
  it SHALL return `Reproduced`; when a recomputed draw or the path
  probability or the value disagrees, `Inconclusive(ReplayParity)`.
- The replay outcome of a witness SHALL not change the item's `measured`
  record.

### The qualitative claim

- A sampled witness SHALL convert to an ADR-018 `TemporalCounterexample`
  over the same subject (the initial state and binding that the verdict's
  provenance records for its test index, FSpec FR-410, and its steps) for
  the TP-2 claim of its bound direction (ADR-024 SV-7): "`E` on every
  behaviour" for a `>= θ` bound, "not `E` on every behaviour" for a
  `<= θ` bound, the PF-4 event's form for a quantile, and the fraction
  comparison on every behaviour for a mean of a fraction.
- The call of `replay_sampled_witness` SHALL take a `WitnessReplay`, witness
  and `WitnessReader` built from the checked package, claim and sampler. It
  converts the witness and SHALL replay that converted counterexample by
  applying FR-128's re-execution, fairness and evaluation steps to the checked
  subject the sampler ran over, with no recompile and no `package_id`
  comparison, and SHALL settle the TP-2 claim `refuted` when they agree, which it returns as
  `Reproduced`, and `Inconclusive(ReplayParity)` when they disagree. A timed
  witness (FR-254) replays its steps with ADR-026 CT-3's timed steps over the
  same subject. The claim is derived from the probabilistic claim and not
  declared as a clause, and the call builds the counterexample from the checked
  probabilistic claim (FR-186) itself, so it makes none of the checks FR-128
  makes against a recompiled clause: the clause identity is the derived
  claim's identity, that is the probabilistic claim's identity with the bound
  direction of this section; the fairness set is the one the checked subject
  declares; the `interval` is the claim event's interval; and the
  counterexample and the claim cannot differ in them.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-193-AC-1 | The `2 ms` claim of ADR-024 §7.2 with seed 7 and `max_witnesses` 3 keeps three witnesses in increasing trace-index order, each with latency above `2 ms` and a path probability equal to the product of its steps' FR-187 probabilities. In a witness whose first attempt drew `d = 3 ms`, `outcome = Ok`, the `request` step has probability 1 and that `attempt` step `343/5000`. | Test (TC-628) |
| FR-193-AC-2 | Each kept witness replays `Reproduced`. The same witness with `d` changed to `2 ms` (outside the support) refuses `invalid_runtime_input`/`invalid-value`; with the seed changed so a recomputed draw selects `1 ms` it settles `Inconclusive(ReplayParity)`; with its path probability changed it settles `Inconclusive(ReplayParity)`. The item's record stays `measured`, `rejected` in each case. | Test (TC-628) |
| FR-193-AC-3 | `replay_sampled_witness` over a witness of the `2 ms` claim returns `Reproduced`; in that one call the witness converts to a counterexample for the TP-2 claim "`M <= 2 ms` on every activated behaviour", and the replay of the counterexample refutes that claim. For `probability <= 0.01 [eventually[0,1000] holds(not n.healthy)]` with `alpha 0.01, beta 0.01, indifference 0.005` over `Health` under `Steady` (ADR-024 §7.1), a witness is a sample with a fault; `replay_sampled_witness` returns `Reproduced`, and the counterexample it replays refutes "not `eventually[0,1000] holds(not n.healthy)` on every behaviour". In a copy of that witness the first step that reaches a state with `n.healthy` false is replaced by the other choice of the same draw together with the post-state key of the successor that choice reaches, and the later steps are dropped, so the replayed positions no longer violate the bound; the seed and the recorded path probability stay, and the replay returns `Inconclusive(ReplayParity)`, because the draw recomputed from the seed selects the recorded choice and not the replacing one. In the same witness, a step changed to a transition not enabled at its pre-state (in `Health` the only candidate is an `attemptUpdate` with a receiver `z` whose identity lies outside the universe, built as in FR-128-AC-3) refuses `invalid_runtime_input`/`invalid-value`. `LongRun` keeps no witness. | Test (TC-628) |
| FR-193-AC-4 | FR-189-AC-6's undefined sample is kept as a witness with value `Undefined(UndefinedEvaluation)` and replays `Reproduced`; so is the model-origin witness of FR-189-AC-21 (locus the contract clause `CanInc`, kept from a sampled walk that reached the undefined guard), which replays `Reproduced` with the same locus; the same witness with its cause changed to `precondition-false` settles `Inconclusive(ReplayParity)`. | Test (TC-640) |
| FR-193-AC-5 | Supplement each `Service` and `Health` unit with TC-628 step 4's independent `test/mixed-workload` selection and `Both` workload, leaving its stochastic model, `Steady` workload, claim, initial snapshot and universe unchanged. S4 emits the `Both` workload over the selected package's `model_root` and its `A::step` and `B::step` weights (FR-740-AC-9). The witnesses of AC-1 replay `Reproduced` over the checked subject of `Service`, and so do the witnesses of the `Health` fault claim of AC-3 over the checked subject of `Health`; sampled-witness replay remains available for the checked subject even when the package also contains the mixed workload. The ordinary `Service` unit remains emittable (FR-185-AC-7). | Test (TC-628) |

| FR-193-AC-6 | With `max_witnesses = 0`, EN-4 retains each sample whose claim evaluation is undefined as `Undefined(UndefinedEvaluation)`. With a positive maximum and more non-undefined violating samples than the bound across multiple tests, it retains exactly the first `max_witnesses` in trace-index order across tests, each with its exact path probability; undefined samples remain retained in addition to that bounded set. | Test (TC-640) |
| FR-193-AC-7 | Replay of a sampled witness over a timed subject uses the recorded delay and choice draws and runs no sampler, and still re-derives each draw from the recorded seed, trace index, step, choice index and `q` by FR-254's draw derivation and compares it with the recorded draw: the recorded witness is `Reproduced`, and the same witness with one recorded delay or index changed settles `Inconclusive(ReplayParity)`. | Test (TC-709) |
## Dependencies

- ADR-024 SV-6 to SV-8; ADR-018 CX-1 to CX-3; FR-185 "Package emission".
- [FR-128](FR-128-replay-a-model-counterexample.md),
  [FR-188](FR-188-draw-weighted-choices-with-the-fspec-sampler.md),
  [FR-186](FR-186-check-probabilistic-claim-forms-at-s3.md),
  [FR-189](FR-189-decide-a-probabilistic-claim-by-statistical-model-checking.md).

## References

- FSpec half, which owns the sampled-witness wire and its replay checks:
  FSpec FR-410 (Linear STD-137).
- Owning ticket: Linear QSL-371.
