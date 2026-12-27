---
id: NFR-149
org: agent-ix
title: "Measure complete accelerated statistical runs"
type: NFR
quality_attribute: performance_efficiency
relationships:
  - { target: ix://agent-ix/filament-spec-language/FR-1073, type: constrains }
---
# NFR-149: Measure complete accelerated statistical runs

## Statement

Qualification of an accelerated EN-4 sample kernel SHALL demonstrate a
speedup for a complete statistical run with equivalent observations and
settlement.

## Measurement and Evaluation

| Metric | Target | Threshold | Method |
|--------|--------|-----------|--------|
| Warm matched run on a sustained finite FSL workload | At most half the matched CPU baseline median | At most two-thirds of that median | Compare at least 11 observations per path with the same checked request, effective limits, sampler, decision rule and output. Use the faster existing serial or admitted parallel EN-4 route as the baseline for the compiled CPU candidate. Use the fastest qualified same-host CPU route, including a qualified compiled candidate, as the baseline for the GPU candidate. |
| Results and required audit | Zero discrepancies | Zero discrepancies and successful interpreter audit | Include test order, choice indices, stops, exact estimates, witnesses, confidence and measured status. |
| Cold start, scale and transfer | Determine useful sample counts and break-even | At least one qualified deployment window pays back added setup | Record actual counts, setup, prepared kernel and host buffers, transfers, speculative suffix, ordered CPU statistics, rechecks, replay and serialization. Compare cold invocations separately. |

## Verification

Screen a short sample workload across orders of magnitude in batch size.
Then compare a bounded multi-step observation at the same semantic outputs.
Report timings by actual consumed samples and physical sample count for
each method. Batch arithmetic with no EN-4 settlement is screening evidence.
