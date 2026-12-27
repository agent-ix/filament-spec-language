---
id: NFR-148
org: agent-ix
title: "Qualify sustained GPU walk throughput"
type: NFR
quality_attribute: performance_efficiency
relationships:
  - { target: ix://agent-ix/filament-spec-language/FR-1072, type: constrains }
---
# NFR-148: Qualify sustained GPU walk throughput

## Statement

Qualification of a GPU walk route SHALL establish a warm throughput gain
after charging all data movement and the requested output.

## Measurement and Evaluation

| Metric | Target | Threshold | Method |
|--------|--------|-----------|--------|
| Warm wall time on the declared persistent deployment workload | At most half the faster tuned serial or admitted multicore CPU median | GPU median no greater than two-thirds of that CPU median | Compare equal work and output. Include canonical seed processing, dispatch, transfer, ordered settlement, reconstruction, coverage and required output serialization. Take at least 11 retained observations per case. |
| Differential mismatches | Zero | Zero | Compare each result with the canonical CPU sampler over the same seed and trace indices, including stops and replay. |
| Cold setup and break-even | Report actual single-invocation time and break-even | Deployment workload duration exceeds break-even | Record context, module and buffer setup. Compare cold one-off and persistent execution separately. |

## Verification

Screen both 64-step and 1,024-step walks at 128, 1,440 and approximately
100,000 independent traces. Use compact output for this synthetic screen:
the endpoint and, when the fixture evaluates a visited-state property, its
verdict. Repeat on a bounded FSL workload with the existing sampler and its
actual requested output before accepting a product route. Compare against
the faster tuned serial or admitted multicore baseline on the same host.
If warm GPU batches save time, divide the added cold setup cost by the
warm time saved per batch and round up to a whole batch. Report no attainable
break-even for a GPU route with nonpositive warm savings.

For a finite model with virtual delay and fault choices, report canonical
sample provenance and required trace output volume against the same CPU
schedule semantics. Measure packed endpoint screening, native trace
reconstruction and output separately. An enumeration claim requires its own
benchmark including exact visited state, frontier order and coverage output.
