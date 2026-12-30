---
id: NFR-147
org: agent-ix
title: "Measure the packed native model explorer against EN-1"
type: NFR
quality_attribute: performance_efficiency
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-1070
    type: constrains
  - target: ix://agent-ix/filament-spec-language/NFR-141
    type: depends_on
---
# NFR-147: Measure the packed native model explorer against EN-1

## Statement

When a packed native model explorer is qualified, the FSL benchmark gate SHALL
compare its results and performance with the EN-1 reference on the same host
and workload using paired live A/B measurements in one session.

## Scope

Applies to the CPU transition-kernel implementation specified by
[FR-1070](../functional/FR-1070-explore-finite-models-with-a-packed-native-cpu-transition-kernel.md).
The comparison distinguishes preparation/compile time from warm search and
does not transfer performance claims from another model checker.

For a complete product comparison measure external wall from invocation
through output, with independent checking and writing off by default.
Record actual prepared and executed routes, states, edges, workers, retained
bytes and peak RSS. A silent fallback or count mismatch invalidates a packed
result. When isolating discovery, disable scalar specialization explicitly
and confirm the shared store served ordinary evaluation. Separate optional
validation and output-artifact timings from the ordinary measurement.

## Rationale

A packed state representation may reduce successor-generation cost, while
search structure, visited-state storage, temporal products, and compilation
can dominate other workloads. Measurements must isolate these effects and
retain exact EN-1 behavior.

## Measurement and Evaluation

| Metric | Target | Threshold | Method |
|--------|--------|-----------|--------|
| Result parity | Exact agreement with EN-1 for all admitted workloads and replay fixtures | Zero differences in values, errors, counts, verdicts, findings, order, value-size refusals, search bounds or explicitly checked witnesses | Live differential benchmark and conformance tests |
| Successor-heavy search time | Lower median than EN-1 on at least one predeclared successor-heavy axis | Improvement exceeds measured session noise | Same-host paired live A/B benchmark, five rounds per side |
| Other native-admitted axis search time | Report ratio to EN-1 for every completed axis admitted by the native profile | No regression greater than measured session noise without a decision | Same-host paired live A/B benchmark, five rounds per side |
| Memory and preparation cost | Report peak RSS, stored state bytes, and prepare/compile time separately | No hidden omission; report all runs and workload sizes | Probe counters and live process measurements |

## Verification

Run the existing `mc/state_graph`, `mc/safety`, `mc/liveness`,
`mc/frame_candidates`, and `mc/observation` axes plus finite checked-package
fixtures. Record the EN-1 baseline on every axis; compare native only on axes
whose workload is admitted by the native profile. In particular,
`mc/liveness` is baseline-only for the first slice. Compare EN-1 and native
using the live A/B procedure in `fsl-bench/BENCHMARKING.md`. Run one-factor
ablations for seen-set strategy,
level-parallel search, compact state storage, and fingerprint/spill choices;
record combined settings separately. A fingerprint configuration cannot
qualify an exact result unless a lossless collision check is demonstrated.

## Dependencies

- **Upstream**: [FR-1070](../functional/FR-1070-explore-finite-models-with-a-packed-native-cpu-transition-kernel.md), [NFR-141](./NFR-141-measure-performance-program-paths.md).
