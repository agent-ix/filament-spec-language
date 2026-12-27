---
id: NFR-150
org: agent-ix
title: "Measure replayed test trace throughput"
type: NFR
quality_attribute: performance_efficiency
relationships:
  - { target: ix://agent-ix/filament-spec-language/FR-1074, type: constrains }
---
# NFR-150: Measure replayed test trace throughput

## Statement

Qualification of model-based test generation acceleration SHALL demonstrate a
throughput gain at equal replayed output and test coverage.

## Measurement and Evaluation

| Metric | Target | Threshold | Method |
|--------|--------|-----------|--------|
| Warm time to the same accepted suite on one admitted deployment workload | At most half the faster qualified same-host CPU median | At most two-thirds of that median | Run at least 11 paired retained observations with equal model, seed, profile, bounds, replayed artifacts and criterion coverage. Compare against tuned serial and admitted multicore CPU generation and measure the faster baseline. |
| Replay and coverage discrepancies | Zero | Zero | Check typed inputs, stable identities, oracle outcomes, complete selected traces and criterion denominators against the reference route. |
| Startup and output | Record the persistent and one-off costs | Sustained workload pays back added setup | Include preparation, candidate transfer, native oracle and replay, coverage selection and proof of the denominator where required, output serialization and CPU shrinking for failing cases. Report bytes returned and traces retained. |

## Verification

Compare a long, seeded bounded workload returning compact proposals and a case
that requests complete trace artifacts. Include a coverage-directed control
and a bounded exhaustive control without treating either as a qualified device
route. Report any unsupported or undetermined coverage separately from
attained coverage. Use CPU progress and output with the same failure fixture
when reporting shrink-inclusive performance.
