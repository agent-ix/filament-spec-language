---
id: FR-1072
org: agent-ix
title: "Execute bounded seeded walks in GPU batches"
type: FR
relationships:
  - { target: ix://agent-ix/filament-spec-language/FR-101, type: depends_on }
---
# FR-1072: Execute bounded seeded walks in GPU batches

## Description

The standalone sampling prototype SHALL return the same ordered endpoints as the equivalent CPU fixture.

## Behavior

A prototype work unit has an admitted finite transition step, initial state,
fixture seed and ordered trace-index range with a fixed step ceiling. Each
trajectory has the same draws and packed endpoint as its CPU fixture.
Launch geometry, batch size, and completion order are hardware choices.

The standalone prototype returns its result slots in trace-index order. An
interrupted or malformed batch is identified as failed. It yields no partial
success or proof verdict. The workload has no graph traversal or visited set.

The prototype's compact endpoint is a synthetic timing output. A future
FR-634 accelerator needs a separate decision and must stay inside the
in-process simulator. It uses the canonical sampler, canonical initial-state
choice and trace ordering. It preserves ordered limits, cancellation, full
trace and coverage output and findings. Include reconstruction and output
materialization in qualification. FR-166's witness sampling has per-initial
indexing, full expansion observation, closure and early-stop requirements
and remains on the existing route.

## Dependencies

- [FR-101](./FR-101-explore-finite-models-with-canonical-order-and-the-fspec-sampler.md)
- [FR-166](./FR-166-sample-witnesses-for-possible-claims.md)
- [FR-634](./FR-634-request-a-simulation-item.md)
- [ADR-046](../decisions/ADR-046-accelerate-packed-finite-workloads-on-the-gpu.md)

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-1072-AC-1 | For the same seed and trace-index range, two launch geometries and the CPU fixture return equal per-index endpoints, including an uneven final work group. | Test |
| FR-1072-AC-2 | An interrupted batch and a result shorter than the requested trace-index range both fail the batch without a partial success or model verdict. | Test |
| FR-1072-AC-3 | Before admitting a future in-process simulator accelerator, zero, one and multiple enabled successors, multiple initial states, ordered stops and canonical sampler vectors yield interpreter-identical outputs including provenance, coverage and findings. Native replay agrees for every reported trace in the fixture. | Test |
