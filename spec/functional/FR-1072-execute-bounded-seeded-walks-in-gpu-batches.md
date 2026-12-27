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

The prototype's compact endpoint is a synthetic timing output. The
in-process simulator's optional walk backend receives packed candidate
batches from native preparation. The qualification profile covers a closed
graph of at most four canonical states and sixteen concrete payloads, with
at most two ordered successors per state. Equal keys share a device row
only when their concrete payloads have the same ordered destinations.
Preparation admits 1 to 8,192 traces and 1 to 128 steps per trace. It uses
canonical cyclic initial-state selection and
the pinned sampler's choices at each trace and step. Native settlement
checks the candidate paths and owns ordered limits, cancellation, full
traces, coverage and findings. Each dispatch follows the native poll at
the start of a bounded batch. A native refusal or stopped prefix takes
precedence over a candidate failure. Ineligible requests and unavailable
devices use the native simulator. A malformed or disagreeing path fails
a completed run without publishing a result. Automatic GPU selection requires NFR-148 evidence for the
requested output. FR-166 witness sampling retains its own initial-state
indexing, observation, closure and early-stop rules.

Qualify independent finite sampling separately from bounded enumeration.
Enumeration requires canonical frontier, exact coalescing and its complete
trace and coverage contract. A sample can propose a trace inside a finite
checked model with no external effects. A virtual clock tick, delay or fault
must be an admitted model transition under the selected schedule. A source of
unvirtualized time, randomness or external I/O is outside device eligibility.

## Dependencies

- [FR-101](./FR-101-explore-finite-models-with-canonical-order-and-the-fspec-sampler.md)
- [FR-166](./FR-166-sample-witnesses-for-possible-claims.md)
- [FR-634](./FR-634-request-a-simulation-item.md)
- [ADR-047](../decisions/ADR-047-accelerate-packed-finite-workloads-on-the-gpu.md)

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-1072-AC-1 | For the same seed and trace-index range, two launch geometries and the CPU fixture return equal per-index endpoints, including an uneven final work group. | Test |
| FR-1072-AC-2 | An interrupted batch and a result shorter than the requested trace-index range both fail the batch without a partial success or model verdict. | Test |
| FR-1072-AC-3 | Before admitting a future in-process simulator accelerator, zero, one and multiple enabled successors, multiple initial states, ordered stops and canonical sampler vectors yield interpreter-identical outputs including provenance, coverage and findings. Native replay agrees for every reported trace in the fixture. | Test |
| FR-1072-AC-4 | A finite model with a virtual delay and fault schedule uses the same seed, trace index, step and choice coordinates across launch geometry and replays identically. A stopped expansion preserves the native trace prefix and the simulator's remaining-samples disposition. An unvirtualized clock or external I/O case is ineligible. A sample-only target cannot settle bounded enumeration as exhausted. | Test |
| FR-1072-AC-5 | In the standalone eight-cell fixture, each output word carries its final packed state and a flag recording whether the first cell ever reached three. A zero-state seed selects the first cell every step and retains its violation flag after the fourth step wraps the endpoint to zero. Serial, parallel and qualified GPU runs retain the same output order. | Test |
