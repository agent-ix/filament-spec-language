---
id: FR-1055
org: agent-ix
title: "Keep certificate checks and replay on the interpreter"
type: FR
relationships:
  - { target: ix://agent-ix/filament-spec-language/US-030, type: traces_to }
  - { target: ix://agent-ix/filament-spec-language/ADR-018, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/ADR-024, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/ADR-029, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-1051, type: references }
---
# FR-1055: Keep certificate checks and replay on the interpreter

## Description

Core certificate checkers and counterexample replay SHALL evaluate checked
terms only through the interpreter, whatever execution backend the producing
engine used. This narrows backend selection at the trust boundary; it does
not change the trusted-base and independence rules of FR-1051.

## Inputs

An engine result and its certificate or counterexample; for statistical EN-4,
the run seed, test index, sample index and recorded sample inputs.

## Outputs

Existing certification, replay and statistical result types; `Fault` on a
statistical interpreter recheck difference.

## Behavior

- A core checker or replay operation SHALL construct its own interpreter
  evaluation path and SHALL NOT accept a caller-supplied non-interpreter
  prepared value as an evaluation oracle.
- A proof whose existing core certificate checker accepts SHALL retain
  `Certified`. A first-party proof for which no core checker exists SHALL
  retain `Uncertified`, subject to existing certified-proof request policy.
  A rejected certificate SHALL follow its existing rejection settlement;
  backend selection SHALL NOT certify it.
- Statistical EN-4 SHALL interpreter-recheck a deterministic seeded subset
  of the samples it evaluates on another backend before publishing its
  measurement. For each test, sample index zero is selected; later sample
  indices are selected when `sample_index mod 16` equals
  `(seed XOR test_index) AND 15`, using the run's unsigned 64-bit seed and
  indices. Selection consumes no sampler draws and reads no clock or worker
  order. Selecting the subset does not alter which samples EN-4 generates.
- Each selected sample SHALL replay the identical recorded scheduler and
  argument choices, admitted inputs and evaluation limits. It SHALL compare
  the event or measure evaluation and all FR-295 parity members, not draw a
  replacement sample or add another statistical observation.
- A recheck difference SHALL terminate EN-4 with `Fault`, carrying seed,
  test and sample indices and the differing evaluations, with no measured
  verdict. Cancellation or a recheck failure SHALL NOT publish an unchecked
  measurement. Interpreter-only EN-4 needs no duplicate evaluation.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-1055-AC-1 | A non-interpreter producing backend whose calls are instrumented receives no calls from core certificate checking or counterexample replay; an accepted closure certificate retains Certified, a proof kind with no checker retains Uncertified, and a rejected certificate retains the existing rejection result. | Test |
| FR-1055-AC-2 | Two EN-4 runs with equal seed and indices select exactly the same subset by the specified selector rule, always including sample zero in each nonempty test. Four-worker and single-worker runs select the same indices and preserve sample counts. Rechecks consume recorded choices without consuming sampler draws. | Test |
| FR-1055-AC-3 | A backend differing only on a selected sample's value, typed cause, loss records or charge point causes Fault naming the seed and both indices, with no measured result. An agreeing backend preserves the ordinary statistical result. A cancelled recheck publishes no measured result. | Test |

## Dependencies

ADR-018 PC-1 and ADR-029 EB-3 own certification and interpreter replay.
ADR-024 ST-1 and SV-1 own statistical EN-4 and its measured vocabulary.
