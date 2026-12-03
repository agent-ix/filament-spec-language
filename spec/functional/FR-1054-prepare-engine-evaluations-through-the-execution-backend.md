---
id: FR-1054
org: agent-ix
title: "Prepare engine evaluations through the execution backend"
type: FR
relationships:
  - { target: ix://agent-ix/filament-spec-language/US-030, type: traces_to }
  - { target: ix://agent-ix/filament-spec-language/FR-294, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/ADR-018, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/ADR-024, type: depends_on }
---
# FR-1054: Prepare engine evaluations through the execution backend

## Description

EN-1's explicit-state search and ADR-024's statistical EN-4 SHALL evaluate
checked expressions through the caller-selected `ExecutionBackend`. EN-4
here means ADR-024 ST-1, not ADR-018's Kani engine row. Preparation belongs
to the engine run, not to a state expansion or a sample.

## Inputs

The checked subject, the selected backend, prepare and evaluation limits,
the worker allocation and cancellation handle.

## Outputs

The existing engine result, or the seam's typed preparation or call failure.

## Behavior

- Before search or sampling, the engine SHALL select and prepare the checked
  entries needed by guards, successor construction, invariants and sampled
  event or measure evaluation, including their transitive function calls.
- The engine SHALL reuse that prepared value for every state or sample in
  the run. If the prepared type is `Send + Sync`, workers MAY share an
  immutable prepared value; otherwise each worker SHALL prepare its own
  value once before evaluating work assigned to it.
- Each evaluation SHALL own its mutable frame, meter, admitted input and
  cancellation state. Workers SHALL share no mutable evaluation frame.
- An unsupported selection SHALL preserve the selected backend's
  `UnsupportedEntry` and SHALL NOT invoke another backend. Preparation
  failure SHALL stop before the engine publishes a verdict from that run.
- Reuse SHALL NOT reuse a previous call's result, spent budget or object
  bindings. Scheduling SHALL preserve the engine's canonical result for
  the same semantic inputs and limits.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-1054-AC-1 | A recording backend over an EN-1 model with a guard, successor and invariant observes one prepare per run and calls for all three entry kinds across at least ten expansions; statistical EN-4 over ten samples likewise prepares once and evaluates every sample through that backend. No prepare occurs inside an expansion or sample. | Test |
| FR-1054-AC-2 | With four workers, a shareable backend has a compiling `Send + Sync` assertion and one shared prepared value; a deliberately non-shareable backend prepares exactly once per used worker. The same fixture yields the interpreter's result in both modes, with independent per-call meter totals and object bindings. | Test |
| FR-1054-AC-3 | A backend marking a required guard unsupported is not called for that entry, no interpreter substitution occurs and its unsupported cause is retained; injected prepare Limit, Cancelled and Fault stop before any search result is published. | Test |

## Dependencies

The seam and call failures are owned by FR-294. Engine settlement remains
ADR-018 and ADR-024; this requirement adds no verdict vocabulary.
