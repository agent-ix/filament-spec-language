---
id: NFR-130
title: "Bound evaluator memory with live-occurrence and storage limits"
type: NFR
quality_attribute: performance_efficiency
relationships:
  - { target: ix://agent-ix/filament-spec-language/FR-262, type: constrains }
  - { target: ix://agent-ix/filament-spec-language/FR-100, type: constrains }
  - { target: ix://agent-ix/filament-spec-language/FR-255, type: constrains }
  - { target: ix://agent-ix/filament-spec-language/NFR-009, type: constrains }
  - { target: ix://agent-ix/filament-spec-language/FR-1040, type: constrains }
---
# NFR-130: Bound evaluator memory with live-occurrence and storage limits

## Statement

FSL SHALL bound evaluator memory through value-size limits, a live-frame limit,
and explicit storage limits owned by each component that retains data. A
storage owner SHALL reserve its configured byte allowance before growing,
release the reservation when the storage is dropped, and report a storage
limit stop when the reservation cannot be made. A physical allocation failure
remains a distinct failure and is never reported as a configured limit.

The execution context SHALL count live frames and bound values held by those
frames. A call that would exceed `evaluation.live_occurrences` SHALL stop with cause
`live-frames` before the frame is pushed. The count is released when the frame
returns. Every recursive transition is subject to this admission rule.

Storage limits SHALL cover at least: collection builders and retained keys;
suspended tasks and pending operands; mandatory retained checker data; and
optional caches. Optional caches SHALL skip insertion or evict entries when
their byte cap would be exceeded. Logical retained-byte accounting SHALL
include keys spilled outside memory. Each limit identifies its setting and
reports the bound and exact, at-least, or unrepresentable needed amount.

## Rationale

Value limits bound individual values, but not a collection being built, a
suspended computation, or retained values. Live-frame admission bounds active
evaluation state, while storage owners bound retained data independently of
the number of evaluator steps. These are size bounds, not work prices. Host
isolation may impose a hard process ceiling in addition to these semantic
limits.

## Scope

This requirement applies to every evaluator, engine, checker, reader, cache,
builder and output owner that retains execution data. Input decoding applies
its byte and node limits before constructing values. The owner of each storage
class defines its setting, reservation lifetime and release behavior.

## Measurement and Evaluation

| Metric | Target | Threshold | Method |
| --- | --- | --- | --- |
| Live evaluator occurrences | Bound active frames and their argument values | Configured `evaluation.live_occurrences` value | Boundary tests at the bound and one above it |
| Retained bytes per owner | Bound retained data independently for each owner | That owner's configured storage limit | Reservation and release tests for each owner |
| Optional cache growth | Bound cache retention or skip/evict entries | Configured cache byte limit | Cache insertion and eviction tests |

## Verification

The requirement is verified by owner-specific tests that attempt to reserve
exactly the bound and one byte beyond it, exercise release on drop, and verify
that a denied reservation does not mutate the retained value. Evaluator tests
exercise recursive admission at the live-frame bound. A denial is a stop, not
a semantic verdict or an invalid-input result.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| NFR-130-AC-1 | Each storage owner reserves before growth, stays within its byte limit, releases on drop, and returns a storage-limit stop with the bound and needed amount when a reservation would exceed the limit. | Test |
| NFR-130-AC-2 | Optional caches skip insertion or evict entries at their byte cap, including logical retained bytes for spilled keys. | Test |
| NFR-130-AC-3 | A recursive call that would exceed `evaluation.live_occurrences` stops before pushing its frame, and a call at the bound is admitted. | Test |
| NFR-130-AC-4 | Physical allocation failure remains distinguishable from a configured storage-limit stop. | Test |

## Dependencies

FR-262 (evaluate values and calls at any depth), FR-255 (named value and
storage limits), NFR-009 (bounded checked-term evaluation), and FR-1040
(clock construction and retained model data).
