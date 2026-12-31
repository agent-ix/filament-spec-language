---
id: NFR-130
title: "Bound evaluator memory with value-size and live-occurrence limits"
type: NFR
quality_attribute: performance_efficiency
relationships:
  - { target: ix://agent-ix/filament-spec-language/FR-262, type: constrains }
  - { target: ix://agent-ix/filament-spec-language/FR-100, type: constrains }
  - { target: ix://agent-ix/filament-spec-language/FR-255, type: constrains }
  - { target: ix://agent-ix/filament-spec-language/NFR-009, type: constrains }
  - { target: ix://agent-ix/filament-spec-language/FR-1040, type: constrains }
---
# NFR-130: Bound evaluator memory with value-size and live-occurrence limits

## Statement

FSL SHALL bound evaluator memory through value-size and input-size limits,
finite size bounds for variable-length buffers and retained collections, and a live-frame limit. Operations whose
duration depends on input size SHALL observe cancellation at their existing
loop or coarse checkpoint boundaries. Evaluator operations, terms, metadata
visits and retained entries SHALL NOT be charged individually against a shared
storage allowance. Physical allocation failure SHALL remain distinct from a
configured size-bound refusal.

The execution context SHALL count live frames and bound values held by those
frames. A call that would exceed `evaluation.live_occurrences` SHALL stop with
cause `live-frames` before the frame is pushed. The count is released when the
frame returns. Every recursive transition is subject to this admission rule.

Every variable-length buffer and retained collection SHALL have an explicit
finite size bound declared by its owning component or interface, or SHALL be
covered by an existing finite value-size or input-size bound. Before each
growth that could exceed that bound, the owner SHALL use checked arithmetic to
check the resulting size and SHALL use fallible allocation. Exceeding a
configured bound SHALL return the owner's typed bound refusal; physical
allocation failure SHALL remain distinct. An owner-specific retained-data cap
may apply to an optional cache; such a cap is not a charge for evaluator
operations or entry visits. Optional caches SHALL skip insertion or evict
entries when their declared cap would be exceeded. A limit SHALL identify its
own setting and report the bound and needed amount when that information is
available.

## Rationale

Value and input-size limits bound admitted inputs and values, while live-frame
admission bounds active recursive evaluation. Explicit finite owner-applicable
limits bound every variable-length buffer and retained collection. These are size bounds,
not work prices, and they do not require per-operation or per-entry accounting.
Host isolation may impose a hard process ceiling in addition to these semantic
limits.

## Scope

This requirement applies to evaluators, engines, checkers, readers, caches,
builders and output owners. Input decoding applies its byte and node limits
before constructing values. Components enforce only the size limits and
owner-specific cache caps that their interfaces declare; no universal storage
allowance or operation-charge schedule is implied.

## Measurement and Evaluation

| Metric | Target | Threshold | Method |
| --- | --- | --- | --- |
| Live evaluator occurrences | Bound active frames and their argument values | Configured `evaluation.live_occurrences` value | Boundary tests at the bound and one above it |
| Value, buffer and retained-collection sizes | Reject values, buffers or retained collections above their declared finite size bounds before growth beyond the bound | Applicable value, input or owner-declared buffer-size limit | Boundary tests and checked-growth tests |
| Optional cache growth | Respect a declared cache cap or skip/evict insertion | The cache's own declared cap | Cache insertion and eviction tests |

## Verification

The requirement is verified with tests at value, input, buffer and
retained-collection size bounds; checked size overflow and fallible-allocation failures; optional-cache
cap behavior where declared; cancellation at loop or coarse checkpoint
boundaries; and recursive admission at the live-frame bound. A configured
bound refusal and physical allocation failure remain distinguishable. No
per-operation or per-entry storage-charge test is required.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| NFR-130-AC-1 | Every variable-length buffer and retained collection has an explicit finite owner-applicable size bound, or is covered by an existing finite value-size or input-size bound. Before any growth that could exceed the bound, the owner checks the resulting size with checked arithmetic and uses fallible allocation. Exceeding the bound returns the owner's typed bound refusal; physical allocation failure remains distinct. No per-operation or per-entry storage charge is required. | Test |
| NFR-130-AC-2 | Optional caches with a declared retained-data cap skip insertion or evict entries when that cap would be exceeded, including the cache's declared treatment of spilled keys. | Test |
| NFR-130-AC-3 | A recursive call that would exceed `evaluation.live_occurrences` stops before pushing its frame, and a call at the bound is admitted. | Test |
| NFR-130-AC-4 | Physical allocation failure remains distinguishable from a configured value, input or buffer-size bound refusal. | Test |

## Dependencies

FR-262 (evaluate values and calls at any depth), FR-255 (named value and
storage limits), NFR-009 (bounded checked-term evaluation), and FR-1040
(clock construction and retained model data).
