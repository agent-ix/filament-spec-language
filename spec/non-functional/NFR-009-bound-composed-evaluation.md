---
id: NFR-009
title: "Bound composed state evaluation values and retained storage"
type: NFR
quality_attribute: performance_efficiency
relationships:
  - { target: ix://agent-ix/filament-spec-language/FR-046, type: constrains }
  - { target: ix://agent-ix/filament-spec-language/FR-047, type: constrains }
  - { target: ix://agent-ix/filament-spec-language/FR-049, type: constrains }
---
# NFR-009: Bound checked-term evaluation values and retained storage

## Statement

Checked-term evaluation SHALL apply finite caller-supplied value and storage
limits and obey the live-frame limit. If an operation would exceed one of these
bounds, the owning evaluator SHALL stop before performing or retaining that
operation and return a typed stop naming the setting, bound and required amount.
Deadline and cancellation causes remain separately typed. No incomplete value
is returned as a completed result.

## Scope

One checked-term call, family evaluation or protocol-slot operation under the
caller-supplied finite limits. Each value and storage bound is owned by the
component that limits or retains it. A protocol operation that evaluates
several slots shares the caller's execution context as FR-390 specifies; a
retry applies its supplied context anew. A stopped evaluation exposes no
completed or partially materialized value. Checked packages and immutable
environments are reusable.

Input document reading and model normalization are separate admission stages:
FR-106 owns snapshot/invocation byte, object and value limits, and FR-056 owns
model normalization limits. Their stage-local counts remain separate from
checked-term evaluation limits.

## Measurement and Evaluation

| Metric | Target | Threshold | Method |
| --- | --- | --- | --- |
| Individual checked value | Owning value-size limit | The value's setting, bound and needed amount | boundary tests |
| Retained evaluation data | Owner-specific byte limits | The storage owner's setting, bound and needed amount | reservation and release tests |
| Active evaluator frames | `evaluation.live_occurrences` | Frame count and configured bound | recursive boundary tests |
| Source/model/observation intake | Stage-specific limits owned by FR-056 and FR-106 | Stage refusal or stop record | negative-abuse-testing |

## Counter definitions

FR-046 owns predicate and ordered-query semantics; FR-047 owns finite graph
traversal and identity; FR-107 owns state-clause evaluation; FR-390 owns
protocol-slot evaluation and shared-context ordering. Each owner preserves its
semantic order and names the applicable value or storage bound. A bound is
checked before the operation that would exceed it; a denied reservation leaves
the retained value unchanged.

Nesting depth is not itself a limit (ADR-030 D-1). The checked-term, family and
graph implementations use explicit heap stacks where their owning requirements
specify deep-input behavior; TC-137 and TC-131 exercise the deep cases on a
512 KiB stack.

## Verification

Tests invoke checked-term, family and protocol-slot entry points with limits at,
below and above their bounds while holding unrelated limits sufficient. Tests
cover ordered sequences, nested predicate calls, checked-value comparisons,
materialized results and cyclic/diamond graphs. Storage-owner tests verify
reservation, release and unchanged state after denial. A retry with sufficient
limits returns the same value without changing checked inputs.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| NFR-009-AC-1 | Each checked-value and storage owner applies its configured finite limit independently; a request at the bound is admitted, a request that needs more is stopped, and values above prior defaults are used as supplied. | Test (TC-137, TC-1073) |
| NFR-009-AC-2 | For each value, storage or live-frame bound, the exact-fit case completes and the over-bound case stops before mutation or frame push, naming the setting, bound and needed amount. No partial value is reported as complete. | Test (TC-137, TC-131, TC-1073) |
| NFR-009-AC-3 | A needed amount that cannot be represented and a physical allocation failure remain distinct from a configured-limit stop; all return typed outcomes with no completed value and no wrapped or saturated count. | Test (TC-137) |
| NFR-009-AC-4 | Re-evaluation leaves the checked package and immutable environment unchanged and returns the same semantic result for equal inputs and effective limits. Sequential protocol slots share the caller's execution context as FR-390 requires. | Test (TC-137, TC-1073, TC-142) |

## Dependencies

- [FR-049](../functional/FR-049-admit-composed-evaluation-inputs.md) owns the typed input and report boundary.
- [FR-046](../functional/FR-046-execute-predicates-and-ordered-queries.md) owns predicate/query operator order.
- [FR-047](../functional/FR-047-evaluate-finite-object-reference-graphs.md) owns graph identity and Boolean meaning.
- [FR-255](../functional/FR-255-name-the-setting-that-raises-a-reached-limit.md) owns public value/storage setting names. FR-056/FR-106 own pre-evaluation intake limits and their stage-local counts.
