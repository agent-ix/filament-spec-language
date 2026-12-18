---
id: NFR-009
title: "Bound composed state evaluation work and retained values"
type: NFR
quality_attribute: performance_efficiency
relationships:
  - { target: ix://agent-ix/filament-spec-language/FR-046, type: constrains }
  - { target: ix://agent-ix/filament-spec-language/FR-047, type: constrains }
  - { target: ix://agent-ix/filament-spec-language/FR-049, type: constrains }
---
# NFR-009: Bound checked-term evaluation work and retained values

## Statement

If the next charged checked-term evaluation operation exceeds its selected
caller ceiling, then the owning evaluator SHALL stop before performing or
retaining that operation and SHALL return its typed incomplete/resource-limit
outcome without a completed partial value.

## Scope

One checked-term call, family evaluation or protocol-slot operation, using the
caller-owned `filament.value.accounting/v2` cursor. The ten `ScalarLimits` counters,
setting names and defaults are the single table in FR-255 and FSpec FR-323;
this requirement adds no second counter set or alternate accounting identity.
Each applicable counter is inclusive, independently caller-settable above or
below its default, and has no ceiling (ADR-030 D-1). A protocol operation that
evaluates several slots shares its cursor as FR-390 specifies; a new evaluation
retry uses a fresh cursor. Exhaustion exposes no completed or partially
materialized value. Checked packages and immutable environments are reusable.

Input document reading and model normalization are separate admission stages:
FR-106 owns snapshot/invocation byte, object and value limits, and FR-056 owns
model normalization limits. Their counters are not evaluation cursor counters.
This NFR does not preserve the retired `filament.state.evaluation-work/1`
accounting identity or its `StateView` input-validation grants.

## Measurement and Evaluation

| Metric | Target | Threshold | Method |
| --- | --- | --- | --- |
| Checked-value arithmetic and normalization | Applicable `ScalarLimits` fields | FR-255 accounting table | negative-abuse-testing |
| Checked-term execution, sequence occurrences and graph work | `work_units`, `value_occurrences` and other applicable `ScalarLimits` fields | FR-255 accounting table | negative-abuse-testing |
| Materialized result | `result_units` and other applicable `ScalarLimits` fields | FR-255 accounting table | negative-abuse-testing |
| Source/model/observation intake | Stage-specific limits owned by FR-056 and FR-106; not cursor dimensions | FR-056 / FR-106 | negative-abuse-testing |

## Counter definitions

The caller's cursor and FR-255/FR-323 counter definitions govern all checked-term
grants. FR-046 owns predicate and ordered-query operation order; FR-047 owns
finite graph traversal and identity; FR-107 owns state-clause evaluation; and
FR-390 owns protocol-slot evaluation and shared-cursor ordering. Each owner
defines its grant point and typed result. A grant is checked before the
operation it governs, zero is an effective limit, and a denied grant does not
perform that operation. This requirement does not restate those operation
tables or introduce a separate input-validation counter.

Nesting depth is not itself a limit (ADR-030 D-1). The checked-term, family and
graph implementations use explicit heap stacks where their owning requirements
specify deep-input behavior; TC-137 and TC-131 exercise the deep cases on a
512 KiB stack.

## Verification

Rust public-API tests invoke checked-term, family and protocol-slot entry points
and independently count representative inputs for each applicable
`ScalarLimits` counter. They run zero/no-work, exact, one-short and above-default
requests while holding other dimensions sufficient. Tests cover ordered
sequences, nested predicate calls, checked-value comparisons, materialized
results and cyclic/diamond graphs. Mutation controls remove individual grant
sites and require the exact-boundary case to fail. A sufficient retry after
exhaustion returns the same value with a fresh cursor and unchanged inputs.

### Shared evaluation account

The caller-owned exclusive `&mut Cursor` funds the whole reached S6a scope,
including nested applications, and preserves one paid prefix across calls.
Composing evaluation does not reset spend. A caller begins a fresh scope with
a fresh cursor. Physical polling has no logical debit. There is one accounting
identity; `filament.value.accounting/v2` is its serialized name where present,
not a selector.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| NFR-009-AC-1 | Every applicable `filament.value.accounting/v2` counter is one of FR-255's ten accounting rows, uses that row's units/default/setting name, and can be lowered or raised independently; zero remains effective and a value above the default is used as given. The retired `filament.state.evaluation-work/1` identity is not exposed by checked-term evaluation. | Test (TC-137, TC-1073) |
| NFR-009-AC-2 | For each applicable charged dimension, the independently counted exact case completes and the one-short case stops before the denied operation, retaining successful usage only and no completed partial value. | Test (TC-137, TC-131, TC-1073) |
| NFR-009-AC-3 | A counter overflow (a grant that would carry a consumed counter past `u64::MAX`) and a grant denied for a reason other than a configured limit (the stand-in for an allocator refusal) reached by a checked-term call each return the typed stop naming the affected counter and grant point, with no completed value and no wrapped or saturated count; no caller classifies either from diagnostic text. | Test (TC-137) |
| NFR-009-AC-4 | Re-evaluation starts with a fresh cursor, leaves the checked package and immutable environment unchanged, and returns the same result and usage when inputs and effective limits are equal; sequential protocol slots share one cursor as FR-390 requires. | Test (TC-137, TC-1073, TC-142) |
| NFR-009-AC-5 | Composing two admitted operations under one cursor bounds their combined prefix. Running the same operations with a fresh cursor for each uses the original allowance for each operation. | Test |

## Dependencies

- [FR-049](../functional/FR-049-admit-composed-evaluation-inputs.md) owns the typed input and report boundary.
- [FR-046](../functional/FR-046-execute-predicates-and-ordered-queries.md) owns predicate/query operator order.
- [FR-047](../functional/FR-047-evaluate-finite-object-reference-graphs.md) owns graph identity, Boolean meaning and its shared-cursor grant points.
- [FR-255](../functional/FR-255-name-the-setting-that-raises-a-reached-limit.md) owns the single public setting table and the ten accounting settings. FR-056/FR-106 own pre-evaluation intake limits. Their identities and counters are not reused or silently reinterpreted.
