---
id: FR-1077
org: agent-ix
title: "Preserve population exactness in batch assessment"
type: FR
relationships:
  - { target: ix://agent-ix/filament-spec-language/FR-106, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-139, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-883, type: depends_on }
  - { target: ix://agent-ix/filament-specification/FR-112, type: depends_on }
---
# FR-1077: Preserve population exactness in batch assessment

## Description

When a qualified batch assesses an admitted population, the assessment
owner SHALL preserve exact mathematical results, semantic errors and findings.

## Behavior

Complete native admission before allocating device resources. Freeze the snapshot
or event-time view at its existing closure and revision. Event-time windows
use the owner's half-open interval [start, end).
Preserve typed object identities, population membership, field presence,
reference integrity and collection semantics. Represent bounded columns with
a canonical row-to-object map and typed target slots. Keep missing values
and unknown membership separate from explicit absence. Validate offsets,
collection capacities, reference tags and arithmetic bounds before dispatch.
On CPU, batch workers fill caller-admitted slots associated with that view.
The assessment owner validates completeness and folds in the authorized order
before publishing a result.

The kernel evaluates eligible per-object work and reduces only results for
the same view and rule. For fixed-width integer or scaled exact arithmetic,
prove bounds for intermediate accumulators, scale conversions, comparisons
and final conversion. Regroup a reduction only when its mathematical result
and rounding are unchanged; local capacity refusals may differ from a
sequential fold. Otherwise use the canonical fold. A representation lacking
a safe exact bound is
ineligible. Retain the existing evaluator for unqualified rational, decimal,
collection and related-workflow operations. Preserve declared exact values
and any signed decimal scale and rounding policy used by the reference.

Reduce conditions, counts and aggregates with the specified rules for
empty populations, incompleteness, undefined fields and incomparable values.
Unknown required membership cannot establish aggregate success. An absent
reference target in a complete population yields the existing dangling
refusal; the same absence in an incomplete required population yields the
existing incomplete result.
Publish candidates and findings in canonical order. Preserve the source and
object locus of an admitted fact or semantic refusal. Failed or malformed
device results provide no assessed result. The settled result records the
admitted view and completeness premises; route-local resource refusals may
differ.

## Dependencies

[FR-106](./FR-106-admit-snapshots-and-invocations.md) owns snapshot and
reference admission.
[FR-139](./FR-139-type-and-evaluate-population-valued-expressions.md) and FSpec
FR-112 own population evaluation, membership and closure.

## Shared runtime

A batched assessment SHALL validate population membership, reference closure and origin shadows for each row. A foreign row handle is rejected before observation. See [FR-1097-AC-7](./FR-1097-define-exact-product-row-visitors-and-lifetimes.md).

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-1077-AC-1 | Over equal admitted data, two lane widths reproduce the reference result for an empty closed population, a mixed valid population, and a missing value. A target absent in a complete population produces the native dangling refusal and the same target absent in an incomplete required population returns incomplete. Unknown required membership cannot produce aggregate success. | Test |
| FR-1077-AC-2 | An exact integer sum at the layout boundary and an exact scaled comparison match the reference. A sum with a fitting final value and an unrepresentable intermediate is ineligible for that representation before dispatch. A decimal reduction whose intermediate rounding makes regrouping observably different retains its canonical fold. An unsupported rational or collection operation retains the reference route. | Test |
| FR-1077-AC-3 | For a closed event-time window, the result includes an observation exactly at its start and excludes one exactly at its end. An admitted correction creates a new view and results of the old view keep their original evidence. Reordering independent worker completions leaves canonical result order and the selected semantic violation unchanged; route-local resource refusals may differ. Bad offsets and invalid reference tags cannot produce assessed evidence. | Test |
