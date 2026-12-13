---
id: FR-004
title: "Verify extracted-body correspondence"
type: FR
relationships:
  - target: "ix://agent-ix/filament-spec-language/US-002"
    type: traces_to
---
# FR-004: Verify extracted-body correspondence

## Description

When an extracted body map is supplied, the compiler shall verify its correspondence against immutable original bytes.

## Inputs

Original/body sources, original region, ordered segments, explicit layout policy and segment budget.

## Outputs

SourceMap yielding original ranges or a map diagnostic.

## Behavior

The map covers every body byte once and permits only selected layout deletion. Locations preserve discontiguous regions. A foreign source label (either of the two source labels of FR-001, authority and identity) or path cannot be used with the map. The source-map API does not decode Markdown or prove fence ownership.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-004-AC-1 | Exact normalized segments yield the corresponding original ranges. | Test (TC-014) |
| FR-004-AC-2 | Deleting an interior token receives invalid_source_map. | Test (TC-014) |
| FR-004-AC-3 | A foreign source passed to map_span receives invalid_source_map. | Test (TC-014) |
| FR-004-AC-4 | An exceeded segment budget receives resource_exhausted. | Test (TC-014) |

## Dependencies

- [US-002](../usecase/US-002-link-exact-models.md) supplies the user need.
- [Detailed contract or implementation evidence](../../fsl-foundation/src/source_map.rs) supplies the scoped context.
