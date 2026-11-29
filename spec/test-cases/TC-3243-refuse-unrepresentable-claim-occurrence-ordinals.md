---
id: TC-3243
title: "Refuse claim occurrence ordinals outside O-09 identity range"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-201
    type: verifies
---
# TC-3243: Refuse claim occurrence ordinals outside O-09 identity range

## Description

Verify that a source claim occurrence ordinal that cannot fit O-09's `u32`
identity field is refused with a typed error, rather than aliased to a distinct
occurrence. Scope: FR-201-AC-87.

## Test Procedure

Construct two occurrences with the same node and claim role, one at ordinal
`u32::MAX` and one at `u32::MAX + 1`. Pass each to the O-09 claim identity
constructor.

## Expected Results

The `u32::MAX` occurrence produces an identity with ordinal `u32::MAX`. The
larger ordinal returns the typed `ClaimOrdinalOutOfRange` error carrying its
original ordinal; it produces no identity.
