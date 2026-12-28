---
id: TC-3314
title: "Bind a finite plan to its admitted package, subject and execution profile"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-1070-AC-9
    type: verifies
---
# TC-3314: Bind a finite plan to its admitted package, subject and execution profile

## Description

Verify that a prepared finite plan cannot be reused for a request whose package,
subject, selected clauses, semantic version, layout, source map, or requested
capabilities differ, and that a compatible cached plan rechecks the current
limits without retaining mutable request state.

## Test Procedure

Prepare a plan for one admitted package and repeat preparation with each binding
field changed independently. Reuse the original prepared plan once with the
same binding and a lower limit, and once for a second request with fresh
frontier, cancellation, scratch, and origin storage.

## Expected Results

Every changed binding is refused before search with the stable typed cause and
original locus. The compatible cache hit observes the new limit. The second
request does not observe frontier, budget, cancellation, or origin state from
the first request.
