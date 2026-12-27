---
id: TC-3220
title: Composition owning world uses native storage and cancellation
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-1044
    type: verifies
---
# TC-3220: Composition owning world uses native storage and cancellation

## Description

Verify that package analyze uses the caller's native storage allowance and
cancellation for root and premise-component owning worlds (FR-1044-AC-16).

## Test Procedure

1. Build the admitted owning world with sufficient storage, then with zero
   storage and with already-requested cancellation.
2. Compare a package composition with a root and a premise component to the
   source route, and exercise a package request without a composition.

## Expected Results

- Sufficient storage admits the owning world and retains its closed declaration
  set and unit table. Zero storage refuses the first positive reservation
  without a partially built world. Cancellation returns its original cause.
- A native storage denial through the package composition route retains the
  bound and needed amount, reports `stage_limit_exceeded` for
  `i2.native_join_storage`, exits 22, and emits no partial item. The source route
  and a package request without a composition retain their results.
