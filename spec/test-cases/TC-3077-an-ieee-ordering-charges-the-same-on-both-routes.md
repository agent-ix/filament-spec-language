---
id: TC-3077
title: "IEEE ordering semantics match on the source and package routes"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-397
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-940
    type: verifies
---
# TC-3077: IEEE ordering semantics match on the source and package routes

## Description

Verify that whether a `numeric_equal` node is an ordering part is read from the expression's shape on both routes, so a function evaluated from its checked graph and from its written package bytes has equal completed semantics and deterministic value-limit outcomes.

Scope: FR-397-AC-30, FR-397-AC-31, FR-940-AC-15.

## Test Procedure

1. Check `f(p, q, r: Float64[nearest-even]): Boolean` with each FR-397-AC-30 ordering body, emit it, read the bytes back, and call `f` on the source package and on the `BarePackage` of the read, with `p` `1.0` and with `p` a quiet NaN.
2. Do the same, with `p`, `q`, `r` at `1.0`, `2.0`, `3.0`, for FR-397-AC-31's hand-written composition, its two near-miss bodies and `p < q and numericEqual(p, p)`.

Test: `fsl-eval/tests/it/ieee_ordering_route_parity.rs` source/package ordering parity cases.

## Expected Results

- Step 1: equal completed result or refusal, including IEEE values and flags, on both routes for every body and input.
- Step 2: the hand-written composition and `p < q` have equal results; near-miss compositions and the standalone `numericEqual(p, p)` preserve their distinct IEEE comparison semantics on both routes.
