---
id: TC-1191
title: "Cancellation through contract admission and pre-admitted entries"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-262
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-401
    type: verifies
---
# TC-1191: Cancellation through contract admission and pre-admitted entries

## Description

Verify that cancellation is observed during supplied-value admission or
evaluation and preserves its original cause. `filament-eval`'s Begin with
contract admission checks the caller's Cancel during argument admission.
`fsl-eval`'s `call`, `evaluate` and `call_supplied` preserve the caller's
Cancel across admission and evaluation. Scope: FR-262-AC-12, FR-401-AC-9 and
FR-401-AC-10.

## Test Procedure

1. Through `filament-eval`'s Begin with contract admission, begin the admitted
   `g(x: Int[0, 9], y: Int[0, 9]): Boolean` with `3` and `4`, and a checked
   expression with those parameter values: with Cancel `Requested` before
   Begin, with Cancel `Deadline` at the supplied-value run's first poll for
   the second argument, without cancellation, and with cancellation triggered
   after successful admission.
2. Over the TC-918 `Compare` package, call `call` with Cancel set to
   `Requested`, then `Deadline`. Over the FR-090 population query of
   `model_reference_queries.rs`, call `call` and `evaluate` with those causes,
   then trigger cancellation at each expected operation boundary.
3. Over the `Compare` package and the two-argument `g` package, call
   `call_supplied` with an uncancelled supplied-value Cancel and a distinct
   Cancel set to `Requested`, then `Deadline`. Then call it with the caller's
   Cancel set to `Requested` and the supplied-value Cancel uncancelled.

## Expected Results

1. Cancelled runs stop with the common stop record carrying the original
   cause and no session. Uncancelled runs return a session.
2. Each operation stops with the common stop record and original cause. A
   cancellation at a later operation boundary preserves completed earlier
   work and prevents the next operation from running.
3. `call_supplied` preserves the caller's and supplied-value cancellation
   causes independently. A distinct handle's state does not replace the
   original caller cause.
