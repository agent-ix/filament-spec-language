---
id: TC-2490
title: "The timed checker trusts no stated timed fact"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-921
    type: verifies
---
# TC-2490: The timed checker trusts no stated timed fact

## Description

The timed checker trusts no stated timed fact.

Scope: FR-921-AC-1, FR-921-AC-2, FR-921-AC-3, FR-921-AC-5 to FR-921-AC-15, FR-921-AC-22, FR-921-AC-23 and FR-921-AC-29.

## Test Procedure

Alter TC-2489's digital document: one value, the identity, `route`, `scale`, one key's cap, one removed row, one added unreachable row; check each. Tests: `fsl-analyze/tests/it/timed_product_certificate.rs` `altered_timed_value_is_rejected`, `stated_route_and_scale_are_compared`, `timed_rows_cover_exactly_the_rebuilt_product`, `an_infinite_expected_time_is_rederived_not_claimed` (all negative).

For FR-921-AC-6, add a row to the infinite document, and empty the rows of a finite expected-elapsed document.

For FR-921-AC-7, check the workload documents of an infinite expected time, the race document against the race whose toggle is delayed longer, and one with a value row added.

For FR-921-AC-5, give each row of the route admission table and each entry of the locked-run value mapping to EN-5 and to the checker, and compare each answer with the route or value written by hand in the test.

For FR-921-AC-9 to FR-921-AC-13, alter the every-scheduler documents and witnesses of FR-204-AC-30, AC-33, AC-34 and AC-35 as those criteria state and check each directly; for FR-921-AC-14 and FR-921-AC-15, check the stopping rule and the best-exit value on hand-built products.

For FR-921-AC-8, alter the `time-window-measure` documents of FR-204-AC-27 as that criterion states and check each; for FR-921-AC-22, check the absorption rule and the lock pre-pass of the window check on hand-built graphs. For FR-921-AC-23, run each graph pass on a hand-built product with a transition or state bound below the next required visit, then with sufficient capacity; verify typed deadline propagation by expiring the caller's finite deadline during a separate graph pass.

Tag each test with `#[trace("TC-2490", ...)]` and the FR-921 criterion it asserts.

## Expected Results

- Value: `InequalityFails`; identity: `IdentityMismatch`.
- Route and scale: `ObjectiveMismatch`; cap: `Malformed` at `values`.
- Missing or extra row: `Malformed` at `values`.
- Table and mapping: EN-5 and the checker each give every hand-written route and value.
- A row in the infinite document, or no row in the finite one: `Malformed`.
- Every-scheduler documents and witnesses: the refusals, rejections and `replay-parity` outcomes FR-921-AC-9 to FR-921-AC-15 state; the positive-time self-loop refused as unsupported, and the zero-delay end component with an exit passing only once collapsed.
- FR-921-AC-23 and AC-29: insufficient state/transition capacity returns the typed `Stopped` limit result before a verdict and settles incomplete; sufficient capacity completes each pass. Finite deadline expiry preserves its typed cancellation/deadline cause and is never accepted or treated as a failed premise.
