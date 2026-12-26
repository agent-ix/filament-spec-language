---
id: TC-3312
title: "Every storage owner stops at its byte limit"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-255
    type: verifies
---
# TC-3312: Every storage owner stops at its byte limit

## Description

Verify that the certificate checker, the evaluator caches, suspended
evaluation sessions and collection builders each reserve bytes against their
own `storage.*` setting before growing, release them on drop, and stop with
the common `storage-limit` stop record instead of an allocation failure.

Scope: FR-255-AC-73, FR-255-AC-74, FR-255-AC-75, FR-255-AC-76,
FR-255-AC-77 and FR-255-AC-78.

## Test Procedure

1. List the settings with no configuration and read the four `storage.*`
   defaults; override each in turn and confirm no other setting changes.
2. Check a certificate whose retained data needs one byte more than
   `storage.checker_bytes`, then exactly the bound; drop the checker and read
   the reserved total. Settle an analysis item whose readmission replay
   stops at `storage.checker_bytes`.
3. Run a model check with the truth cache bound to 0, to one entry, and to the
   default; compare answers; raise cancellation while only cache hits serve
   the run. Build two model systems from one run input bound to one cache
   owner.
4. Evaluate a deep pending list and a large-leaf list under
   `storage.session_bytes` one byte below and exactly at the need.
5. Build collections from large leaves and from high-duplicate-rate input
   under `storage.builder_bytes` one byte below and exactly at the need.
6. Repeat the over-bound runs of steps 4 and 5 with an evaluator cache
   memoizing every grown value at a bound of 0 and at the default.

Tag the tests `#[trace("TC-3312", "FR-255-AC-73")]` through
`#[trace("TC-3312", "FR-255-AC-78")]`.

## Expected Results

- Step 1: finite defaults 1073741824, 268435456, 268435456 and 1073741824; an
  override changes only its own setting.
- Step 2: one byte below the need returns a `storage-limit` stop naming
  `storage.checker_bytes`, the bound and the needed bytes; exactly the bound
  succeeds; the reserved total is 0 after the drop. The item settles
  `incomplete` with `limit-reached`, limit `checker_bytes`, setting
  `storage.checker_bytes` and the bound, not a request refusal.
- Step 3: the answers are equal for every cache bound with no stop; the
  cancelled run stops as `cancelled`. Both systems report the one owner.
- Steps 4 and 5: below the need a `storage-limit` stop names
  `storage.session_bytes` or `storage.builder_bytes` with bound and needed
  bytes; at the need the run completes with the same distinct result.
- Step 6: each over-bound run ends in its owner's `storage-limit` stop with
  the same setting, bound and needed bytes at both cache bounds, never an
  allocation failure.
