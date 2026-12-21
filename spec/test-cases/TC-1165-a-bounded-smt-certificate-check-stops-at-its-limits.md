---
id: TC-1165
title: "A bounded SMT certificate check stops at its limits and on cancellation"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-314
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-127
    type: verifies
---
# TC-1165: A bounded SMT certificate check stops at its limits and on cancellation

## Description

Verify that `check_smt_proof` and `check_refinement_smt_proof` run under
FR-245's `CertificateCheckLimits` and FR-276's `Cancel` handle, return
`Stopped` naming the limit, value and setting or the cancellation source,
and that FR-127 settles a stopped check V-7, never `proved`.

Scope: FR-282-AC-21 and FR-314-AC-5.

## Test Procedure

1. Check TC-893's AC-1 bounded certificate with `max_certificate_bytes` 1;
   with `max_certificate_edges` one below its proof's command count plus
   its premise and discharge entries; with it exactly equal to that count;
   with both limits at their defaults;
   and with a `Cancel` handle cancelled before the call. Settle each
   through FR-127's map.
2. Check TC-893's `QueryMismatch` certificate with `max_certificate_bytes`
   equal to its carried query's bytes plus the printed bytes of its expected
   query, leaving out its proof's bytes.
3. Check TC-893's `CasRefinesCounter` certificate through
   `check_refinement_smt_proof` with `max_certificate_bytes` 1.
4. During source provision admission/source parsing, and separately during certificate document parsing, cancel with `Requested`; also call with the handle uncancelled.
5. Inspect the checker inputs and verify no solver search state is passed; provide identical certificate and query inputs with solver state present or omitted.
6. Repeat each check under the same limits.

Tag the tests `#[trace("TC-1165", "FR-314-AC-5")]`, `#[trace("TC-1165", "FR-282-AC-21")]`.

## Expected Results

- Step 1: `Stopped` naming `MaxCertificateBytes`, 1 and
  `certificate_check.max_certificate_bytes`, settling `incomplete`,
  `resource-incomplete`, `unavailable`; `Stopped` naming
  `MaxCertificateEdges`; `Verified` at the exact count; `Verified`; `Stopped(Cancelled{Requested})`,
  settling `incomplete`, `cancelled{requested}`.
- Step 2: `QueryMismatch`, not `Stopped`.
- Step 3: `Stopped` naming `max_certificate_bytes`.
- Step 4: source or document parsing stops at its next defined poll
  checkpoint with cancellation retaining `Requested`; no accepted certificate
  or truth value. Uncancelled inputs continue normally.
- Step 5: the checker has no solver-state input and its verdict depends on the certificate and query inputs only.
- Step 6: equal results.
