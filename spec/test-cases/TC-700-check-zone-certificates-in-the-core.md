---
id: TC-700
title: "The in-core checker accepts valid zone certificates and rejects every tampering"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-245
    type: verifies
---
# TC-700: The in-core checker accepts valid zone certificates and rejects every tampering

## Description

Verify `check_zone_certificate` on valid certificates, each tampering, budgets, and the Kani harnesses of its DBM code.

Scope: FR-245-AC-1 to FR-245-AC-4, FR-245-AC-5, FR-245-AC-6, FR-245-AC-8, FR-245-AC-9 and FR-245-AC-12.

## Test Procedure

Fixtures: the certificates of TC-699; the tamperings of FR-245-AC-2; the Kani harnesses of the checker's DBM operations; the `Lock` model (FR-237-AC-6) and its variants; the workspace's `cargo metadata`.

1. Check each valid certificate.
2. Check each tampered certificate.
3. Check AC-1's certificate with `max_certificate_edges` 1.
4. Run the Kani harnesses for dimension at most 3 with bounds in `[-8, 8]`.
5. Check FR-244-AC-4's certificate, that certificate without the `locked` mark, and a `locked`-marked certificate for the `ping`-resets-`x` variant.
6. Read every core crate's normal, dev and build dependencies from `cargo metadata`.
7. Check the refinement-form certificates of FR-244-AC-5, the `locked`-mark and `positions` tamperings, a forged initial position, a replaced target position and a changed `taken`; stop a `HeavyEnq` `check_step` on its `value.integer_bits` bound and expire the finite caller deadline during a certificate check (FR-245-AC-8).
8. Check the `Init3` certificate (one failing-but-locked initial state, two passing divergent ones), the certificate with the `locked` mark removed from the initial node of index 1, with a `locked` mark added to the initial node of index 0, and a non-covering `initials[2]`, the `Init3L` variant with the locked state at index 0 (`admitted` from `initials[1]`, and from `initials[0]`), and a forged `Holds` certificate for the variant without the time invariant (FR-245-AC-9).
9. Tamper the `taken` of the edge into the locked entry node (`None`), of an edge inside the locked region and of a passing edge (`Taken::Failing`), and remove, shorten and unsort `candidate_blocks` over a timed abstract model and add it over an untimed one (FR-245-AC-12).

Tag the tests `#[trace("TC-700", "FR-245-AC-n")]`.

## Expected Results

- Step 1: `Accepted`.
- Step 2: `Rejected`, naming the failing node, edge or component.
- Step 3: `Stopped` naming the limit and 1.
- Step 4: every harness passes.
- Step 5: `Accepted`; `Rejected` naming the bad node; `Rejected` naming the reachable `ping` cycle.
- Step 6: no core crate names `fsl-analyze`.
- Step 7: `Accepted` for each refinement-form certificate; `Rejected` `StepFails` at the `ZoneEdge`; `Rejected` `InitialMismatch`; `Rejected` `PostDiffers`; `Stopped` with the common value-bound stop record at `check_step`; `Stopped` with the common stop record of cause `deadline` for deadline expiry; and `Rejected` `Malformed` at `CertificateMember("positions")`.
- Step 8: `Accepted` for the `Init3` certificate; `Rejected` `InitialMismatch` at the initial `ZoneNode` for each of the two marks; `Rejected` `InitialMissing` for the non-covering node; `Accepted` for `Init3L` with `admitted` from `initials[1]` and `WitnessFails` from `initials[0]`; `Rejected` `BadState` at the forged `locked` initial node.
- Step 9: `Accepted` unmodified; `Rejected` `PostDiffers` at the `ZoneEdge` of each wrong `taken`; `Rejected` `Malformed` at `CertificateMember("positions")` for each `candidate_blocks` defect.
