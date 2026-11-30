---
id: TC-3240
title: "A require-certified request settles a proof that is not certified inconclusive"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-1052
    type: verifies
---
# TC-3240: A require-certified request settles a proof that is not certified inconclusive

## Description

Verify that `require_certified` turns an `uncertified` or `trusted` proof into
`inconclusive`, `proof-not-certified`, on every `analyze` route, and changes nothing
else. Also verify that the source profile selection in a checked-package lock
provides the default on every package-backed analyze, run, monitor, plan and
transfer route.

Scope: FR-1052-AC-1 to FR-1052-AC-17.

## Test Procedure

Run each fixture of the criteria once without the policy and once with it,
through `native-analyze/1` for the request member and through `analyze` and
`provider::run` for the library members. For AC-17, exercise every listed
package-backed route with a checked-package lock containing the exact
`assurance_profile` selection and with no such selection. For each, test the
`require_certified` member absent, `true` and `false`; verify source-free/internal
functions still use their explicit `CertificationPolicy` argument. Expected
values are written by hand from the criteria. Tag each test with
`#[trace("TC-3240", ...)]` and the criterion it asserts.

## Expected Results

- When the effective policy is `AdmitAny`, every fixture that otherwise proves
  remains `proved` with its own label.
- With the `filament.assurance.certified/v1` profile in the checked-package
  lock, an absent member selects `RequireCertified`; explicit `true` does the
  same and explicit `false` selects `AdmitAny`. Without the profile, an absent
  or false member selects `AdmitAny`, while true selects `RequireCertified`.
- With it, an `uncertified` or `trusted` proof is `inconclusive`,
  `proof-not-certified`, with its basis and certification and no
  `certification` member; a `certified` proof and every other result are
  unchanged.
- A `require_certified` that is not a boolean refuses the request.
