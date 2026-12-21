---
id: TC-865
title: "An unsupported or incomplete superseding run is unresolved, never holds, and names its limit"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-343
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-344
    type: verifies
---
# TC-865: An unsupported or incomplete superseding run is unresolved, never holds, and names its limit

## Description

Verify the mutation controls: classifying `unsupported` as admitted, or
incomplete as holds, turns this test red. An incomplete case names the
limit it reached, its value and the case member that raises it.

Scope: FR-343-AC-5, FR-344-AC-4.

## Test Procedure

1. A pair whose `superseding` unit adds a protocol over `test/counter` with a
   repeat whose body contains only a check and makes no progress, as in
   `fsl-conformance/cases/repeat-no-progress.native`. Supply
   `fsl-conformance/cases/counter-package.json` beside the original
   ConfigVersion package. The unsupported protocol form refuses compilation
   with `unsupported_construct`/`not-yet-implemented`. Keep the original
   healthy-parent clause and case unchanged. The `prior` unit has no
   supplement. Run the gate.
2. A pair whose `superseding` model requires more than one state to explore.
   Run the healthy-parent case with `model_limits.max_states` set to 1.
3. Run the same pair with the same finite state bound and confirm that the
   prior side's incomplete result is preserved as unresolved, not treated as
   not applicable.
4. Move step 1's protocol supplement to the `prior` unit; the `superseding`
   unit is the original ConfigVersion unit. Supply the same genuine package
   documents and unchanged healthy-parent case.
   Run the gate.

Each expected result is a literal in the test. Tag the tests
`#[trace("TC-865", "<AC>")]`.

## Expected Results

- Step 1: prior `admitted`, superseding `unsupported` at `compile`, with
  code `unsupported_construct` and cause `not-yet-implemented`; the case
  is `unresolved (unsupported)`; verdict unsupported, exit 21.
- Step 2: prior `admitted`, superseding `incomplete`; the case is
  `unresolved (incomplete)`, its entry naming `cause: search-limit`,
  `model_check.max_states`, the bound and needed count, and member
  `model_limits`; verdict incomplete, exit 22.
- Step 3: prior `incomplete` at `evaluate`; the case is `unresolved
  (incomplete)`, not `not applicable`.
- Step 4: prior `unsupported` at `compile`; the case is `unresolved
  (unsupported)`, not `tool failure`; its code is `unsupported_construct`
  and cause `not-yet-implemented`, and the superseding run is `admitted`;
  verdict unsupported, exit 21.
- No case is `holds`.
