---
id: TC-2106
title: "The TLA+ and Lean mappers classify each obligation"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-756
    type: verifies
---
# TC-2106: The TLA+ and Lean mappers classify each obligation

## Description

Verify the output mappers and their fidelity dispositions. Scope: FR-756-AC-1 through FR-756-AC-4.

## Test Procedure

1. Export the counter model with `inc` and `value <= 5` under each profile, twice.
2. Export a dense-time clause and `Braking`'s flows.
3. Request a TLA+ export for the same counter program with its selected model supplied as `native-model-unit/1` source.
4. Request a target file under each profile for a future temporal obligation over a finite semantic-IR counter with an initial snapshot and a Boolean input used by its operation's precondition and postcondition.
5. Repeat both requests with a postcondition that compares the operation result with the Boolean input.

## Expected Results

- Step 1: every obligation `preserved`, every region commented with its identity and span; byte-equal exports.
- Step 2: `conditional` (non-Zeno) and `unrepresented`; neither `preserved`.
- Step 3: the `unsupported` outcome's `unimplemented_capability` diagnostic message names `native-model-unit/1` and says to express the same model as `semantic-ir/2.0.0` JSON; it does not report only that the model source is not JSON.
- Step 4: the file bytes equal the outcome's target text. The transition binds the Boolean input over the whole target Boolean domain and retains both operation clauses. The single `preserved` record names the requested obligation and claims its source-mapped target regions.
- Step 5: both requests settle `unsupported`. The diagnostic identifies the operation result read and neither target file is created.
