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

Verify the output mappers and their fidelity dispositions. Scope: FR-756-AC-1 through FR-756-AC-3.

## Test Procedure

1. Export the counter model with `inc` and `value <= 5` under each profile, twice.
2. Export a dense-time clause and `Braking`'s flows.
3. Request a TLA+ export for the same counter program with its selected model supplied as `native-model-unit/1` source.

## Expected Results

- Step 1: every obligation `preserved`, every region commented with its identity and span; byte-equal exports.
- Step 2: `conditional` (non-Zeno) and `unrepresented`; neither `preserved`.
- Step 3: the `unsupported` outcome's `unimplemented_capability` diagnostic message names `native-model-unit/1` and says to express the same model as `semantic-ir/2.0.0` JSON; it does not report only that the model source is not JSON.
