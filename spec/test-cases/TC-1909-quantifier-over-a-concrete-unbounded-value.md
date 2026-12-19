---
id: TC-1909
title: "Quantifier over a concrete unbounded value"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-335
    type: verifies
---
# TC-1909: Quantifier over a concrete unbounded value

## Description

Verify FR-335-AC-6: a quantifier over a concrete value of an unbounded collection type is evaluated by visiting that value, and the result is never a claim settlement.

## Test Procedure

Call `p` of FR-335-AC-6 on each concrete set with sufficient finite caller-owned value and search bounds. Test: `fsl-eval/tests/it/evaluation_rulings.rs`.

## Expected Results

The completed results match FR-335-AC-6, including stopping quantifier
evaluation at its first decisive occurrence; no evaluator usage total or
charge log is compared.
