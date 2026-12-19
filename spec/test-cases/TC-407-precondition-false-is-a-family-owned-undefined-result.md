---
id: TC-407
title: "A false dispatched precondition reaches the caller as a family-owned undefined result, not a kernel Undefined"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-090
    type: verifies
---
# TC-407: A false dispatched precondition reaches the caller as a family-owned undefined result, not a kernel Undefined

## Description

Verify FR-090-AC-11. Suppose an FR-151 dispatched call's selected method has
an effective precondition that evaluates to `false`. The caller then receives
an `Evaluation` whose `outcome` is
`FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(cause))`, whose
`cause.undefined_record().reason` is `precondition-false`, category
`undefined`, and whose `location` is the dispatched call node's location.
The result is not a family refusal, not a kernel `Outcome::Undefined` inside
`FamilyOutcome::Evaluated` and not a panic. The kernel `Undefined` has no `PreconditionFalse` variant (ADR-013
O-13, O-16). Scope: FR-090-AC-11.

The fixture is `fsl-eval/tests/it/dispatch_calls.rs`'s D06 scenario (FSpec TC-196
D06): an `A`-typed receiver whose operation `size` has precondition `false`.
That test asserts `Outcome::Undefined(Undefined::PreconditionFalse(_))` on
FSL's kernel copy, which is the shape ADR-013 O-16 removes.

This catches three faults: keeping `PreconditionFalse` as a kernel
`Undefined` reason; carrying it in `FamilyResult::Refused`, which collapses
category `undefined` into `refusal`; and reporting the root of the evaluated
expression as the call locus instead of the dispatched call node.

## Test Procedure

1. Reuse `fsl-eval/tests/it/dispatch_calls.rs`'s D06 package: an `A`-typed receiver
   `a1` whose operation `size` has precondition `false` and no redefinition
   ancestor.
2. Evaluate the checked clause expression holding the dispatched call
   through `CheckedPackage::evaluate`, with finite caller-owned value,
   search, frame and storage bounds sufficient for the call.
3. Match the result as `Ok(e)` and `e.outcome` as
   `FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(cause))`, and take
   `record = cause.undefined_record()`.
4. Read the payload from `record.fields`. No downcast to the `StateModel`
   cause type is needed.

Tag the test `#[trace("FR-090-AC-11", "TC-407")]`.

## Expected Results

- Step 3's `record.reason` is `UndefinedReason` `precondition-false`.
- Step 4's `record.fields` name operation `size`, selected method `model.A.size`
  and receiver `a1`.
- Step 3's `e.location` is the `filament_semantic_value::location::ExpressionLocation` of the dispatched call
  node `a1.size()`, which differs from the location of the evaluated clause
  expression's root.
- Step 2 does not panic, and its result matches step 3's pattern;
  `e.outcome` is not `FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(_))`
  and not `FamilyOutcome::Evaluated(Outcome::Undefined(_))`.
