---
id: TC-3302
title: "Expression fold visits children before parents and returns the root result"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-356
    type: verifies
---
# TC-3302: Expression fold visits children before parents and returns the root result

## Description

Verify the public `fsl-forms::Expression::fold` visits each arena node once in
bottom-up order, passes child results in `ExprNode::children()` order, returns
the root result, and handles deep input without growing its own native stack.

Scope: FR-356-AC-13.

## Test Procedure

1. Build an expression with a branching `If`, a variadic `Call` or
   `Collection`, and a leaf whose result is distinct from its siblings.
   In the callback, record each `ExprId` and return a value that includes
   that node's kind and the ordered child-result slice.
2. Verify `ExpressionBuilder` rejects an `ExprId` used by two parents and
   rejects an `ExprId` repeated in two child positions of one parent. This
   confirms that a valid expression is a tree and does not require shared
   child-result semantics from `fold`.
3. Build a 100,000-deep unary `Negate` expression using the expression
   builder. Run `fold` on a thread with a 512 KiB stack. The callback returns
   one plus the sum of its child results and does not recurse.

The callback receives `(ExprRef, &[T])` and returns `T: Clone`; each element
of the slice is the result for the corresponding child in
`ExprNode::children()` order. The fold is responsible for its traversal stack
only. Callback stack safety is outside the criterion.

Tag the tests `#[trace("TC-3302", "FR-356-AC-13")]`.

## Expected Results

- Step 1 records the exact callback sequence `0..Expression::len()` in
  ascending `ExprId` order, visiting every arena node exactly once. Each
  child is visited before its parent. The child-result slice follows `ExprNode::children()`
  order for the `If` branches and the variadic arguments or elements, and the
  returned value is the callback result for `Expression::root_id()`.
- Step 2 returns `TreeRefusal::ClaimedTwice` for both a reparented child and
  a child repeated in one parent's positions. The invalid expression is never
  built or passed to `fold`.
- Step 3 completes without stack overflow on the 512 KiB thread. The root
  result equals the expression's node count.
