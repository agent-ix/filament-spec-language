---
id: TC-831
title: "S6a evaluates case and construction, propagates stopped operands and faults on a broken invariant"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-322
    type: verifies
---
# TC-831: S6a evaluates case and construction, propagates stopped operands and faults on a broken invariant

## Description

Scope: FR-322-AC-1, FR-322-AC-2, FR-322-AC-4.

## Test Procedure

1. Evaluate `area` (FR-318-AC-1) on `Shape::Empty`, `Shape::Circle(3)` and
   `Shape::Rect(2, 3)`; evaluate a `case` with a nested `case` arm.
2. Under `CheckMode::Kernel`, with `type Small = Int[0, 3]` and `q` holding
   `2, 2`, evaluate a `case` over `Shape::Circle(sum<Small>(x in q: x))` and
   the construction `Shape::Rect(sum<Small>(x in q: x), f())` with `f`
   instrumented.
3. Inject a scrutinee whose `VariantId` matches no arm.
4. Evaluate a recursive sum over a `Tree` 10,000 levels deep under default
   limits. Use the unchanged TC-830 step 4 Tree and QSL-503's original
   recursive sum, with exactly the same source/value through direct
   checked-call and public replay APIs, under sufficient and insufficient
   value/live-storage bounds.
5. Run FSpec TC-265's cases (tag `FSpec-TC-265`).

Tag each test `#[trace("TC-831", "<AC id>")]`.

## Expected Results

- Step 1: 0, 27, 6, with the arm and bindings named in FR-322-AC-1; the
  inner arm's value for the nested `case`.
- Step 2: `Undefined::SumOutOfDomain` both times; no arm body is evaluated;
  `f` is never called.
- Step 3: `Err(InternalFault)` naming S6a; no refusal.
- Step 4: sufficient bounds complete with the original fixture's sum and no
  host stack overflow; insufficient bounds return the same typed stopped
  outcome through direct checked-call and replay without a partial value.
- Step 5: TC-265's outcomes.
