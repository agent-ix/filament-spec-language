---
id: TC-832
title: "S6a evaluates union construction and the selected case arm"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-322
    type: verifies
---
# TC-832: S6a evaluates union construction and the selected case arm

## Description

Scope: FR-322-AC-3.

## Test Procedure

1. Evaluate `Shape::Rect(2, 3)` and `area(Shape::Rect(2, 3))` on the
   interpreter and S6a evaluator.
2. Repeat with a value or live-storage bound that stops construction or the
   selected arm.

Tag each test `#[trace("TC-832", "<AC id>")]`.

## Expected Results

- Step 1: both evaluators return equal values and typed outcomes; neither
  evaluates an unselected arm.
- Step 2: both return the same typed stopped outcome with no partial value.
