---
id: TC-830
title: "Union values round-trip through v2 union_value nodes at any depth"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-321
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-277
    type: verifies
---
# TC-830: Union values round-trip through v2 union_value nodes at any depth

## Description

Scope: FR-321-AC-3, FR-321-AC-4, FR-321-AC-5, FR-277-AC-4,
FR-277-AC-5.

## Test Procedure

1. Convert `Shape::Empty`, `Shape::Circle(4)` and a depth-3 `Tree` to their
   v2 `union_value` spelling and back.
2. Supply a `Tree` 10,000 levels deep; admit, convert and compare it with
   itself under default run limits.
3. Admit it with the value-occurrence limit one below its occurrence
   count.
4. Retain QSL-503's unchanged full 10,000-level supplied Tree fixture and
   its source declarations, with 29,999 semantic occurrences. Do not
   replace its leaf/member/child shape with a newly invented Tree.
   Use public supplied-value APIs, with no shrunken or private substitute.
   Admit at occurrence bounds 29,998 and 29,999 with other bounds permitting
   progress.
5. Supply multiple arguments. Cancel the original handle before admission
   and during a later argument. Exercise a wrong-kind input and an original
   fallible allocation failure. Verify that previously admitted nested values
   retain the FSV membership boundary.

Tag each test `#[trace("TC-830", "<AC id>")]`.

## Expected Results

The round trips retain the original values, including the deep Tree. The
one-short occurrence bound names the original value setting and needed
count. Cancellation and physical allocation failure preserve their typed
causes. A wrong-kind argument refuses before evaluation.
