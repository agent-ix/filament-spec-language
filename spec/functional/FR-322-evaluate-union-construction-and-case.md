---
id: FR-322
title: "Evaluate union construction and case at S6a"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-032
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-012
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-090
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-096
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-318
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-321
    type: traces_to
  - target: ix://agent-ix/filament-specification/FR-143
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-146
    type: depends_on
---
# FR-322: Evaluate union construction and case at S6a

## Description

When S6a evaluates a checked union construction or `case` node inside the
node machine of the enclosing `Value` function or clause, the evaluator SHALL
construct the union value, or select the arm whose member identity equals
the scrutinee value's active member, bind its payload positionally and
evaluate its body (FSpec FR-146-AC-11). Construction arguments evaluate in
position order; a `case` evaluates only its scrutinee and selected arm
(FSpec FR-143; FR-146-AC-13; ADR-012 §16.4 S6a row).

## Inputs

- A checked construction or `case` node and an admitted environment.

## Outputs

- `Outcome::Completed` with the union value or the selected arm's value; or
  the first stopped operand's outcome; or `Err(InternalFault)` for an S6a
  invariant break.

## Behavior

- The evaluator SHALL reach construction and `case` through one
  `Machine::apply` arm per node kind, each making one call into the
  `SumCase` evaluation module. `SumCase` SHALL have no S6a declaration kind
  of its own.
- Construction SHALL evaluate payload arguments in position order. The first
  argument whose outcome is not `Completed` SHALL become the construction's
  outcome, with no later argument evaluated and no union value
  built (FSpec FR-143 "Construction evaluation order").
- The evaluator SHALL evaluate a `case`'s scrutinee first.
- If the scrutinee's outcome is not `Completed`, then the evaluator SHALL
  return that outcome unchanged as the `case`'s outcome, selecting no arm.
- `case` SHALL select the one arm whose member identity equals the
  scrutinee's active member, bind the payload values to the arm's binders in
  declared position order, and evaluate only that arm's body.
- If a value reaches S6a and matches no arm, then the evaluator SHALL return
  `Err(InternalFault)` naming stage S6a and the invariant (FR-096), never a
  refusal or an undefined outcome: admission (FR-321) and exhaustiveness
  (FR-318) make that an FSL defect.
- Selecting a `case` arm and binding its payload SHALL not evaluate an
  unselected arm body (FSpec FR-146-AC-13).
- Evaluation SHALL handle `case` nesting and union values of any depth with no
  depth limit, subject to the caller's value and live-storage bounds. A
  reached bound SHALL return the owning typed stopped outcome and SHALL NOT
  turn a host stack limit into an outcome.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-322-AC-1 | `area` returns 0, 27 and 6 for `Shape::Empty`, `Shape::Circle(3)` and `Shape::Rect(2, 3)`, taking the `Empty`, `Circle` and `Rect` arms with `r = 3`, and `w = 2`, `h = 3`. A nested `case` in an arm body evaluates its inner arm. FSpec TC-265's cases each give TC-265's outcome. | Test (TC-831) |
| FR-322-AC-2 | Under `CheckMode::Kernel`, with `type Small = Int[0, 3]` and `q` holding `2, 2`: a `case` whose scrutinee is `Shape::Circle(sum<Small>(x in q: x))` returns `Undefined::SumOutOfDomain` and evaluates no arm body, and `Shape::Rect(sum<Small>(x in q: x), f())` returns the same outcome and never calls `f`. An injected scrutinee value whose `VariantId` matches no arm returns `Err(InternalFault)` naming S6a, not a refusal. | Test (TC-831) |
| FR-322-AC-3 | Evaluating `Shape::Rect(2, 3)` and `area(Shape::Rect(2, 3))` returns the same values as the interpreter. A value or storage bound reached during construction or the selected arm returns the owning typed stopped outcome without exposing a partial union or case value. | Test (TC-832) |
| FR-322-AC-4 | The unchanged TC-831 recursive sum over a Tree 10,000 levels deep completes under sufficient value and live-storage bounds without host stack overflow. Direct and replay return the same completed value or typed stopped outcome. | Test (TC-831) |

## Dependencies

- FSpec FR-143 ("Construction evaluation order"), FR-146 ("Case
  exhaustiveness", FR-146-AC-11, FR-146-AC-13).
- FR-090 (family evaluation outcome), FR-096 (`InternalFault`), FR-318,
  FR-321.

## References

- Owning ticket: QSL-383. Design: ADR-012 §16.4 S6a row, §16.6 (S6a).
