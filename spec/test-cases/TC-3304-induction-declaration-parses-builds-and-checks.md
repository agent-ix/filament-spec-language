---
id: TC-3304
title: "An induction declaration parses, builds its form and is admitted or refused at S3"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-1064
    type: verifies
---
# TC-3304: An induction declaration parses, builds its form and is admitted or refused at S3

## Description

Verify FR-1064: the `induction` declaration parses at S1, builds its form at
S2 and is admitted or refused at S3 with a typed cause for each malformed part.

Catches a missing `base`, `step` or `order` that admits, a repeated member that
admits, an `order` with a non-integer result that admits, a member whose
parameter list does not match the property's domain that admits, and a name
that resolves to nothing that is read as a property.

## Test Procedure

Parse, build and check one unit per row.

| # | Input | Expected |
| --- | --- | --- |
| 1 | A well-formed declaration over predicates `P(x: Integer)`, `B(x: Integer)`, `S(a: Integer, b: Integer)` and function `O(x: Integer): Integer` | one `InductionDeclaration`; one form; admitted |
| 2 | The same without `base` | `malformed-declaration`, missing member `base` |
| 3 | The same without `step`, then without `order` | `malformed-declaration`, missing member `step`, then `order` |
| 4 | Two `base` members | `malformed-declaration` at the second |
| 5 | `base Unknown;` | `missing_declaration`/`missing-name` |
| 6 | `base O;` where `O` is a function | `malformed-declaration`, not a predicate |
| 7 | `order B;` where `B` is a predicate | `malformed-declaration`, not well-founded |
| 8 | `step B;` (one parameter) | `malformed-declaration`, step shape |
| 9 | `induction I of P { base B step S; }` | `invalid_syntax` at `step` |

## Expected Results

Row 1 is admitted and the checked graph holds the induction. Each other row is
refused with the code, cause and member the row names.
