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
that resolves to nothing that is read as a property. Also catches a repeated
induction name admitted into the package and a source-unit-local lookup that
rejects names declared in another unit of the same package.

## Test Procedure

Parse, build and check one or more units per row.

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
| 10 | Two well-formed `induction I` declarations in one package | `conflicting_declaration`/`duplicate-declaration` at the second `I` |
| 11 | `step S(a: Text[0, 8; nfc], b: Integer)` for property `P(x: Integer)` | `malformed-declaration`, step shape at `S` |
| 12 | `P`, `B`, `S` and `O` in unit A; induction declaration in unit B | admitted; names resolve package-wide |
| 13 | Valid inductions `I` and `J` of `P` in one unit, then in separate units | `conflicting_declaration`/`duplicate-declaration` at `J`, naming `I` and `J` |
| 14 | An induction missing its step followed by a valid induction of the same property | Only the missing step is refused |

## Expected Results

Rows 1 and 12 are admitted and the checked graph holds one induction. Rows 2
through 11 and 13 through 14 retain the refusals each row names.
