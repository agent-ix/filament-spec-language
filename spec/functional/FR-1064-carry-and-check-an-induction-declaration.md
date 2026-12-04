---
id: FR-1064
title: "Carry and check an induction declaration: base, step and order"
type: FR
relationships:
  - target: ix://agent-ix/filament-specification/FR-347
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-091
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-146
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-218
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-382
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-529
    type: depends_on
---
# FR-1064: Carry and check an induction declaration: base, step and order

## Description

FSpec FR-347 admits an inductive proof over an unbounded or recursive domain
from an authored base case, an authored inductive step and the well-founded
order the step decreases under. FSpec's shared grammar states no source form
for them. This requirement owns that FSL form: an `induction` declaration that
names the property and its three parts, each a declaration of the same unit.
S1 parses it, S2 builds its form, and S3 admits or refuses it and keeps the
admitted declaration on the checked graph. It does not discharge the
obligation: proving or refuting is the induction-capable backend's work
(FSpec FR-347-AC-2).

## Coverage

| Intent | Existing requirement | This requirement |
| --- | --- | --- |
| Write the property over a domain | FR-091 `predicate` declarations | `induction N of P` names the property predicate |
| Write the base case | FR-091 `predicate` declarations | `base B;` names a predicate that selects the minimal elements |
| Write the inductive step | FR-091 `predicate` declarations | `step S;` names a predicate over two values of the domain |
| Write the well-founded order | FR-146 `decreases` measures, FR-218-AC-43 well-founded types | `order O;` names a function from the domain to an integer |
| Parse and build the form | FR-382 builds the neighbouring `terminal` form | FR-1064-AC-1, FR-1064-AC-2 |
| Refuse a missing or malformed part | FR-529 refuses a guarantee's unresolved names | FR-1064-AC-3 to FR-1064-AC-8 |
| Prove or refute | FSpec FR-347 | out of scope here (backend) |

## Use case

An author proves that a recursive `List` sums to a non-negative number. The
author writes the property as a predicate over a list, the base case as the
predicate that holds of the empty list, the step as the predicate relating a
list to the list that extends it, and the order as a function returning the
list's length:

```
predicate NonNegative(xs: List): Boolean { sum(xs) >= 0 }
predicate IsEmpty(xs: List): Boolean { xs.next = absent }
predicate Extends(smaller: List, next: List): Boolean { next.next = present(smaller) }
function Length(xs: List): Integer pure { size(xs) }

induction SumNonNegative of NonNegative {
    base IsEmpty;
    step Extends;
    order Length;
}
```

## Inputs

An `induction` declaration:

```
induction-decl   = 'induction', ident, 'of', ident, '{', { induction-member }, '}' ;
induction-member = 'base', ident, ';' | 'step', ident, ';' | 'order', ident, ';' ;
```

`induction`, `base`, `step` and `order` are contextual words spelled only in
these positions. The grammar admits each member any number of times so that S3
refuses a missing or repeated member by name, at its own span.

## Outputs

- S1: one `InductionDeclaration` node holding one `InductionMember` node per
  member.
- S2: one `InductionDeclarationForm` with the declared name, the property
  name, and each member in source order with its kind, its name and its span,
  spelled and spanned as written.
- S3: one checked induction per admitted declaration, in declaration order,
  holding the declaration's name and the node of the property predicate, the
  base predicate, the step predicate and the order function; or a refusal
  located at the declaration, with catalog code `invalid_model_binding` and
  cause `malformed-declaration`, or `missing_declaration` and `missing-name`
  where a name resolves to nothing.

## Behavior

Let `T` be the type of the property predicate's one parameter.

- The property SHALL name a `predicate` with exactly one parameter.
- The declaration SHALL carry exactly one `base`, one `step` and one `order`
  member, in any order.
- `base` SHALL name a `predicate` with one parameter of type `T`. It selects
  the minimal elements of `T`: the property is obliged at each element it
  holds of.
- `step` SHALL name a `predicate` with two parameters, both of type `T`. It
  holds of a pair `(smaller, next)` when `next` is built from `smaller`: the
  property is obliged at `next` from the property at `smaller`.
- `order` SHALL name a function with one parameter of type `T` whose result is
  an integer type, the well-founded order of FR-218-AC-43: the step's `next`
  is obliged to order strictly above `smaller`.
- S3 SHALL refuse a name that resolves to no function, a name where the
  declaration needs a predicate and it resolves to a function that is not
  one, a function where the declaration needs one whose result is not an
  integer type, and a parameter list that does not have the arity and types
  above.
- S3 SHALL NOT discharge the obligation, enumerate the domain or classify the
  domain as unbounded or recursive: the authored order is what admits the
  domain (FSpec FR-347 Inputs).
- Package emission of the checked induction is not part of this requirement.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-1064-AC-1 | `induction I of P { base B; step S; order O; }` parses as one `InductionDeclaration` holding three `InductionMember` nodes; a member word outside the declaration, and a declaration with a member that has no name or no `;`, refuse `invalid_syntax` at the first token the grammar does not admit. | Test (TC-3304) |
| FR-1064-AC-2 | S2 builds one `InductionDeclarationForm` per declaration with the written name, property name and each member in source order with its kind and the span of its name; a member omitted from the source is absent from the form, never filled in. | Test (TC-3304) |
| FR-1064-AC-3 | A declaration whose predicate and functions have the shapes under Behavior is admitted and the checked graph holds one checked induction naming the property, base, step and order nodes. | Test (TC-3304) |
| FR-1064-AC-4 | A declaration with no `base` member refuses `invalid_model_binding`/`malformed-declaration`, naming the missing member `base` at the declaration; the same for `step` and for `order`. | Test (TC-3304) |
| FR-1064-AC-5 | A declaration with two members of one kind refuses `invalid_model_binding`/`malformed-declaration` at the second member's span, naming the kind. | Test (TC-3304) |
| FR-1064-AC-6 | A property, base, step or order name that resolves to no function refuses `missing_declaration`/`missing-name` at that name; a base, step or property name that resolves to a function that is not a `predicate` refuses `invalid_model_binding`/`malformed-declaration` at that name. | Test (TC-3304) |
| FR-1064-AC-7 | An `order` function whose result is not an integer type (a `Boolean` predicate, a text-valued function) refuses `invalid_model_binding`/`malformed-declaration`, naming the order as not well-founded, at the order name. | Test (TC-3304) |
| FR-1064-AC-8 | A property with other than one parameter, a base or order whose parameter list is not one parameter of the property's type, or a step whose parameter list is not two parameters of the property's type, refuses `invalid_model_binding`/`malformed-declaration` naming the member whose shape is wrong, at its name. | Test (TC-3304) |

## Dependencies

- FSpec FR-347 states the obligation this form carries; FSpec FR-144 and
  FR-143 name the domains it may range over.
- FR-091 (`predicate` and `function` declarations), FR-146 (measures) and
  FR-218-AC-43 (the well-founded integer order) supply what the three members
  name.
- FR-382 is the S2 precedent and FR-529 the S3 precedent for a declaration
  that names other declarations of its unit.
- The form is FSL-owned: FSpec's shared grammar has no production for it
  (FR-600 parser-only list).
