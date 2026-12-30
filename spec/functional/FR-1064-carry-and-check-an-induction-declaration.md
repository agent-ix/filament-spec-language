---
id: FR-1064
title: "Carry and check an induction declaration: base, step and order"
type: FR
relationships:
  - target: ix://agent-ix/filament-specification/FR-347
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-091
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
order the step decreases under. FSpec FR-347 defines the proof obligation but
does not prescribe its concrete source syntax. FSL therefore owns a native
`induction` declaration that names the property and its three parts. Names
resolve in the package namespace, consistently with FR-480; they need not be
declared in the same source unit.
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
| Write the well-founded order | FSpec FR-218-AC-43 well-founded orders | `order O;` names an integer-valued rank; the backend establishes well-foundedness over values reachable in the proof obligation |
| Parse and build the form | FR-382 builds the neighbouring `terminal` form | FR-1064-AC-1, FR-1064-AC-2 |
| Refuse a missing or malformed part | FR-529 refuses a guarantee's unresolved names | FR-1064-AC-3 to FR-1064-AC-8 |
| Prove or refute | FSpec FR-347 | out of scope here (backend) |

## Use case

An author proves a property of the integers by counting up from zero. The
author writes the property as a predicate, the base case as the predicate
that holds of the minimal element, the step as the predicate relating a value
to the value built from it, and the order as a function returning an integer:

```
predicate Holds(x: Integer): Boolean { true }
predicate IsBase(x: Integer): Boolean { x = 0 }
predicate Extends(a: Integer, b: Integer): Boolean { b = a + 1 }
function Measure(x: Integer): Integer pure { x }

induction I of Holds {
    base IsBase;
    step Extends;
    order Measure;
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
  base predicate, the step predicate and the order function; or a typed
  refusal. A missing member is located at the declaration name, a duplicate
  member at its second occurrence, and a bad or unresolved reference at the
  referenced name. Refusals use `invalid_model_binding`/`malformed-declaration`
  or, when a name resolves to nothing, `missing_declaration`/`missing-name`.

## Behavior

Let `T` be the type of the property predicate's one parameter.

- The property SHALL name a `predicate` with exactly one parameter.
- The declaration SHALL carry exactly one `base`, one `step` and one `order`
  member, in any order.
- An induction name SHALL be unique in its package. S3 SHALL refuse a repeated
  induction name as `conflicting_declaration`/`duplicate-declaration` at the
  repeated name.
- `base` SHALL name a `predicate` with one parameter of type `T`. It selects
  the minimal elements of `T`: the property is obliged at each element it
  holds of.
- `step` SHALL name a `predicate` with two parameters, both of type `T`. It
  holds of a pair `(smaller, next)` when `next` is built from `smaller`: the
  property is obliged at `next` from the property at `smaller`.
- `order` SHALL name a function with one parameter of type `T` whose result is
  an integer type used as the rank for comparing the step's `next` and
  `smaller`. S3 checks only the result type. Before returning `proved`, the
  backend SHALL establish that the rank is well-founded over values reachable
  in the proof obligation; an integer result type alone is insufficient
  (FR-171).
- S3 SHALL refuse a name that resolves to no function, a name where the
  declaration needs a predicate and it resolves to a function that is not
  one, a function where the declaration needs one whose result is not an
  integer type, and a parameter list that does not have the arity and types
  above.
- S3 SHALL NOT discharge the obligation, enumerate the domain or classify the
  domain as unbounded or recursive. The authored rank carries the order
  choice; the backend remains responsible for establishing well-foundedness
  before returning `proved` (FSpec FR-347 Inputs; FR-171).
- Across the package, at most one admitted induction SHALL target each
  resolved property node. S3 SHALL check name conflicts and member validity
  before checking this constraint. An invalid declaration reserves no property.

### Mathematical integer solver projection

For an opted-in induction provider, the checked projection SHALL read the
exact property, base, step and rank, with their declared parameters in order,
from either the checked source or the admitted package. It SHALL admit the
mathematical `Integer` domain and total Boolean and linear integer expressions
over the declared parameter nodes. The two-parameter step SHALL include a
top-level equality conjunct `y = x + k` for an exact integer literal `k`
where `x` is the predecessor and `y` is the next value. The projection
SHALL name an unsupported domain, expression, or predecessor shape before
emitting queries for the item. This projection does not restrict admission
of other induction declarations.

Let `P`, `B`, `S` and `R` denote the selected property, base, step and
rank. The Base proof query SHALL search for any of
`B(y) and not P(y)`, `not B(y) and not S(y-k,y)`, and `R(y)<0`. The
Step proof query SHALL search for either
`S(x,y) and P(x) and not P(y)` or `S(x,y) and R(x)>=R(y)`. Coverage
substitutes the unique predecessor into the whole step, retaining every
guard. Canonical integer normalization and guarded case distribution SHALL
preserve each condition. A proof requires independent refutation of both
exact queries.

A satisfiable grouped query may expose an order or coverage failure without
a property violation. Under the same caller bounds, the provider may search
once for a base witness with `B(y) and not P(y)` and once for a step witness
with `S(x,y) and R(x)<R(y) and P(x) and not P(y)`. These searches can
supply assignments to native replay. They do not supply parts of the proof.
An order or coverage failure alone settles inconclusive.

### Exact finite induction qualification

An exact-domain qualification invocation SHALL carry the original selected
Rational or exact-rounding Decimal type, property occurrence, and the four
checked authored roles. It SHALL use the existing Base, Step, BaseWitness
and StepWitness association. Ordinary provider and persisted certificate
entry points SHALL keep refusing the unqualified exact fragment.

The candidate SHALL encode an injective QF_LIA coordinate for each exact
value. For Rational the denominator is the positive least common multiple
of every declared denominator in the admitted parameter and result domains
and every retained literal denominator. For Decimal it is ten raised to
the largest admitted declared maximum scale or normalized literal scale.
Each projected arithmetic result SHALL be checked against its original
checked result domain. Emit full-domain alternatives in ascending
numerator and denominator order for Rational, keeping reduced pairs, and
ascending scale and coefficient order for Decimal, keeping the canonical
normalized representation lifted to the declared minimum scale. Candidate
limits SHALL refuse the whole projection when the complete domain does
not fit. Witness coordinates SHALL map back to original typed domain
members before native replay.

The Base query SHALL check demanded definedness, base property, predecessor
coverage and rank floor over the original domain. Test membership of the
substituted predecessor before reading the step's guards. The Step query
SHALL constrain both arguments to that domain. It SHALL read the next
property only after a true step and a true predecessor property, and read
the integer ranks only on a true step. A role's reached undefinedness
prevents proof. Admit only an outer conditional rank tree with
conditional-free Boolean guards and integer leaves. Refuse a nested
conditional inside a guard or an arithmetic leaf of the order role before
solver dispatch. Distribute each admitted conditional rank into guarded
comparison branches in declaration operand order, with the true branch
before the false branch. Apply this to rank floor, Step descent and StepWitness
descent without changing when the ranks are demanded. This leaves no
conditional rank expression inside an arithmetic comparison.
A dedicated witness SHALL retain only the defined original
property-violation case and require native replay. Missing coverage and a
failed rank alone remain inconclusive.

Qualification SHALL compare the exact query outcomes with independent
evaluation of the original native roles over the complete domain and its
Cartesian square. Coverage in the native oracle SHALL search the complete
predecessor domain. A narrowed query that omits a known failing pair SHALL
disagree with that oracle and withhold qualification. The independently
reconstructed Base and Step bytes SHALL match the candidate's original
queried bytes, and each Alethe refutation SHALL pass the checked FR-314
rules before the exact route can settle a certified proof.
The independent exact checker SHALL read the roles using the original
authenticated identity and equality rows joined to the emitted package.
It SHALL refuse absent or replaced rows needed by a role's projection.
The ordinary persisted path remains gated until it can retain and recover
those original rows with the authored obligation.

Before guarded comparison distribution, the cvc5 1.4.2 Rational
conditional-rank fixture agreed with the complete native oracle on both
query statuses. Its Step proof was rejected at command 46, `la_generic`,
with coefficients `(-1 1 1 1 -1 1/1)`. The command used integer-valued
conditional rank expressions. The integer-strengthening check admits
integer-sorted constants as atoms and does not establish integer sorting
for those conditional atoms. That proof does not qualify the exact route.

Decimal qualification with the canonical representatives establishes
parity for those inputs. Authored coefficients with extra zero padding can
have different native scale-expansion charges despite equal coordinates.
Production admission of such inputs remains gated unless their original
representations and typed resource stops are covered by qualification.

### Parameterized transition-system induction

For a selected FSpec FR-347 transition-system proof, the proof planner SHALL
admit a distinct checked selection binding the original subject, universal
positive finite population, named strengthening invariant and target safety
claim. It SHALL derive the initial obligation, one preservation obligation
per original action schema, an identity stutter obligation and the target
implication. Preserve action occurrence, binding and evaluation order, the
whole guard, simultaneous writes and every frame condition. Establish
definedness wherever initialization, guards, selected effects or the
strengthening and target predicates demand evaluation.

The checker SHALL reconstruct the obligations from that selection. It SHALL
validate each action's directed acyclic derivation through its checked root,
and validate the separate initialization, stutter and implication roots.
Certification requires acceptance of all roots under the universally bound
scope. Failure of an obligation withholds certification. A concrete
refutation requires a separately established source behaviour.

FR-620 and FR-621 carry the checked selection and scope through their
versioned request and result contracts. The checked selection distinguishes
the universal positive finite population from a fixed population. Preserve
that distinction at admission and in the result. A fixed-population result
reader SHALL refuse a universal scope.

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
| FR-1064-AC-9 | Two induction declarations in one package with the same name refuse `conflicting_declaration`/`duplicate-declaration` at the repeated name. | Test (TC-3304) |
| FR-1064-AC-10 | Public compile retains every admitted induction as the typed `relation`/`induction` node of FSpec FR-322-AC-667, with its declared name, declaration source region and the exact property/base/step/order references admitted by AC-3. The public package reader exposes all four references unchanged. A missing or malformed induction member still refuses under AC-4 to AC-8 before emission; emission does not turn the declaration into a proved result. | Test (TC-3304) |
| FR-1064-AC-11 | Two differently named, otherwise valid inductions targeting the same property node in one or more units refuse `conflicting_declaration`/`duplicate-declaration` at the later induction name and identify both inductions. A malformed declaration retains its own refusal and does not reserve the property. | Test |
| FR-1064-AC-12 | The checked source and admitted package reconstruct the same canonical Base and Step queries for the selected integer induction, including all guards, predecessor coverage and nonnegative strict rank. An unsupported domain, expression or missing affine predecessor is named before solver dispatch. | Test |
| FR-1064-AC-13 | A dedicated search can recover a replayable strictly descending step witness when a grouped result supplies only a nondecreasing edge. Native replay rejects substituted assignments and nondecreasing edges, and a coverage or rank failure alone does not refute the property. | Test |
| FR-1064-AC-14 | Rational and exact Decimal qualification candidates reconstruct both proof queries from the admitted package, decode exact checked coordinates, and agree with native execution over the complete bounded domain. One fewer allowed native pair refuses the oracle. Removing the known rank-failing pair can change satisfiability but leaves the native failure. A holding case verifies only with both independently checked proof parts. Altering a carried query refuses it, and the ordinary provider rejects the unqualified family. | Test |
| FR-1064-AC-15 | The original mutex selection discharges initial, action, stutter and implication roots over every positive finite population. Replacing the `Enter` frame, dropping its root or its demanded definedness proof, substituting the source selection, or substituting fixed population scope refuses certification. | Test |

## Dependencies


- FSpec FR-347 states the obligation this form carries; FSpec FR-144 and
  FR-143 name the domains it may range over.
- FR-091 (`predicate` and `function` declarations) and FSpec FR-218-AC-43
  supply the member contracts; FR-382 and FR-529 supply S2 and S3 precedents.
- FSpec FR-347 specifies the induction obligation without prescribing syntax
  or adding a production to the shared grammar. This FSL-owned contextual
  `induction` form is the native carrier for that obligation and is recorded
  in the FSL-only parser allow-list for V1-EXPR-028 (FR-600).
