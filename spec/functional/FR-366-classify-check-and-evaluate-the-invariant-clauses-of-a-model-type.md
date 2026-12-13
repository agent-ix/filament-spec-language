---
id: FR-366
title: "Classify, check and evaluate the invariant clauses of a model type"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-003
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-056
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-103
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-104
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-106
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-107
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-359
    type: references
  - target: ix://agent-ix/filament-specification/FR-208
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-207
    type: depends_on
  - target: ix://agent-ix/filament-specification/TC-235
    type: references
---
# FR-366: Classify, check and evaluate the invariant clauses of a model type

## Description

A clause a domain package attaches to a type (`TypeDefinition.clauses`) is a
type-level clause. Intake keeps its `language` and `text` (FR-056) and
nothing else. This requirement gives that clause its meaning under FSpec
FR-208 and FR-208-AC-10: the engine SHALL classify every type-level clause as
an invariant, a guard or an unevaluated clause, SHALL parse and check each
invariant of a `filament`-language clause, and SHALL evaluate the invariants of a record
value type or an event type once for every value of the type that an
observation reaches, reporting a false result as a logical violation located
by its FSpec FR-207 runtime value path. FSpec TC-235 M06 run 4, M13 and M14
are the reference rows.

Today a type-level `filament`-language clause is retained and nothing parses, checks or
evaluates it: only the `requires` and `ensures` of an operation are
(FR-103), and a state clause a unit writes about an object type, state machine
or process is (FR-104, FR-107). FR-103's statement that a domain-package
invariant "evaluates nothing" is replaced by this requirement.

## Inputs

- One admitted domain package (FR-056) with its type-level clauses.
- For checking: each invariant's text parsed by the FR-146 expression parser,
  which the spine `compile` driver calls at S1/S2 as it does for an
  operation's kept clauses (FR-103). The assembler consumes parsed
  expressions and parses no text, so the semantics layer takes no dependency
  on the S1 parser.
- For evaluation: an `AdmittedObservations` value for FR-106's `ValueInvariants`
  selection, and a `Meter`.

## Outputs

- A `ClauseRole` for every type-level clause: `Invariant`, `Guard`,
  `Contract` or `Unevaluated`, and for every type its effective invariants.
- A checked package holding the checked invariants, or a refusal.
- `evaluate_value_invariants`: `Result<ValueInvariantEvaluation, CallFailure>`.

## Behavior

### Classification

- Before classification, normalization SHALL admit only `filament`, `ocl`,
  `sysml`, `fretish`, or a namespaced language matching
  `[a-z0-9][a-z0-9.-]*:[A-Za-z0-9][A-Za-z0-9._-]*`, including when the caller
  constructs the domain package directly. An invalid language SHALL refuse
  `invalid_model_binding`/`malformed-declaration` at the clause's `language`,
  retaining its node identity and available origin. This check follows the
  existing owner/container checks within that node and precedes its duplicate-key
  check; it adds no normalization charge or document-wide validation pass.
- A type-level clause SHALL be classified `Unevaluated` when its language is
  not `filament`. It is kept with its text and source identity, never parsed,
  checked or evaluated (FSpec FR-208-AC-4).
- A `filament`-language clause SHALL be classified `Guard` when a transition of a state
  machine names it as its `guard`. A guard is not an invariant, is not
  conjoined to any invariant and is not evaluated by this requirement (FSpec
  FR-208-AC-10).
- A `filament`-language clause that is no guard SHALL be classified `Contract` when an
  operation of its owning type names it in `pre` or `post` (FR-103), and
  `Invariant` otherwise. A `Contract` clause is that operation's `requires` or
  `ensures`: it is checked and evaluated as FR-103 and FR-702 state, is in no
  effective-invariant list, and is not parsed, checked or evaluated as an
  invariant.
- A state machine specializing another keeps an inherited guard as a guard: a
  clause is `Guard` for the machine that declares it and for every
  specialization that inherits the transition naming it. A subtype
  transition whose guard names an ancestor's invariant is refused as FR-208-AC-12
  states.
- The effective invariants of a type SHALL be its own `Invariant` clauses
  followed by those of every ancestor under FR-208's generalization, each
  group ascending by clause key. A clause an ancestor classifies as `Guard` is
  in no descendant's effective invariants.
- The classification SHALL be a function of the admitted package alone: the
  same package gives the same roles in any document order.

### Parse and check

- `SelectedModel` SHALL gain `with_parsed_type_invariants`, taking the
  caller's FR-146 parser as `with_parsed_operation_clauses` does (FR-103), and
  parsing the text of each clause classified `Invariant` or `Guard`. A text the parser
  refuses stops the walk and is refused with the parser's refusal, located at
  `TypeDefinition.clauses[k]` of the owning type, `k` being the clause's
  position among that type's clauses in the package.
- The `ProtocolClause` family SHALL check each parsed invariant as a Boolean
  under FR-104's invariant rules, with `self` bound to the owner: for a record
  value type or an event type, a value of that type whose effective fields
  are readable by `self.f`; for an object type, a state machine or a process,
  as FR-104 binds `self` for a unit invariant on that context. An invariant
  has no operation parameter and no `result` (FR-104-AC-2).
- The checker SHALL type a parsed guard as a Boolean expression with
  `self` bound to the state-machine declaration. It SHALL retain the guard's
  existing transition reference and discard its checked expression when
  assembling runtime invariant records.
- The checker SHALL resolve a model-qualified name in an admitted domain
  invariant through the artifact ID of the namespace that lists its owner
  (FSpec FR-470). The qualifier refers to the admitted domain package.
  An importing unit's model alias or a namespace's display title does not
  supply a self alias. A missing or mismatched self alias refuses with
  `missing_declaration`/`missing-name`.
- If the invariant of a record value type or an event type reads an object
  (an attribute through a `reference`, a relationship, a population or a
  lookup), then the checker SHALL refuse `unsupported_construct`/`expression-form`
  at `TypeDefinition.clauses[k]`, since such a value is evaluated with no
  object universe.
- The object-read check SHALL follow the invariant's calls transitively over
  the checked call graph of the compiling unit (the functions and named
  predicates the unit declares or imports; a domain package declares none):
  a read of an object in the body of any function or named predicate the
  invariant reaches through one or more calls counts as a read of the
  invariant, and SHALL refuse the same code and cause at the same
  `TypeDefinition.clauses[k]`. Each function SHALL be visited once.
- A function or named predicate that receives a reference or an optional reference and does not
  read through it (it tests `present`, compares identities or passes it to a
  callee that does not read through it) SHALL NOT make the invariant read an
  object.
- If an invariant reads `pre(e)`, then the checker SHALL refuse
  `wrong_snapshot`/`forbidden-pre-read`, naming the clause's declaration key and located at `TypeDefinition.clauses[k]`. No checked
  package is produced.
- If an invariant's root is not Boolean, then the checker SHALL refuse
  `ill_typed`/`non-boolean-root` at `TypeDefinition.clauses[k]`.
- A checked invariant SHALL be typed under the typer's profile-independent
  defaults, as a kept operation clause is (FR-103): no unit profile selection
  applies to it. Equality of two operands of a native `String`, `UUID` or
  `Timestamp` type is admitted as FR-056 states (FR-056-AC-35).
- A checked invariant adds no declaration, claim or requirement record.

### Evaluation per reachable value

A type-level invariant is selected by its owning type and its clause key: an
invariant is identified by the declaration key of its clause
(`ix://.../Money/NonNegative`), which names its owner. The entry point is
`evaluate_value_invariants`, over the `AdmittedObservations` of FR-106's
`ValueInvariants` selection, which names no clause: it admits one current
observation and, optionally, one invocation. `evaluate_clause` and
`evaluate_clause_set` (FR-107) evaluate unit state clauses only; they resolve a
unit clause's name and refuse every other name `UnknownClause`, so a type-level
invariant is never evaluated through them.

The *values* an evaluation ranges over are these:

- For a record value type: every value of the type that is *reachable*, that is the value of a field of an object of the observation,
  the value of a parameter or the result of the selected invocation, or a value
  contained in a reachable value (an element of a collection, the contained
  value of a present optional, a field of a reachable record value). A
  `reference` field is not followed: the referenced object's own fields are
  values of that object, reached once as a member of its population.
- For an event type: every value of the type that is reachable in the same way
  through the parameters and the result of the selected invocation, or
  contained in a reachable value. Intake refuses an event type as the declared
  type of a field and of an operation parameter, so no admitted observation
  holds an event value until that is lifted (FR-366-AC-7).
- For an object type or a process: every object of the observation whose type
  conforms to the type, with `self` the object's reference.
- For a state machine: the one machine the selected invocation's `context`
  names, and only it. Its values are its one context in the `pre` snapshot and
  its one in the `post` snapshot of the invocation, each a separate value
  (FSpec FR-208-AC-10), with `self` the context; the invariants evaluated for
  each are the effective invariants of that machine, its own and those it
  inherits from its supertypes. A machine the invocation does not name has no
  value, whatever invariants it has or inherits, and no context is required of
  it. An observation with no invocation has no context value. A snapshot that
  holds no context entry for the invoked machine is refused
  `invalid_model_binding`/`wrong-context`, and one that holds two,
  `invalid_runtime_input`/`duplicate-member`, at admission (FR-106 check 9's
  context rule applied to the invoked machine).

Evaluation rules:

- The evaluator SHALL evaluate each effective invariant of the value's
  most-specific type once for every value, with `self` bound to that value and
  no object universe for a record or event value. A value reached at two
  locations is evaluated at each. The result for a value depends only on that
  value.
- A result SHALL be the FR-107 `Evaluation` of the invariant. A linked
  invariant evaluates to `Completed(true)` or `Completed(false)` and, as
  FR-107 states for a clause checked in `CheckMode::Linked`, to no `Undefined`
  or `Refused`, so a result never reaches `Undecided`. A false result is a
  logical violation, a Boolean `false` with no diagnostic code or cause, never
  a refusal.
- Each result SHALL carry the FSpec FR-207 runtime value path of its value:
  - a record or event value under an object: the root observation is the
    selected current observation and the subject the declared object identity
    of the object (FSpec FR-204); the steps are `member` for the field, then
    `option_value` for a present optional, `index` for a collection element and
    `field` for a field of a record value;
  - an object or a run: the subject is its declared object identity and the
    steps are empty, in the current observation;
  - a state machine's context: the subject is the invocation's receiver
    binding, rooted at the `pre` or `post` snapshot of the invocation, with no
    steps;
  - a value of a parameter of the invocation: the root observation is the
    invocation's `pre` observation, the subject the invocation binding of the
    parameter and the steps start empty; a value of the result: the root
    observation is the invocation's `post` observation and the subject the
    result binding.
- The elements of a multiplicity field are located by their position in the stored order (`index 0`, `index 1`), and the results SHALL be ordered by the FR-207 key order of their paths (the
  observation key first, as FSpec FR-207 compares it), then by clause key.
  Values are evaluated in that order, whatever order the observation lists
  its objects or the invocation its parameters.
- `outcome` SHALL be `False` when any result is `Completed(false)`, `True` when
  every result is `Completed(true)` and for an empty result list, and
  `Incomplete` when a charge is denied, the evaluation stopping at the result
  whose evaluation was denied, which is not reported. A denied charge is
  `resource_exhausted`/`insufficient-next-charge`.
- The evaluation SHALL use the one `Meter` the caller gives it for all of its
  values, so a budget is shared across them. This differs from
  `evaluate_clause_set`, which builds a fresh meter from `ScalarLimits` for
  each clause (FR-107); the difference is deliberate, because the values of one
  observation are one evaluation, not independent clauses. No charge is made
  for visiting a value or reading a field of a record (FR-107 charges
  `model.navigate` and `model.deref` for object-field reads only); the charges
  are the ones the invariant's body makes. A comparison `a >= b` over two
  integers charges `ordering.operands`, `ordering.arithmetic` and
  `ordering.result-retain`, in that order, as `filament-exact` states.
- A type none of whose values the observation reaches has no result. A
  well-formed invariant of such a type is checked and reports nothing.
- A `Guard`, a `Contract` and an `Unevaluated` clause have no result.
- The evaluation SHALL be deterministic: the same package, observations and
  meter budget give the same results and the same charge log.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-366-AC-1 | Over K2 plus the `filament`-language clause `Extra` (`self.placed or not self.placed`) on `OrderLifecycle`, which no transition names: `Extra` is `Invariant`, `NotYetPlaced` is `Guard` of transition `[0]` and in no effective-invariant list, and the effective invariants of `OrderLifecycle` are `[Extra]`. Over K2 plus `ExpressLifecycle` (TC-235 M19 run 1) and `Extra`: `NotYetPlaced` is `Guard` for `ExpressLifecycle` and its effective invariants are `[Extra]`. Over K2 with `Money/NonNegative` in `filament` plus `TaxedMoney` (TC-235 M17 run 1): `NonNegative` is `Invariant`, and the effective invariants of `Money` and of `TaxedMoney` are each `[NonNegative]`. Over K2 with `Money/NonNegative` in `ocl`: it is `Unevaluated` and in no effective-invariant list. The classification is equal when the package's clause records are reordered. | Test (TC-1050) |
| FR-366-AC-2 | `Money/NonNegative` as `self.amount_minor >= 0` checks; with `pre(self.amount_minor) >= 0` the compile refuses `wrong_snapshot`/`forbidden-pre-read` naming `ix://test/orders/Money/NonNegative` at `TypeDefinition.clauses[0]` and produces no checked package; `OrderPlaced/Occurred` as `self.occurred_at = self.occurred_at` checks, and as `pre(self.order_id) = self.order_id` refuses the same, naming `ix://test/orders/OrderPlaced/Occurred` at `TypeDefinition.clauses[0]`. | Test (TC-1050) |
| FR-366-AC-3 | `NonNegative` as `self.amount_minor` refuses `ill_typed`/`non-boolean-root` at `TypeDefinition.clauses[0]`; as `self.amount_minor >=` the parser's refusal is returned at `TypeDefinition.clauses[0]`; a clause in `ocl` is not parsed whatever its text. An invariant of a record value type that reads an object (`value(self.buddy).total.amount_minor >= 0` through a `Reference<Order>` field) refuses `unsupported_construct`/`expression-form` at `TypeDefinition.clauses[0]`. An invariant in a second position of a type with two clauses is located at `TypeDefinition.clauses[1]`. | Test (TC-1050) |
| FR-366-AC-4 | TC-235 M13 run 1: with `Money/NonNegative` (`self.amount_minor >= 0`) and `Order` given `quoted: Money`, an ordered `history: Money {0, 3}`, optional `discount: Money` and operation `requote(amount: Money)`, `evaluate_value_invariants` over current observation `s1` (`o1` with `total` 5, `quoted` -5, `history` [1, -2], `discount` present -1) and invocation `i1` of `requote` whose `pre` snapshot is `s2`, with `amount` -7, reports six results of `NonNegative`, in this order (observation `s1` orders before `s2`; within `s1` the steps order by member name bytes, then index): `Completed(false)`, a Boolean with no code or cause, at `(s1, object o1)` `[member discount, option_value]`; `Completed(true)` at `[member history, index 0]`; `Completed(false)` at `[member history, index 1]`; `Completed(false)` at `[member quoted]`; `Completed(true)` at `[member total]`; and `Completed(false)` at `(s2, invocation i1 parameter amount)` with no steps. The outcome is `False`. | Test (TC-1051) |
| FR-366-AC-5 | In AC-4 listing `o1`'s fields or `i1`'s parameters in another order gives equal results in the same order; the result for a value is equal when the rest of the observation changes; two evaluations give equal results and charge logs. | Test (TC-1051) |
| FR-366-AC-6 | TC-235 M14 run 1: `OrderPlaced/Occurred` (`self.occurred_at = self.occurred_at`) is checked as an invariant over every `OrderPlaced` value, and over an observation holding one `Order` object and no `OrderPlaced` value `evaluate_value_invariants` has no result for `Occurred` and outcome `True`. | Test (TC-1051) |
| FR-366-AC-7 | A `TaxedMoney` value at the `Money` slot `quoted` is evaluated against `TaxedMoney`'s effective invariants; a `Money` record nested in a record `Pair { first: Money; second: Money }` field `pair` of an object is located by `[member pair, field first]` and `[member pair, field second]`, each evaluated; an event value bound to a parameter is evaluated at the parameter binding with no steps (intake refuses an event type as the declared type of an operation parameter and of a field, so no admitted observation holds an event value; that half is carried to QSL-793 and FR-106, and TC-1051 step 6 supplies the value on the admitted observations); a `Reference<Order>` field `buddy` is not followed: the referenced object's `Money` fields are reached once, at the referenced object's own declared identity, and not again under `buddy`. | Test (TC-1051) |
| FR-366-AC-8 | With a meter that denies the fourth charge, the evaluation of AC-4 returns the one result for `discount` (its three charges: `ordering.operands`, `ordering.arithmetic`, `ordering.result-retain`) and `Incomplete` with `resource_exhausted`/`insufficient-next-charge`: the fourth charge is the `ordering.operands` of the value at `[member history, index 0]`, whose evaluation is not reported, and no later value has a result. A meter that denies the third charge returns no result and `Incomplete`. A `Guard` and an `Unevaluated` clause have no result. | Test (TC-1051) |
| FR-366-AC-9 | An object-type or process invariant over the object `r2` of an observation `s1` holding the runs `r1` `{attempts: 0}` and `r2` `{attempts: -1}` (TC-235 M16 run 1, the clause `NonNegativeAttempts` as a type-level invariant `self.attempts >= 0` of the process `Fulfilment`) has two results, `Completed(true)` at `(s1, object r1)` and `Completed(false)` at `(s1, object r2)`, each with no steps, and outcome `False`; the state-machine invariant `Extra` of `OrderLifecycle` over TC-1045's `Orders` fixture and its invocation `i1` of `place` (`flags` `{placed: true}`) with the `pre` context `{placed: false, cancelled: false}` and the `post` context `{placed: true, cancelled: true}` has two results, one at `(pre snapshot of i1, invocation i1 binding receiver)` and one at `(post snapshot of i1, invocation i1 binding receiver)`, each `Completed(true)` with no steps, and the snapshots, which hold no `ExpressLifecycle` context, admit though `ExpressLifecycle` specializes `OrderLifecycle` and so inherits `Extra`; a `pre` snapshot with no `OrderLifecycle` context refuses `invalid_model_binding`/`wrong-context`; `evaluate_clause` named `NonNegativeAttempts`, over a unit that declares no state clause of that name, returns `UnknownClause`. | Test (TC-1051) |
| FR-366-AC-10 | Over step 9's `Pair`, compiled in a unit whose header profile selects `filament.model.complete/v1` and that declares the `pure` functions below: with `total_of(b: Reference<Order>): Integer` whose body is `b.total.amount_minor`, `Peer` as `present(self.buddy) implies total_of(value(self.buddy)) >= 0` refuses `unsupported_construct`/`expression-form` naming `ix://test/orders/Pair/Peer` at `TypeDefinition.clauses[0]`; with `checked(b: Reference<Order>): Boolean` whose body is `total_of(b) >= 0` and `Peer` as `present(self.buddy) implies checked(value(self.buddy))`, the same refusal at the same locus. Each of these compiles: with `linked(b: Option<Reference<Order>>): Boolean` whose body is `present(b)`, `Peer` as `linked(self.buddy) or not linked(self.buddy)`; with `same(a: Reference<Order>, b: Reference<Order>): Boolean` whose body is `a = b`, `Peer` as `present(self.buddy) implies same(value(self.buddy), value(self.buddy))` (identity comparison is not a read); with `wrap(b: Option<Reference<Order>>): Boolean` whose body is `linked(b)`, `Peer` as `wrap(self.buddy) or not wrap(self.buddy)` (pass-through to a non-reading callee). In the same `filament.model.complete/v1` unit, whose `requires` closure admits named predicates (FR-110-AC-8), the same read declared as a named predicate `positive(b: Reference<Order>)` with body `b.total.amount_minor >= 0`, called as `present(self.buddy) implies positive(value(self.buddy))`, refuses the same. | Test (TC-1050) |
| FR-366-AC-11 | Over K2 plus the `filament`-language clauses `CanPlace` (`not self.placed`) and `NowPlaced` (`self.placed and not pre(self.placed)`) on `OrderLifecycle`, named by `place` in `pre` and `post`: each is `Contract`, neither is in an effective-invariant list, `NotYetPlaced` stays `Guard`, and the package compiles although `NowPlaced` reads `pre`. | Test (TC-1050) |
| FR-366-AC-12 | Public normalization of a caller-constructed package refuses each of `quire`, `fsl`, `Filament`, `QUIRE`, empty, `unknown`, `acme:`, `:tla` and `acme:tla:extra` as a clause language, both alone and mixed with a valid `filament` clause, with `invalid_model_binding`/`malformed-declaration` at that clause's `language`, preserving its identity and available origin. Existing owner/container refusals precede this refusal and duplicate-key refusals follow it; all declaration-record charges precede refusal. `filament` remains an invariant when no guard or contract names it, while `ocl`, `sysml`, `fretish`, `acme:tla` and `ix:native` remain unevaluated with their text unchanged. | Test |
| FR-366-AC-13 | A domain invariant using the owner namespace's artifact ID to name an enumeration case binds the same case under importing aliases `Shop` and `External`. A clause using an importer alias, a namespace display title or a namespace that does not list the owner refuses with `missing_declaration`/`missing-name`, naming the written qualifier and retaining the original clause key. FR-355 verifies its location in the authored fence. | Test |
| FR-366-AC-14 | A state-machine guard using its owner namespace to name an enumeration case checks under importing aliases `Shop` and `External`. The guard stays on its transition and the checked runtime invariant list contains the machine's invariants. Substituting an import alias for the owner namespace refuses with `missing_declaration`/`missing-name` identifying the authored guard. | Test |

## Dependencies

- FR-056 (intake keeps the clause records), FR-103 (the kept clause path whose
  parser seam this reuses), FR-104 (the invariant rules and receiver
  binding), FR-106 (admission of the current observation and the
  invocation), FR-107 (the `Evaluation`, the clause-set combination and the
  receiver path of an object, state machine or process invariant), FR-056
  (equality on native `String`, `UUID` and `Timestamp`) and FR-359 (a subtype
  value at an ancestor slot).
- FSpec FR-208 and FR-208-AC-10 (invariant meaning), FR-207 (the runtime value
  path), FR-204 (declared object identity) and TC-235 M06, M13, M14.
