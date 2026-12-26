---
id: FR-391
title: "Name a domain-package population in a state clause or a holds atom"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-012
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-084
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-091
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-093
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-094
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-104
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-106
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-107
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-139
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-155
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-380
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-153
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-230
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-883
    type: references
---
# FR-391: Name a domain-package population in a state clause or a holds atom

## Description

`allInstances<T>(p)` and `lookup<T>(p, r)` read an explicit population
binding `p` (FSpec FR-153). A function names one through a
`Population<T>[N]` parameter. A **population position** is the body of a
unit-level state clause (an invariant, a precondition, a postcondition or a
step's clause, FR-102), the predicate of a `terminal when` declaration
(FR-124), which reads `current`, a `holds` atom of a temporal clause, a
`target`, `from` or `to` predicate of a state-graph claim (FR-165), or a
protocol slot that reads model state: a protocol, registration or activation
capture, an event or `send` constraint, and a `finish` constraint (FSpec
FR-464 stage table; FR-883). In a protocol slot the population is bound to
the model state of the protocol state the slot is evaluated in. The invariant
of a record value type or an event type (FR-366) is not a population
position: it keeps FR-366's refusal of a population read, since such a value
is evaluated with no object universe. In a population
position this requirement lets a clause name a population the domain package
declares by the qualified name `M::P`, where `M` is a model alias of the unit
and `P` is a population of `M`'s domain package. The name is the same
`M::member` spelling that `bound` (FR-380) uses for a population.

"FSpec unchanged" holds for syntax only: the complete-V1 `primary` already
derives `qualified-name` without a call, and FR-091 builds it as a `Name`,
so S1 and S2 need no new production. The meaning is FSL's own, and it agrees
with FSpec FR-153: the name selects the population declaration and the
binding is not ambient. Here the binding of `M::P` comes from the admitted
observation (FR-106), and in a checked package the name is the population
reference of FSpec FR-322 ("Population references").

A population is a binding, not a value. The name therefore denotes the
population only where a population is read: as the population operand of
`allInstances` or `lookup`, and as the domain of a quantifier or of a
population form (`count`, `sum`, `exists`, `all`, `only`), in a population
position. It is no operand of any other operator, no `let` initializer and no
result. A function body is not a population position: a function names a
population only through a `Population<T>[N]` parameter, so no population is
ambient in a function.

A protocol slot that bars model state (the activation and trigger guards, the
retry relation, the recovery predicate, a `choice` or `repeat` guard, a
`visible` entry, a `check` condition and a FIFO key) is not a population
position. A population read there keeps FSpec FR-464's refusal,
`ill_typed`/`operator-ineligible` at the read, rather than this
requirement's `missing-name`, because the name resolves and only the slot
bars it.

The data predicate of a timed model's `time invariant when` and `urgent when`
is a population position, read at `current` like a unit-level invariant. It
reads the timed model's state object as `self` (FR-230 "Time invariants and
urgency"), and the one population of such a model is its context population,
so naming it adds no second domain; the alias there is the timed model's
own, and another model alias's population refuses (FR-230). A time invariant's body is not a
population position: it stays a conjunction of upper bounds on clocks of
`self` (FR-230).

Inside a refinement declaration FR-139 governs population names and forms;
in a population position FR-391 does, with the typing and evaluation of the
forms that FR-139 states.

A `holds` atom evaluates at a trace state exactly as a state clause evaluates
at that state: it reads the state's current snapshot, evaluates by the clause
evaluator, and its requirement record and footprint gain the population as a
state clause's do (Requirements). An atom whose population is not marked
`complete` is `Incomplete` for a domain read, as for an operand.

## Use case

A unit declares `pre Room using v on M::Counter::bump { forall(o in
allInstances<M::Counter>(M::counters) : o.v < 2) }`. The precondition then
ranges over every `Counter` the `counters` population holds, which is the
read that FR-155 derives `AnyMembership{counters}` from. The same population
read as a domain, `forall(o in M::counters : o.v < 2)`, means the same.

## Inputs

- A population position holding `allInstances<T>(e)` or `lookup<T>(e, r)`
  whose population operand `e` is a `Name` with two segments, or a quantifier
  or population form whose domain is such a `Name`.
- The unit's model aliases and the populations of each alias's admitted
  domain package (FR-084; FSpec FR-153).

## Outputs

- The name checked as a population of type `Population<U>[N]`, where `U`
  is the population's canonical member type (FR-104, "Requirements") and
  `N` is the maximum FR-380 authors for it, with no bracket when the
  population has none; as a domain it reads as `Set<Reference<U>>[0,N]`.
- The population as a domain of the clause's requirement record, keyed as
  FR-104 keys a population domain.
- Or a located refusal with a catalog code.

## Behavior

### Resolution

- The assembler SHALL resolve a two-segment `Name` in a population position
  as a population when its first segment is a model alias of the unit and its
  second names a population of that alias's domain package.
- If the first segment is a model alias and the second names no population
  of its domain package (a type such as `M::Counter` included), then the
  assembler SHALL refuse `missing_declaration`/`missing-name` at the second
  segment.
- If the first segment names both a model alias and an enum of the unit,
  then the assembler SHALL refuse `ambiguous_declaration`/`ambiguous-name`
  at the name, naming both.
- The assembler SHALL refuse a two-segment `M::P` name in a function body
  or in the type-level invariant of an object type, a state machine or a
  process (FR-366) `missing_declaration`/`missing-name` at the second
  segment, since only a population position resolves one. In a declaration header or an `on`
  target, `M::X` names the type or operation of the alias's domain package.

### Typing

- The checker SHALL type the resolved population as `Population<U>[N]` and
  admit it as the population operand of `allInstances` or `lookup`, and as
  the domain of a quantifier or of `count`, `sum`, `exists`, `all` or `only`,
  where it reads as the set of the population's objects, typed
  `Set<Reference<U>>[0,N]` (unbounded when `P` has no authored maximum).
  Anywhere else in a population position it SHALL refuse
  `ill_typed`/`operator-ineligible` at the name: a population is no value.
- In place of FR-139's universe size `n`, the bound of a `count` over a named
  population is `[0, N]` and of a `sum` with summand bounded by `[lo, hi]` is
  `[min(0, N*lo), max(0, N*hi)]`, for the authored maximum `N` (FR-380); with
  no authored maximum the result is unbounded above (and below, for a sum).
- The checker SHALL admit `seq(i in lo .. hi: e)` in a population position
  with FR-139's typing: it ranges over integers and reads no population, so
  the reason a population form is confined to population positions does not
  restrict it, and a clause body may build a sequence as a refinement row
  does. In a population position `only(` and `seq(` followed by `ident in`
  read as the forms, as they do in a refinement row, and so hide a pure
  function of the same name there.
- The checker SHALL check `T` of `allInstances<T>` and `lookup<T>` as it does
  for a parameter operand (FR-084); the queried type need not be `U`, only
  covered by a member type of the population at evaluation, where an
  uncovered `T` is FR-084's typed incomplete result.
- The result type of `allInstances<T>(M::P)` is `Set<Reference<T>>[0,N]`
  when `P` has an authored maximum `N` (FR-380) and the unbounded
  `Set<Reference<T>>` otherwise, as FR-084 states for a parameter.
- Every read through the name takes the clause's observation (FR-104,
  "Observations of reads"): `current` in an invariant, in a `holds` atom, in the predicate of a
  `terminal when` declaration and in the data predicate of a `time invariant
  when` or an `urgent when` (FR-230),
  `pre` in a precondition, `post` in a postcondition and `pre` inside
  `pre(e)`.
- A state-graph predicate reads `current`, the observation of the graph's
  node. Its claim's requirement record is unchanged (FR-165): the populations
  of the graph are those of the model subject.

### Lowering

- A population as a domain lowers and evaluates as `allInstances<U>(M::P)`
  for the canonical member type `U`: it takes FR-084's coverage and incomplete
  rules, and a population that is not `complete` is `Incomplete` for the
  domain read.
- The operand lowers to a population-reference operand term that carries the
  population's declaration key (package, then node, each as UTF-8 bytes), in
  the slot where FR-093's `AllInstances` and `Lookup` rows take `ref(p)`. A
  named domain population has no binder to reference and the
  `Population<U>[N]` type node is anonymous, keyed by `(U, N)` alone (FR-094),
  so the type node cannot identify the population. `allInstances<Counter>(M::counters)`
  and `allInstances<Counter>(M::archive)` therefore check to different terms.
  Package emission (S4) SHALL emit the term as FSpec FR-322's population
  reference, the `relation`/`population` node keyed by the declaration key
  alone, as operand 0 of the `filament.op.model.all_instances` or
  `filament.op.model.lookup` application, with the authored maximum `N` entering
  through the application's `result_type` and not through the population
  reference. A population read as a domain emits the population reference, the
  `all_instances` application over it and the quantifier or population form
  over that application, as FR-322 "Quantifier domain" states.

### Lowering of population forms

- Lowering SHALL lower every checked population form (`count`, `sum`,
  `exists`, `all`, `only` and `seq`) and every population domain in each
  position where it checks, a refinement row (FR-139) or a population
  position, and SHALL NOT refuse it as a checked form with no S4
  representation. A population form over `M::P` lowers as the same form over
  the `all_instances` application above: `count`, `sum`, `exists` and `all` to
  the FR-093 collection rows `count`, `sum`, `exists` and `forall` with the
  condition as a `filter` of the domain, and `only` to the FR-093 `Query{visit: Only}` row, the catalogued
  `filament.op.collection.only` (FR-998); `seq(i in lo .. hi: e)` lowers to the FR-093 sequence construction over
  the integer range `lo .. hi` with `e` as its element term. A refinement
  row's read of a history field lowers as that history field's read under
  FR-139 and FSpec FR-322. A checked form that lowering cannot place is an
  internal fault (`runtime_invariant`), never `unknown_required_feature`.

### Evaluation

- The `ProtocolClause` evaluator SHALL evaluate `allInstances`, `lookup` and
  a population domain in a state clause (FR-107), in a `holds` atom, in the predicate of a `terminal when` declaration (FR-124) and in the data predicate of a `time invariant when` or an `urgent when` (FR-230, at the discrete state's observation), reading the population named by the operand
  term's declaration key from the snapshot of the clause's observation: the
  `pre` snapshot for `pre` and the `post` snapshot for `post` (a `current`
  invariant reads the current snapshot), and under `pre(e)` the `pre`
  snapshot. The snapshot's population row whose `population` is that key's
  identity is the binding. FR-106 requires it (FR-106, "required
  population"), so a population that is not marked `complete` returns
  `Incomplete` with `incomplete_population`/`incomplete-scope` before
  evaluation, a population with no row in the snapshot returns `Incomplete`
  with `incomplete_population`/`missing-required-artifact` (FR-106 check 7;
  FSpec FR-153-AC-14), and an admitted one is a closed binding in FR-084's sense.
- The protocol evaluator SHALL evaluate the same operations and domains in a
  protocol slot that is a population position, reading the population named
  by the operand term's declaration key from the model state of the protocol
  state the slot is evaluated in (FR-883). That model state's population row
  is the binding, under the same `complete`, missing-row and coverage rules
  as a snapshot's.
- The result, the coverage check of `T` and the `population.visit` charges
  per member are FR-084's and FSpec's `value-accounting.md`, unchanged: the
  coverage check charges nothing, each member visited charges once.

### Requirements

- The named population SHALL be a domain of the clause's requirement record
  (FR-104, "Requirements"; for a `holds` atom, of its temporal clause's record; for a `terminal when` predicate, of the model subject's deadlock-freedom item, FR-124; for a `time invariant when` or `urgent when` predicate, the model subject's population root of FR-120 "Bounds", which the context population already is), keyed as FR-104 keys it. A clause that names its
  context population adds no second domain. A clause that names a different
  population adds that one, so a bound on it (FR-380) makes it a bounded
  domain.
- Naming a population does not select the context population of FR-104; the
  ambiguity rule there still applies to the clause's `on` type.
- The footprint (FR-155) of a clause that names `P` SHALL hold
  `AnyMembership{P}` for that read: the named population, and no other
  population of the same member type. With populations `counters` and
  `archive` of `Counter`, a clause naming `M::counters` reads
  `AnyMembership{counters}` only and a clause naming `M::archive` reads
  `AnyMembership{archive}` only.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-391-AC-1 | Over the `Counter` unit (model alias `M`, `Counter` with `v: Int[0, 2]`, operation `bump()`, population `counters`), `pre Room using v on M::Counter::bump { forall(o in allInstances<M::Counter>(M::counters) : o.v < 2) }` checks as a `Precondition` with the population operand typed `Population<Counter>`, the `allInstances` result `Set<Reference<Counter>>` and every read at `pre`; the invariant `invariant Cap using v on M::Counter at current { forall(o in allInstances<M::Counter>(M::counters) : o.v < 4) }` checks with reads at `current`. | Test (TC-1076) |
| FR-391-AC-2 | `M::nothing` as the operand refuses `missing_declaration`/`missing-name` at `nothing`; an alias `M` that is also an enum name refuses `ambiguous_declaration`/`ambiguous-name` at the name. | Test (TC-1076) |
| FR-391-AC-3 | `M::counters = M::counters`, `let q = M::counters in allInstances<M::Counter>(q)`, `size(M::counters)` and a clause body that is `M::counters` each refuse `ill_typed`/`operator-ineligible` at the name, because a population is no value; `M::Counter = M::Counter` refuses `missing_declaration`/`missing-name` at `Counter`, since `Counter` is a type. | Test (TC-1076) |
| FR-391-AC-4 | With `bound B on M::counters [3]` the operand is `Population<Counter>[3]` and `allInstances<M::Counter>(M::counters)` is `Set<Reference<Counter>>[0,3]`; the record's `counters` domain is `Population(Some(3))`. With a second population `archive` of `Counter`, a clause on `M::Counter` refuses `ambiguous_declaration`/`ambiguous-name` at its `on` (FR-104-AC-5) whichever population its body names. With a type `Widget` that only a population `widgets` covers, a clause on `M::Widget` whose body names `M::counters` records `widgets` (the context population) and `counters` as its two domains. | Test (TC-1076) |
| FR-391-AC-5 | Evaluated at S6a over a snapshot whose `counters` holds `a`, `b` and `c`, the precondition of AC-1 decides over exactly those three, in canonical reference-key order; over a snapshot in which `counters` is not marked `complete`, it returns `Incomplete` with `incomplete_population`/`incomplete-scope`, as for a parameter operand; `allInstances<M::Other>(M::counters)` with `Other` uncovered by the population is FR-084's typed incomplete result, whose FSpec code and cause are `incomplete_population`/`unclosed-subtypes` (FR-084-AC-2); a snapshot with no row for `counters` returns `incomplete_population`/`missing-required-artifact`. | Test (TC-1076) |
| FR-391-AC-6 | With populations `counters` and `archive` of `Counter` and an operation `grow` on `Widget`, a type covered only by `widgets`, the preconditions `pre A using v on M::Widget::grow { forall(o in allInstances<M::Counter>(M::counters) : true) }` and `pre B using v on M::Widget::grow { forall(o in allInstances<M::Counter>(M::archive) : true) }` check to two different terms, each carrying its own population's declaration key, and of the populations `A` reads `AnyMembership{counters}` and not `AnyMembership{archive}`, and `B` the reverse (each footprint also holds the receiver's own `Membership` per FR-155); a third precondition `pre C using v on M::Widget::grow { forall(o in allInstances<M::Counter>(M::counters) : true) }` in the same unit reads `counters` a second time; the precondition of FR-155-AC-2 over `counters`, in a unit without `archive` (with it, a clause on `M::Counter` is ambiguous, AC-4), holds `AnyField{v}` and `AnyMembership{counters}`. The emitted package of the `A`, `B`, `C` unit holds one population reference per declared population read, so `A` and `B` reference two nodes and `C` references the same node as `A`; the package is admitted by the full reader (FSpec FR-322-AC-83). | Test (TC-1076) |
| FR-391-AC-7 | On the `Counter` unit with `bound B on M::counters [3]` and a `Watch` type with population `watchers`: `post P using v on M::Counter::bump { forall(o in M::counters : o.v < 2) }` checks as a `Postcondition` reading `post`; `pre Q using v on M::Counter::bump { exists(o in M::counters : o.v = 2) }` checks as a `Precondition` reading `pre`; `invariant Cap using v on M::Counter at current { count(o in M::counters where o.v = 0) < 4 }` checks with the `count` result typed `Int[0,3]`, and without the bound the result is unbounded above; `temporal C using t0 over (w: M::Watch) clock "model-steps" on origin { eventually holds(forall(x in M::counters : x.v < 2)) }` checks with `counters` a domain of the temporal clause's record. Each is evaluated at S6a over a snapshot whose `counters` is `complete` to the same result as its `allInstances<M::Counter>(M::counters)` spelling, and over a `counters` that is not `complete` it returns `Incomplete` with `incomplete_population`/`incomplete-scope`. | Test (TC-1076) |
| FR-391-AC-8 | `M::counters` in a function body and in the type-level invariant of an object type refuses `missing_declaration`/`missing-name` at `counters`. | Test (TC-1076) |
| FR-391-AC-9 | On the `Counter` unit, `terminal Done using v on M when { forall(c in M::counters : c.v = 2) };` checks to `When` with `counters` as a domain read at `current`, and is evaluated over the snapshot's population as the `allInstances` spelling is; `M::counters` in a record-value invariant still refuses as AC-8 states. | Test (TC-1076) |
| FR-391-AC-10 | On the `Counter` unit with `bound B on M::counters [3]`: `invariant S using v on M::Counter at current { size(seq(i in 0 .. 2: i)) = 3 }` checks with the `seq` typed `Sequence<Int[0, 2]>[0, 3]`, and `invariant C using v on M::Counter at current { count(o in M::counters where o.v = 2) <= 3 }`, `invariant E using v on M::Counter at current { exists(o in M::counters where o.v = 2) or true }` and `invariant O using v on M::Counter at current { only(o in M::counters where o.v = 2: o.v) = 2 }` each check and emit a checked package with no refusal: the population forms lower over the `all_instances` application of the `counters` population reference, and no refusal has code `unknown_required_feature`. | Test (TC-1904) |
| FR-391-AC-11 | On the `Counter` unit, a protocol `protocol W using p over (c: M::Counter) on origin` whose capture `n: Integer = size(allInstances<M::Counter>(M::counters))`, whose registration or activation capture `o: Option<M::Counter> = lookup<M::Counter>(M::counters, c)`, whose `send` constraint `count(x in M::counters where x.v = 0) >= 1` and whose `finish` constraint `forall(x in M::counters : x.v < 3)` each name `M::counters` checks with no refusal, each read resolving to the `counters` population reference; evaluated over a protocol state whose model state holds counters `a` and `b`, the capture binds 2 and `lookup` binds `a`'s reference for `c` = `a`. The same `M::counters` read in a `choice` guard refuses `ill_typed`/`operator-ineligible` at the read, not `missing-name`. | Test (TC-2832) |
| FR-391-AC-12 | On the `Counter` fixture of FR-628, `possible`, `always possible ... from` and `unique path` claims whose predicates read `M::counters`, as a quantifier domain and as an `allInstances` operand, check with no refusal and settle over the population's objects, and each predicate read from the checked package evaluates to the source route's value and location. `M::nothing` in such a predicate refuses `missing_declaration`/`missing-name` at `nothing`, and `M::counters = M::counters` refuses `ill_typed`/`operator-ineligible`. | Test (TC-1076) |

## Dependencies

- FR-106 (required populations) and FR-107 (clause evaluation), which this requirement amends; FR-084 (population binding and query results), FR-091 (`Name` forms), FR-093 and
  FR-094 (lowering and type nodes), FR-104 (state clause checking and the
  requirement record), FR-380 (the authored bound); FR-230 (the timed
  predicates whose population scope this requirement gives).
- FSpec FR-153 and `shared-grammar.md` (`qualified-name` primary,
  `allInstances<T>(p)`).
