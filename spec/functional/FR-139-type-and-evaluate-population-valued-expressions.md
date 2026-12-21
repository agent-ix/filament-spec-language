---
id: FR-139
title: "Type and evaluate population-valued expressions in a refinement"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-018
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-016
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-020
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-107
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-135
    type: depends_on
---
# FR-139: Type and evaluate population-valued expressions in a refinement

## Description

Inside a refinement declaration (field rows, step-row receivers and
arguments, history updates), FSL SHALL admit a concrete population name as
the set of that population's objects in the current state, read through the
forms `count`, `sum`, `exists`, `all`, `only` and `seq` (ADR-020 RM-8). S3
types each form; the clause evaluator evaluates it. Their meaning and
typing rules are FSpec's (ADR-020 QS-10); FSL implements them as FSpec
states them. Outside a refinement declaration, FR-391 governs population
names and the forms with a population domain in state clauses and temporal
`holds` atoms.

## Use case

A specification author refines a queue by a ring buffer whose contents are
spread over a population of slot objects. They build the abstract `items`
sequence from the whole slots population, ordered from the ring's head, in
one mapping row.

## Inputs

- Checked expressions inside a refinement declaration that name a concrete
  population or use one of the six forms.
- The concrete model's populations, their member types and the universe
  sizes the subject supplies.

## Outputs

- A checked population reference of type `Set<Reference<T>>[0, n]`, with `T`
  the population's member type and `n` its universe size, which S3 holds
  symbolic and the request's subject fixes.
- Checked forms: `count(x in P where c)`, `sum(x in P where c: e)`,
  `exists(x in P where c)`, `all(x in P where c)`, `only(x in P where c:
  e)` and `seq(i in lo .. hi: e)`, each with the type FSpec gives it.
- At evaluation, a value, or undefined for an `only` that finds no object or
  several.

## Behavior

### S3

- A concrete population name inside a refinement declaration SHALL check as
  a population reference of type `Set<Reference<T>>[0, n]` with `n` a
  symbolic universe size. S3 SHALL check every typing rule that does not
  depend on `n`, and SHALL record each bound that does (a `count` or `sum`
  result, or a population reference, against the type of its use).

### Subject admission

- When a request admits the concrete subject's universes, before
  exploration, the checker SHALL substitute each population's universe size
  for `n` and check the recorded bounds, refusing
  `ill_typed`/`type-mismatch` naming the row, the population and its
  universe size when a result's bounds do not conform to its use.
- Outside a refinement declaration, FR-391 admits all six forms, `seq`
  included, in a population position, with the typing and evaluation stated
  here. `seq` reads no population, so nothing about it depends on being in a
  refinement row. Every checked population reference and form lowers to
  FSpec FR-322 terms in every position where it checks (FR-391 "Lowering of
  population forms"); lowering never refuses one.
- Each form SHALL bind its variable to `Reference<T>` (for `x in P`) or to
  an integer within the bounds of `lo` and `hi` (for `seq`), and SHALL check
  `c` as `Boolean` and `e` by its own type, refusing `ill_typed`/
  `type-mismatch` otherwise.
- A `sum(x in P where c: e)` over a universe of `n` objects, with `e` bounded
  by `[lo, hi]`, SHALL have the bound `[min(0, n*lo), max(0, n*hi)]`. The
  population can be empty at a state, and an empty sum is 0, so the bound
  includes 0 even when `lo` and `hi` are both positive or both negative. A
  `where` condition can select no objects, so the lower bound is 0 even when
  every individual summand is at least 1; S3 retains the symbolic size and
  subject admission, rather than S3, checks whether the resulting bound fits
  the mapped field.
  The `count` bound is `[0, n]`.
- `seq`'s declared maximum length SHALL be computed from the static bounds
  of `lo` and `hi`, as FSpec states it.
- The form's result SHALL be checked against its use (an abstract field, a
  parameter, a history field) as FR-135 checks a field row.

### Evaluation

- A population reference SHALL evaluate to the objects of that population
  in the observed state, in ascending key order.
- Each form SHALL be evaluated through the one clause evaluator (ADR-016
  FE-3, FR-107) over the state's observation. Population and sequence
  traversal follows the finite values present in the observation; it has no
  shared evaluator work allowance.
- `only` SHALL evaluate to `e` for the one object satisfying `c`; when no
  object or more than one satisfies it, the form SHALL evaluate undefined,
  so the row that contains it evaluates undefined and the refinement settles
  `refuted` with `UndefinedEvaluation` (FR-140, FR-142; FSpec FR-376).
- That undefined result SHALL carry the `UndefinedRecord` reason
  `only-not-one`, for no object and for several alike, with a payload naming the population binding, the `only` locus and the enclosing row and no match count (FSpec native-diagnostics "Undefined reasons"), so FR-140's
  `MappingFailure::Undefined` and the refinement counterexample's `cause`
  name it.
- `seq(i in lo .. hi: e)` SHALL evaluate to the sequence of `e` for each
  integer from `lo` to `hi` in ascending order, empty when `hi < lo`.

## Acceptance Criteria

Fixture: ADR-020 §8's `RingIsQueue` with universes `rings = {r}` and `slots
= {s0, s1}` (indices 0 and 1).

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-139-AC-1 | `RingIsQueue`'s `items` row checks at S3 with `n` symbolic, and at subject admission with `slots = {s0, s1}` `R::slots` is typed `Set<Reference<R::Slot>>[0, 2]` and the `seq` form's declared maximum length 2, conforming to `Sequence<Int[0, 1]>[0, 2]`. `count(s in R::slots where s.ring = self)` checks as an integer and `exists(s in R::slots where s.value = 1)` as `Boolean`. | Test (TC-544) |
| FR-139-AC-2 | `only(s in R::slots where s.index: s.value)` refuses `ill_typed`/`type-mismatch` at `s.index`. A `seq(i in 0 .. 1: i)` in an invariant of `R::Ring` checks as `Sequence<Int[0, 1]>[0, 2]` (FR-391-AC-10). | Test (TC-544) |
| FR-139-AC-3 | At the state `head = 1`, `size = 2`, `s0.value = 0`, `s1.value = 1`, `items` evaluates to `[1, 0]`; at `head = 0`, `size = 0` it evaluates to `[]`; `count(s in R::slots where s.ring = self)` evaluates to 2 and `all(s in R::slots where s.value = 1)` to `false`. | Test (TC-544) |
| FR-139-AC-4 | `only(s in R::slots where s.ring = self: s.value)` is undefined at every state of the fixture (two slots satisfy it), and `only(s in R::slots where s.ring = self and s.index = self.head + 2: s.value)` is undefined (no slot satisfies it). | Test (TC-544) |
| FR-139-AC-5 | A row `count(s in R::slots where s.ring = self)` mapped to an abstract field of type `Int[0, 2]` checks at S3 with `n` symbolic; a request whose subject admits `slots = {s0, s1}` admits it, and one that admits `slots = {s0, s1, s2}` refuses `ill_typed`/`type-mismatch` before exploration, naming the row, `R::slots` and universe size 3. | Test (TC-544) |
| FR-139-AC-6 | `sum(s in R::slots where s.ring = self: s.value + 1)`, whose summand lies in `[1, 2]`, is checked at S3 with symbolic universe size `n` and records the size-dependent bound `[0, 2n]`; it does not refuse the row while `n` is symbolic, because the `where` condition may select no object and the empty sum is 0. At subject admission with `slots = {s0, s1}`, `n = 2` gives the bound `[0, 4]`, not `[2, 4]`; a row mapped to an abstract field of type `Int[0, 4]` is admitted, and one mapped to `Int[2, 4]` refuses `ill_typed`/`type-mismatch` before exploration, naming the row, `R::slots` and universe size 2. At a state where no slot satisfies the condition it evaluates to 0. | Test (TC-544) |
| FR-139-AC-7 | The undefined `only` of FR-139-AC-4, for two objects and for none, carries an `UndefinedRecord` with reason `only-not-one`, naming the population binding, `only` locus and enclosing row, and carrying no match count. | Test (TC-544) |

| FR-139-AC-8 | Over AC-1's `slots = {s0, s1}` fixture, population references enumerate `s0` then `s1` in ascending canonical key order, regardless of input insertion order. Each population expression visits only members of its admitted source population, including members rejected by `where`; its finite work is bounded by that population's admitted size and any caller value/storage bounds. Reversing insertion order preserves the result and canonical enumeration. | Test (TC-544) |
## Dependencies

- ADR-020 §1 RM-8, §8 data refinement and §11 RU-5; ADR-016 FE-3 and FE-4.
- [FR-135](FR-135-check-a-refinement-declaration-s-subjects-and-state-mapping.md),
  [FR-107](FR-107-evaluate-state-clauses-at-s6a.md).
- FR-140 reads an undefined form as an undefined mapping row, which refutes
  the refinement (ADR-020 RE-5).

## References

- The FSpec half (the forms, their typing and `seq`'s maximum length): FSpec FR-376 (Linear STD-133).
