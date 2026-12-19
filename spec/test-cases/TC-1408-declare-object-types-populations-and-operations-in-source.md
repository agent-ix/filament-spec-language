---
id: TC-1408
title: "Declare object types, populations and operations in FSL source"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-569
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-105
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-218
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-383
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-390
    type: verifies
---
# TC-1408: Declare object types, populations and operations in FSL source

## Description

Verify that a unit's own source declares object types with fields, identity,
supertypes, populations and operations; that they resolve, refuse
collisions, check and evaluate on the source route as a domain package's
object types do; that S4 emits such a unit per FR-995 and FR-996 (the target emission: source-owned `model`/`object_type` nodes,
clause functions, effects, dispatch tables and identity rows, source declaration keys, the clock-place join and source operation_bodies rows). Scope:
FR-569-AC-1 to FR-569-AC-11, FR-569-AC-16, FR-569-AC-17, FR-105-AC-18, FR-218-AC-39, FR-383-AC-67 and the
fixture-S parts of FR-390-AC-70 and FR-390-AC-72. Steps 1 to 4 and 7 to 9 run
and pass now; steps 5 and 6 wait on QC-30, except the part of FR-569-AC-16 that
needs no intake (the emission's `operations` entries, their `operation_effects`
rows, and the reader's refusal of a malformed `operations` member), which runs now.

Catches a source type that silently resolves to a model type of the same
name, a redefinition that skips conformance, a node id derived from member
content, and an evaluation whose completed semantics depend on who owns the
type.

## Test Procedure

Fixture **S** is this unit, after the header and `profile P =
"filament.state.core/v1";`:

```
object Order identity (total) {
  total: Int[0, 9];
  note: Text[0, 8; nfc]?;
  population orders;
  operation size(): Integer;
  operation count(): Integer;
  operation scaled(n: Integer): Integer;
  operation bump(): Boolean modifies self.total;
}
object Sub extends Order {
  operation size(): Integer redefines Order::size;
  operation scaled(m: Integer): Integer redefines Order::scaled;
}
abstract object Shape { population shapes; }

invariant I using P on Order at current { self.total >= 0 }
pre Q using P on Order::bump { self.total < 9 }
post R using P on Order::bump { self.total > pre(self.total) }
body B using P on Sub::size() { 7 }
body C using P on Order::size() { 1 }
pre Qs using P on Order::size { self.total >= 0 }
invariant Sized using P on Order at current { self.size() >= 0 }
```

`size` is a query (a result and an empty frame), so FR-094 builds its clause
functions; `bump` writes `total`, so it has none.

Fixture **D**, its model twin, is a domain package `test/orders` selected as
`M` that declares the same object types, fields, identity, supertypes,
populations and operations (frames included), with S's state clauses and
bodies written `on M::Order`, `on M::Order::bump`, `on M::Order::size`,
`on M::Sub::size()` and `on M::Order::size()`, and S's `Sized` written
`invariant Sized using P on M::Order at current { self.size() >= 0 }`.

Variants, each one change to S (or D):

- **S-R** (and **D-R**): the unit adds `pre Qs2 using P on Sub::size {
  self.total >= 1 }`, so `Sub.size`'s effective precondition is `Qs2 or Qs`.
- **S-R'** (and **D-R'**): `Sub` adds `operation bump(): Boolean redefines
  Order::bump modifies self.total, self.note;`.
- **S-P**: S with V4's invariant `invariant V4 using P on Order at current {
  forall(o in orders : deref(o).total >= 0) }`.
- **S-M**: S with `model M = "test/orders";` selecting D's package (whose
  `Order` and population `orders` are then `M::Order` and `M::orders`), and a
  protocol `protocol Sell using Pp over (view: M::Order) on origin { role w on
  M; role Seller on Order; ... }` with `Pp` the protocol profile, and the same
  protocol with `over (view: Order)` (FR-218-AC-39), whose model context is
  the source `Order`.

1. Parse S; parse each malformed variant of AC-1. (FR-569-AC-1)
2. Check S with the clauses of AC-2, alone and as S-M. (FR-569-AC-2,
   FR-218-AC-39)
3. Check each collision variant of AC-3 and each declaration variant of AC-4,
   one change to S per run. (FR-569-AC-3, FR-569-AC-4)
4. Check S and D, S-R and D-R, S-R' and D-R'; compare their effective views,
   dispatch tables (by what each function handle declares, not its position),
   effective preconditions and the checked types of AC-5's expressions.
   (FR-569-AC-5)
5. **waits on QC-30.** Emit S, S-R and D. Read the object, anchor and frame
   nodes; the clause functions of `size` (`Qs`, `C`, `B`, `Order.size`'s
   effective precondition, and in S-R `Qs2` and `Sub.size`'s effective
   precondition) and where each one's occurrence is; the six `operation_effects` rows;
   and the dispatch-table row of the `self.size()` application in `Sized`. Emit
   the AC-7 variants of S, and read every package with IR's strict reader.
   (FR-569-AC-6, FR-569-AC-7, FR-105-AC-18, FR-383-AC-67)
6. **waits on QC-30.** Read the `source_objects` and `source_operations` rows
   of S's and D's emissions and of `identities.json`; run the refusal
   suppliers of FR-569-AC-8 and the fixture-S suppliers of FR-390-AC-72.
   Read each row's `operations` and check them against the
   `operation_effects` rows. (FR-569-AC-8, FR-569-AC-16, FR-390-AC-70,
   FR-390-AC-72)
7. Admit the snapshots of AC-9 over S and over S-M. (FR-569-AC-9)
8. Evaluate vectors V1 to V6 over S and D on the source route, with the
   current snapshot `orders` = {`o1` (`Order`, `total` 3), `o2` (`Sub`,
   `total` 4)} and, for V3 and V6, the invocation of `bump` on `o1` with the
   post snapshot `o1.total` 4: V1 `I` over `o1`; V2 `Q` over `o1`; V3 `R`;
   V4 the S-P invariant (over S-P and D's twin of it); V5 `r.size()` with `r`
   the reference to `o2`; V6 the same invocation with `o2.total` also changed
   in the post snapshot (a frame violation). (FR-569-AC-10)
9. Run S4 over S, S-R, S-P, S-M and D. (FR-569-AC-11, FR-105-AC-18,
   FR-383-AC-67, FR-390-AC-70)
10. Emit FR-230-AC-65's timed unit with `arm` added; read the `source_objects`
   row of `O` and the `source_records` row of `W` from the emission and from
   `identities.json`, and run the supplier whose `O` row omits `d`.
   (FR-569-AC-17)

Tag each test with the criteria it asserts and `TC-1408`, for example
`#[trace("FR-569-AC-8", "TC-1408")]`.

## Expected Results

- Step 1: the forms and spans AC-1 states; one `invalid_syntax` per
  malformed variant, no `ObjectForm`; each reserved-word parameter gives
  `invalid_syntax`/`unexpected-token` at the word.
- Step 2: the resolutions and refusals AC-2 states; `on Order` and
  `on M::Order` check against different field sets; in S-M, `w` is the role
  on the whole model `M` and `Seller` a role on the source `Order`.
- Step 3: each variant refuses with the code, cause and spans AC-3 or AC-4
  states, and no checked package.
- Step 4: equal views and types; dispatch tables with equal candidates,
  bodies and contributing clauses, differing only in that `Order.size`'s
  effective precondition is its own function in S and `Qs`'s authored
  function in D; `Sub.size`'s effective precondition is `Qs2 or Qs` in S-R
  and in D-R; S-R' and D-R' each refuse `ill_typed`/`effect-escape` once, on
  the member `Sub.bump` and the field `note`.
- Step 5: the node shapes of AC-6 and FR-105-AC-18, including `Order`'s and
  `Sub`'s field bindings; the clause functions
  `["Order", "size", "precondition", "Qs"]`,
  `["Order", "size", "effective_precondition"]`, `["Order", "size", "body"]`
  and `["Sub", "size", "body"]`, and in S-R `["Sub", "size", "precondition",
  "Qs2"]` and `["Sub", "size", "effective_precondition"]`, with no clause
  function for `bump`; each of these functions' one `declaration` occurrence
  at its `pre` declaration (`Qs`, `Qs2`), its `body` declaration (`C`, `B`) or,
  for an effective precondition, the candidate's `size` member; six `operation_effects` rows with origin
  `source_declaration_operation_frame`, `member` `<type>::<operation>` and
  `document` the unit's source identity, in `(document, declaring,
  operation)` order, `bump`'s holding the receiver `modifies` of `total`; the
  `self.size()` dispatch row with context `Order` and candidates `Order.size`
  and `Sub.size` carrying `C`'s and `B`'s body ids, `Order.size` naming its
  own effective precondition and `Sub.size` none in S; S's `Order` id is
  unchanged by the field addition, the operation rename and the move, and
  changed by the rename of `Order`; S's and D's `Order` ids differ; IR's
  strict reader admits every package.
- Step 6: three source-object rows over S with the members, identity fields
  and populations AC-8 states and the operations AC-16 states, and none over D; one source-operation row
  (`Order::bump`) over S and none over D; the file round-trips equal; each
  refusal supplier gives the reason FR-569-AC-8 or FR-390-AC-72 states at the
  `Package` locus, with no partial view or state mutation.
- Step 7: admission and refusals as AC-9 states.
- Step 8: V1 true, V2 true, V3 true, V4 true, V5 `7`, V6 `frame_violation`/
  `unauthorized-change` naming `o2.total` (FR-154), with equal completed
  semantic outcomes over S and D. Where a value or search limit stops either
  route, both return the same typed limit outcome.
- Step 9: S, S-R, S-P and S-M each emit: the source declaration keys `{package: I, node: "ix://I/<Type>"}` for `Order`, `Sub` and `Shape`, the source identity rows of `identities.json`, the source clock-place join and the source `operation_bodies` rows (FSpec FR-788 to FR-790), and the handoff directory, with no `SourceObjectEmission` refusal; a refusal arises only for a case FR-995 or FR-996 names. D emits as before.
