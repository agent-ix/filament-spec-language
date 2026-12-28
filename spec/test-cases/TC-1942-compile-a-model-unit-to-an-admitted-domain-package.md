---
id: TC-1942
title: "Compile a model unit to an admitted domain package"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-710
    type: verifies
---
# TC-1942: Compile a model unit to an admitted domain package

## Description

Verify that a model unit compiles to a domain package document that FSpec
FR-154 admits, covering the smallest model, relationships and every
declaration form. Scope: FR-710-AC-1 to FR-710-AC-3 and FR-710-AC-17 to FR-710-AC-21.

## Test Procedure

1. Compile the AC-1 model unit; admit the document by FR-154; check the AC-1
   invariant in a unit selecting it; compile it again and compare bytes.
   Inspect the `constructs` inventory, `Order` fields' `typeRef`s and their
   generated scalar definitions. For `id`, resolve the exact reference
   `ix://example/shop/OrderId`; for `total`, resolve
   `ix://example/shop/OrderTotal`. Check each definition's scalar, bounds
   and origin against the corresponding inline type in the input source.
2. Compile the AC-2 model unit; admit it; check and evaluate `reaches(a, b,
   next)` over a snapshot of `nodes` with a two-node chain.
3. Compile the AC-3 model unit; admit it; list the meanings of its nodes.
4. Compile each complete model unit below. The authored `OrderId` and the
   generated bounded-field definition would have the same identity; reverse
   declaration order to check that neither can shadow the other.

```fsl
language "ix:native" edition "1-draft";
domain "example/shop";
type OrderId = Int[0,99];
object Order { id: Int[0,9]; }
```

```fsl
language "ix:native" edition "1-draft";
domain "example/shop";
object Order { id: Int[0,9]; }
type OrderId = Int[0,99];
```
5. Compile the AC-17 to AC-20 units: the refused `domain` strings, a unit
   opening with comments, the `N::E::case` and `E::case` clause spellings,
   and reserved words as member names used by a consuming unit.
6. Compile the W01 Ring model fields `slots: Sequence<Option<Boolean>>[2,2];`
   and `unboundedMembers: Bag<Boolean>;`; inspect the element type-reference
   chain, bounded collection multiplicity, unbounded collection default and
   field presence.

## Expected Results

Step 1: admitted with the members FR-710-AC-1 names, the invariant checks and
the bytes are equal. The inventory has exactly three used kinds:
`object_type`, `value_type` and `population`, with the existing meanings in
FR-710's compilation table. Both referenced generated definitions have
`scalar` `integer` and the used `value_type` kind. `OrderId` has `min` and
`max` constraints with exact operand values `"0"` and `"999"`; `OrderTotal`
has `"0"` and `"100"`. Each field names its own exact definition, rather
than the unbounded native Integer or the other field's bounded type. The
definitions and their bound constraints retain the input model's authored
source identity and the respective inline type's source origin (`Int`
through its closing `]`); field origins and multiplicities remain as AC-1
states. The generated definitions are not extra authored declarations.
Step 2: the relationship is declared and `reaches` holds
from the first node to the second. Step 3: admitted, with one node of each
meaning of FR-710's compilation table.
Step 4: each unit refuses `ambiguous_declaration`/`ambiguous-name`, located
at the inline field type `Int[0,9]`, and writes no domain package document.
The shared identity is exactly `ix://example/shop/OrderId`; neither source
order changes the generated identity or permits silent replacement.
Step 6: admitted with the `slots` field type reference resolving to the
Option type whose `inner` edge resolves to native Boolean; no Sequence
value-type node is emitted. The field multiplicity is `{lower: 2, upper: 2,
ordered: true, unique: false}`, and field presence is required. The
`unboundedMembers` field's type is native Boolean, its multiplicity is
`{lower: 0, upper: None, ordered: false, unique: false}` in the admitted
record (the serialized field multiplicity omits `upper`), and its presence is
required. Origins identify the W01 model source and the generated chain
retains its authored spans. Repeated compilation produces equal bytes.
