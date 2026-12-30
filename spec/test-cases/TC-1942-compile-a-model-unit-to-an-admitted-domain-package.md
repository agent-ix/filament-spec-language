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
declaration form. Scope: FR-710-AC-1 to FR-710-AC-3 and FR-710-AC-17 to FR-710-AC-25.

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
   and reserved words as member names used by a consuming unit. Confirm the
   hierarchical AC-25 domain compiles while malformed AC-17 segments refuse
   at their authored strings.
6. Compile a model with the W01 Ring field `slots: Sequence<Option<Boolean>>[2,2];`,
   plus Set, Bag, OrderedSet, optional Set, unbounded Bag and
   `singleton: Sequence<Boolean>[1,1]` fields. Inspect each element type,
   multiplicity flags and field presence; admit the document and compile it
   again to compare canonical bytes.
7. Compile fields with both `items: Sequence<Boolean>[2,2]? [0,3];` and
   `items: Sequence<Boolean>? [0,3];`; inspect each refusal code, cause and
   source span at the separate field-multiplicity suffix, and confirm no
   document is emitted.
8. Compile and admit the AC-24 W01-shaped model. Resolve the bounded Int
   element to its generated alias and check inclusive `min`/`max` constraints
   and source origins. Resolve `dequeue`'s result `typeRef` to the generated
   Option node, assert its `inner` is native Boolean, exact display name and
   hyphenated length-delimited owner/operation identity. Resolve the admitted `dequeue` operation
   and assert its `returns.typeRef` resolves to this same Option node. Admit
   record and interface collection-field fixtures and assert their element
   type and multiplicity. On the interface fixture, check Set and OrderedSet
   flags and the non-collection field's existing `unique=false` behavior.
   Compile each AC-24 event and process refusal fixture; assert
   `invalid_model_binding`/`unpreserved-model-meaning` at the second field
   suffix and no package document. Apply the same refusal expectation to
   object and machine fields.
9. Compile the AC-25 model unit twice. Inspect `package.identity`, every
   construct kind's `module`, and the type and population identities; confirm
   each preserves the complete hierarchical domain identity and the compiled
   bytes are equal.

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
unbounded Bag has typed multiplicity `{lower: 0, upper: None, ordered: false,
unique: false}` (serialized without `upper`) and required presence. Origins
identify the model source and the generated Option type retains its authored
origin. Repeated compilation produces equal canonical bytes.
Step 7: both inputs refuse `invalid_model_binding`/`unpreserved-model-meaning`
at their `[0,3]` field-multiplicity suffix, with no package document. The
first carries an explicit collection bound; the second relies on the
collection's implicit unbounded cardinality.
The Set, Bag, OrderedSet, optional Set and singleton Sequence observations
from AC-23 hold in the same admitted model; no collection wrapper emits a
separate value-type node, and `[1,1]` has Boolean member meaning under FSpec
FR-322 regardless of its flags.
Step 8: the bounded collection element preserves the inclusive integer domain
and origins; `dequeue` resolves to an admitted Option result with native
Boolean inner, exact display name `Option<Boolean>` and a length-delimited
owner/operation identity, and the admitted operation returns that same node. Record
and interface collection fields retain element type and multiplicity;
interface Set and OrderedSet flags remain intact, while plain interface field
uniqueness remains false. Event and process fixtures refuse at their second
suffix with no document, demonstrating that the shared preflight covers
declaration forms whose grammar permits that suffix.
Step 9: both compilations have equal bytes and retain `example/qsl-5114/hanoi`
in the package identity, construct modules and generated type/population
identities. No identity segment is truncated or rewritten.
