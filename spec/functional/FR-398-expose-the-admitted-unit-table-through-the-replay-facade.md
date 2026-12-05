---
id: FR-398
title: "Expose the admitted unit table through the replay facade"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-910
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-394
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-396
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-060
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-087
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-091
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-094
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/ADR-015
    type: depends_on
---
# FR-398: Expose the admitted unit table through the replay facade

## Description

ADR-011 T12 and FR-087 forbid a consumer of FSL to build a `NodeKey`. A
contract generator that lowers a quantity operand builds `ValueType::Quantity`
for the operand's unit and a unit conversion for each explicit quantity
conversion. `ValueType::Quantity` and a kernel `Quantity` take the unit's
kernel `UnitId`: for a declared unit, `UnitId::declared` of the unit node's
key, the id FSL's checked `Quantity<u>` types and replayed quantity values
carry. A conversion (`convert_quantity`) takes the source quantity resolved
against a unit table and the target unit's `QuantityUnit`. A consumer holding
a `compile_admitted` result (FR-394) can get neither the id nor the unit
graph. This requirement extends the `AdmittedContext` with the dimension and
unit tables and the unit table, so the consumer looks a declared unit up by
its `unit` node's wire id, reads its kernel id and unit, and never decodes
or builds a key.

## Inputs

- A `compile_admitted` result (FR-394).
- For a lookup, the wire node id of a declared unit's or dimension's node, as
  the emitted package or a contract IR document carries it.

## Outputs

- The context lists every dimension an admitted unit names, and the base
  dimensions those derive from, each with the id of its node, its qualified
  name and whether it is a base dimension, ascending by node id
  (`dimensions`).
- The context lists every declared unit the check admitted, each with the id
  of its node, its kernel `UnitId`, its qualified name, its dimension's node
  id and its `QuantityUnit`, ascending by node id (`units`).
- The context lists every dimension equivalence the unit declares, each with
  the id of its node, the ids of its two dimension nodes and its `root_scale` (the
  exact reduced root ratio the node holds, stated for the dimension listed
  first), ascending by node id (`dimension_equivalences`).
- `unit_declaration` and `dimension_declaration` return the admitted entry or
  a typed refusal.
- `unit_table` returns the package's kernel unit table: each admitted unit by
  its kernel id.
- A unit's `converts_to` answers whether a quantity of it converts to another
  admitted unit, the kernel relation (same normalized dimension, or dimension
  nodes in one equivalence class of the unit's declared equivalences).

## Behavior

- The kernel id of a unit is the key of the unit table the package's checked
  type environment holds: the table the checker resolved `Quantity<u>`
  against. It is `UnitId::declared` of the unit node's structural key, carried in the declared-unit domain
  (`UnitDomain::Declared`). The two are different types, `UnitId` and
  `NodeKey`, so the node id cannot stand in for the kernel id in
  `ValueType::Quantity` or a `Quantity`. A lookup takes the node id; the entry
  returns both. A consumer builds `ValueType::Quantity` and `Quantity` from
  the returned id and never wraps the node id itself.
- The check retains every declared unit in the package's checked graph, and
  so the emitted package, whether or not the package uses it
  ([FR-910](FR-910-check-and-compile-a-unit-that-declares-only-aliases-or-dimensions.md)).
  The context lists every declared unit, used or not, with the node id its
  declaration determines; `unit_declaration` finds both used and unused units.
- The tables hold only the ids the check admitted. A lookup finds an entry or
  refuses; it creates none and returns no partial value.
- Two units, including two of one dimension, have different ids; the same
  unit looked up again, or recompiled from the same input, has the same id.
- A unit's `QuantityUnit` carries its normalized dimension, canonical root and
  exact path to it, so `convert_quantity` with the unit as the target
  converts a quantity resolved from `unit_table` (FR-094, FSV unit graph).
- The lookups refuse in this order: an id a package of the dependency
  closure, not this package, admitted as a unit (for `unit_declaration`) or a
  dimension (for `dimension_declaration`) is `Foreign`, naming that
  dependency's `package_id`; an id that names another node of this package
  (a dimension for a unit lookup, a unit for a dimension lookup, an enum, a
  record, a function or any other node of the checked graph, or a declared
  unit, used or not) is `WrongKind`; any other id is `Unknown`. A declared
  unit the package does not use is found by `unit_declaration` and is
  `WrongKind` to every other kind's lookup that refuses `WrongKind`. A
  declared dimension that no admitted unit names is not listed, and its id is
  `Unknown`.
- The enum lookups of FR-394 never refuse `WrongKind`: a unit or dimension id
  looked up as an enum is `Unknown`, as every non-enum id is. The record, tuple and union
  lookup of FR-396 refuses a unit or dimension id `WrongKind`, as every
  other node of the package. To tell `WrongKind` from `Unknown` the context
  keeps the structural id of every node of this package's checked graph and
  of every declared unit and dimension: its size grows with the graph and
  the components of its ids.
- A package cannot name a dependency's unit in source (`Quantity<d.kg>` does
  not parse; `Quantity<d::kg>` and `Quantity<kg>` are unresolved type names),
  so `Foreign` fires only for an id read from the dependency's own emitted
  package, and no quantity operand of one package has a unit of another.
- A unit of a dimension that a declared equivalence relates carries a
  `QuantityUnit` whose canonical root is the class root and whose exact path
  includes the class graph's identification edge, whose scale is the pair's
  root ratio, so `convert_quantity` from a unit of one dimension of a class to
  a unit of another converts exactly, scaling the value by the ratio when the
  two roots differ in size. A
  dimension equivalence's node id looks up as `WrongKind` in `unit_declaration`
  and `dimension_declaration` and is listed only in `dimension_equivalences`.
- A derived dimension lists its base dimensions with their exponents
  (`AdmittedDimension::terms`), each a listed dimension; a base dimension has
  none.
- A quantity argument of a replay witness names the unit by the admitted
  structural `UnitId`; a witness in the id of another unit refuses (AC-5).
- The context SHALL retain admitted declared-unit identities componentwise,
  including the explicit package name, without imposing a declaration-key
  encoding limit. [FR-259](FR-259-encode-identities-and-read-json-through-filament-canonical-at-any-depth.md)
  distinguishes structural keys from bounded data encodings. A downstream
  FSV compound identity encoding has its own limit and typed refusal, even
  when every root node came from this context.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-398-AC-1 | A consumer that names only the `fsl_replay` root and the kernel (`filament-exact`, `filament-semantic-value`), compiling a unit that declares `dimension Length;`, `unit m : Length = rational(1, 1);` and `unit km : Length = rational(1000, 1) * m;` through `compile_admitted`, finds both units through `unit_declaration`, and from what the context returns builds `ValueType::Quantity` of each, a quantity of `m` that a type environment over `unit_table` admits at `Quantity<m>` and refuses at `Quantity<km>`, and the exact conversion of that quantity to `km`, without decoding or constructing a node key or a unit id. | Test (TC-1092) |
| FR-398-AC-2 | Over a unit declaring two dimensions and three units (two of one dimension) and a function whose parameters are `Quantity<m>`, `Quantity<km>` and `Quantity<s>`, the context's tables equal, per unit and dimension, the spine's own checked package read independently of the unit table: the node id and name of each `unit` and `dimension` semantic node, and the `UnitId` the checked function signature carries for each `Quantity<u>` parameter, which carries the declared-unit domain and the node id's structural components. A derived dimension lists its base parts and exponents; a chain km to mm converts exactly (2 km is 2,000,000 mm), an offset unit with its offset (0 C is 5463/20 K) and units of unlike dimension do not convert. The unit ids differ; each unit names its dimension's node id; `m` and `km` convert to each other and neither converts to `s`; `unit_table` holds every admitted unit by its id; and a repeated lookup and a recompile return the same entries. | Test (TC-1092) |
| FR-398-AC-3 | `unit_declaration` and `dimension_declaration` refuse `Unknown` for an id no package admitted; `WrongKind` for the unit's dimension, enum and record (unit lookup), for a unit (dimension lookup) and, for an unused declared unit, to the record, tuple, union and dimension lookups, which still find it by `unit_declaration` (the enum lookups say `Unknown`), with a dimension no unit names unlisted; and `Foreign` naming the library's `package_id` for a library unit and dimension imported directly or through an intermediate library, while every own unit is found. `composite_declaration` refuses a unit id `WrongKind`. | Test (TC-1092) |
| FR-398-AC-4 | FR-394-AC-1 to FR-394-AC-5 and FR-396-AC-1 to FR-396-AC-9 still hold. | Test (TC-1089, TC-1090) |
| FR-398-AC-5 | A replay witness whose quantity names the admitted `UnitId` of `m` replays on both arms at a `Quantity<m>` parameter, and one naming the admitted id of `km` refuses. | Test (TC-1092) |
| FR-398-AC-6 | Over a unit declaring `dimension Time;`, `dimension Period;`, `unit s : Time = rational(1, 1);`, `unit sec : Period = rational(1, 1);` and `dimension Period ~ Time by 1 sec = 1 s;`, the context's `dimension_equivalences` holds one entry equal to the spine's checked `dimension_equivalence` node (its id, its two dimension ids and its `root_scale` `1/1`); `s` and `sec` convert to each other through `converts_to` and `convert_quantity` (3 `s` is 3 `sec`), and without the equivalence `converts_to` answers false and the conversion refuses. With `dimension Period ~ Time by 1 sec = 2 s;` the entry's `root_scale` is the ratio for the dimension listed first and 3 `s` converts to `rational(3, 2)` `sec`, and with `by 1 sec = 1 s` and `by 1 sec = 2 s` in two compilations under the same `package_name` the two entries differ in `root_scale` and have the same node id (the ratio is no part of the node's identity, FR-091 "Dimension keys"). | Test (TC-1092) |
| FR-398-AC-7 | The equivalence node's id looked up through `unit_declaration` and through `dimension_declaration` refuses `WrongKind`, and the id of a dimension looked up as an equivalence is absent from `dimension_equivalences`. | Test (TC-1092) |
| FR-398-AC-8 | A source family declaring distinct derived dimensions over one base dimension and one root unit per derived dimension yields distinct admitted root keys with the caller's explicit package name. The context's retained nominal facts reconstruct the same FSV unit topology without creating a node key. Equal positive and negative root terms give a dimensionless target. With sufficiently long admitted package names, FSV's exact conversion completes but its `identified_quantity` handoff refuses `Identity(InputBytes)` at the fixed 16 MiB owner limit, yielding neither quantity nor identified unit and leaving `UnitScope` unchanged. A short-name control completes the handoff; a direct identity encoder control under a smaller explicit limit is separate evidence, not a substitute for the handoff. | Test |

## Dependencies

- FR-394 (the admitted-context facade), FR-396 (the composite table and the
  refusals this mirrors), FR-060 (the T12 boundary), FR-087 (the cross-package
  node key), FR-091 and FR-094 (the unit declarations and their nodes),
  ADR-015 (the dependency closure).
