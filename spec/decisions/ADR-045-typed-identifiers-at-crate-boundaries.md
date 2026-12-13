---
id: ADR-045
title: "Typed identifiers at crate boundaries"
type: ADR
relationships:
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-013
    type: depends_on
---
# ADR-045: Typed identifiers at crate boundaries

## Status

Accepted, 2026-12-08. Changes no wire byte, map order, verdict, refusal or
work accounting. Interning and memory layout are out of scope; they belong to
the optimization phase, and this record only makes them possible later
without a signature change.

## Context

Measured on `main` at `b60f2eba5c` by text search over shipped files
(`tests/` directories and `tests.rs`/`*_tests.rs` files excluded; inline
`#[cfg(test)]` modules not excluded):

- 710 lines declare a `BTreeMap`/`HashMap`/`BTreeSet`/`HashSet` keyed by
  `String`: `fsl-semantics` 379, `fsl-replay` 83, `fsl-command` 71,
  `fsl-analyze` 64, `fsl-eval` 55, `fsl-package` 22, others 36.
- Public fields of type `String` named for an identifier family:
  operation 30, role 22, population 19, member 19, node 14, declaration 12.
- Identity types that already exist, and where:

  | Type | Home | Form |
  | --- | --- | --- |
  | `Identifier` | `filament-exact` | one identifier segment, validated |
  | `NodeKey`, `EffectiveId`, `PopulationId(NodeKey)` | `filament-exact` | structural identities |
  | `DeclarationKey { package, node }` | `filament-checked` | original declaration identity |
  | `NodeId(NodeKey)` (wire), `BackendId(String)` | `fsl-foundation` | wire newtypes with hand-written serde |
  | `LibraryName(Box<str>)` | `fsl-semantics::library` | library identity |
  | `OperationKey { declaring: DeclarationKey, operation: Identifier }` | `filament_checked::model::operation` (`filament-eval/crates/filament-checked/src/model/operation.rs:166`), already read by `fsl-eval` and `fsl-replay`; an identical copy in `fsl-semantics::check::abstraction`, which QSL-4412 removes | resolved operation |
  | `MemberPath`, `OwnedMemberPath` | `fsl-semantics::model::refusal` | member path in a refusal |
  | `PopulationName(String)` | `fsl-package::protocol_occurrence` | authored population text |
  | `PopulationName { model, population }` | `fsl-replay::call_site` | authored `M::P` |
  | `OperationName { model, object, operation }` | `fsl-replay::spine::clause` | authored `M::T::op` |
  | `OperationRef { context: NodeKey, operation: String }` | `fsl-replay::planner::key` | operation by context node |
  | `QualifiedName(Vec<Identifier>)` and `QualifiedName(Box<[String]>)` | `fsl-replay::identity`, `fsl-eval::value::expression::family` | function name |

  Two public types are named `PopulationName`, with different shapes, and
  both are re-exported at their crate roots. Operations have four forms in
  four places, and `(EffectiveId, String)` pairs stand for an operation in
  `fsl-eval` (`simulation/model/input.rs`, `contract.rs`) and
  `fsl-semantics` (`check/footprint/read_node.rs`).
- Storage handles are not identities: `Interned` (three definitions:
  `fsl-eval/src/automaton/numbering.rs`,
  `fsl-replay/src/certificate/automaton/numbering.rs`,
  `fsl-engine-explicit/src/model_check/check/lanes.rs`), `Arena`
  (`fsl-replay::protocol_analysis::arena`, a test-local one in
  `fsl-semantics`), `StateKeyStore`, `RowStore` and `LaneStore`. Each is a
  store, or an index into one. Only the replay `Arena` is named outside its
  crate (by `fsl-analyze`'s protocol engine, as a view over the transition
  system), and none is used as a cross-crate identity (text search).
- The population API of `fsl_semantics::model::ObjectEnvironment` takes and
  returns population identities as `&str` and `BTreeMap<String, _>`: 14
  public functions (`with_population_sizes`, `population_size`,
  `with_population_members`, `population_members`,
  `with_population_completeness`, `population_complete`,
  `population_completeness`, the three `*_with_budget` forms,
  `population_node`, `with_population_reference_closures`,
  `population_reference_closure`, `population_binding`). The key is the
  population's declaration identity, `DeclarationKey::node`
  (`object_environment.rs:1023`). Outside `fsl-semantics`, 53 shipped call
  sites use it (`fsl-eval` 23, `fsl-replay` 17, `fsl-package` 5, `fsl-jit` 3,
  `fsl-bench` 2, `fsl-conformance` 3).
- `tools/arch-lint/typestate_scan.rs` already records, for every shipped struct and
  function, its field types, map key types and return types. The
  `QualifiedName` criterion (FR-071-AC-3) uses it to keep a qualified name out
  of string-keyed positions.

## Decision

### D-1 Families and forms

An identifier family is a kind of authored or resolved name: population,
operation, role, member, node, library and function. Each family has at most
three forms:

| Form | Meaning | Shape |
| --- | --- | --- |
| Name | one authored segment | newtype over the text read today |
| Ref | the authored qualified spelling (`M::P`, `M::T::op`) | struct of names; `Display` is today's spelling |
| Key | the identity resolved against the checked model | built on `DeclarationKey`, `NodeKey` or `EffectiveId` |

One type per family and form. A second type with the same family and form
is merged into the first.

### D-2 The families, their types and owners

| Family | Name | Ref | Key | Wave |
| --- | --- | --- | --- | --- |
| population | `PopulationName` (from `fsl-package`) | `PopulationRef` (the `fsl-replay` `PopulationName`, renamed) | `PopulationKey`: the declaration identity text a snapshot names (`DeclarationKey::node`). `filament_exact::PopulationId` stays the runtime binding id | first |
| operation | `OperationName` | `OperationRef` (the `fsl-replay` `spine::clause::OperationName`, renamed) | `filament_checked::model::operation::OperationKey` (existing; it stays there, and nothing moves into `model::key` for operations). The planner's `OperationRef { context, operation: String }` and the `(EffectiveId, String)` pairs map onto it | second |
| role | `RoleName` | none | the role's `NodeKey` (existing) | third |
| member | `MemberName` | `MemberPath` (existing) | declaring key plus `MemberName` | fourth |
| node | none | none | `NodeKey` and `DeclarationKey` (existing; no new type). The wire newtype `fsl_foundation::node_wire::NodeId(NodeKey)` is the node's wire form, not a separate key: QSL-4380 renames it by role, and this record names it by its role and adds nothing to it. The checker `NodeId` and `filament_checked::node::NodeId` are arena indices (storage, D-4), merged under QSL-4412 | rule only |
| library | `LibraryName` (existing) | none | none | done |
| function | none | `QualifiedName` | none | done under QSL-4380 |

What this record needs from QSL-4380 for the function family: one
`QualifiedName` type, defined in `fsl-foundation`, stored as a non-empty
sequence of `filament_exact::Identifier`, with no `Display` impl and two
named renderers. It replaces `fsl-replay::identity::QualifiedName` and
`fsl-eval::value::expression::family::QualifiedName`. This record adds no
further rule for it.

Owners:

- **Name and Ref types** live in a new module `fsl_foundation::ident`.
  `fsl-foundation` is the lowest workspace crate (layer F, core), every FSL
  crate already depends on it, and it already holds the wire newtypes
  `NodeId` and `BackendId`. It needs no new dependency: `Identifier` comes
  from `filament-exact`, which it already uses.
- **New Key types** (`PopulationKey`, the member key) live in
  `fsl_semantics::model::key`, beside `declaration_identity_text`, because a
  key is minted by the model stage from a `DeclarationKey`
  (`filament-checked`), which `fsl-foundation` does not depend on. Every
  crate that reads a key already depends on `fsl-semantics`. A Key type that
  `filament-checked` already defines is used from there and never copied.
  Against QSL-4412's duplicated names, only `OperationKey` has a
  `filament-checked` definition. At the pinned `filament-eval` revision,
  `filament-checked` defines no population, role or member key type, so
  `PopulationKey` and the member key are new and the role key is `NodeKey`.
- Identities that other repositories also read (`NodeKey`, `EffectiveId`,
  `Identifier`, `PopulationId`, `DeclarationKey`) stay where they are.

### D-3 Wire forms stay unchanged

- W-1. A typed id serializes as the string it replaces (`#[serde(transparent)]`
  or hand-written serde that writes the same text), `Display` writes the
  same text, and `Ord` is the byte order of that text. Maps keyed by it keep
  their iteration order, so canonical bytes and work accounting do not change.
- W-2. The move adds no validation. A typed id is built at the decoder that
  reads the string today and accepts what that decoder accepts. A form is
  backed by `Identifier` only where today's code already checks the
  identifier class. Stricter validation is a separate ruling.
- W-3. Text becomes an id, and an id becomes text, only at a decoder or
  encoder, marked `#[string_edge]` where it dispatches on the text.
- W-4. There is no `From<String>`, `From<&str>` or `FromStr`. Constructors are
  named (`decode`, `from_declaration`), as FR-071-AC-3 already requires of
  `QualifiedName`, so a stray string cannot become an id without a
  visible call.
- `PopulationKey` wraps the node text and not the whole `DeclarationKey`.
  Ordering by `(package, node)` would change map order wherever the text
  order differs, for example `"a-b"` against `"a"`.

### D-4 Storage handles

`Interned`, `Arena`, `StateKeyStore`, `RowStore` and `LaneStore` are
stores, or indices valid only with their store. They never appear in a
public signature as an identity. A later interning step may change a typed
id's representation behind its type, and no signature changes.

### D-5 Guard

`xtask typed-identifiers`, built on `typestate_scan`, reads a family table
from `spec/architecture/typed-identifiers.toml`. For each family the table
gives the field and parameter names that hold it (for population:
`population`, `populations`, `*_population`, `population_*`). The check fails
when a shipped public function parameter or return type, a public field of a
public type, or a map or set key type in either uses `String`, `&str`,
`Box<str>` or `Cow<str>` in a family position. Each family has a list of
remaining sites that may only shrink. A family is done when its list is
empty. The first family's list is empty when its code PR merges.

Limits, stated in the tool: positions are found by name, so a renamed
parameter escapes the check; macro bodies are not read (the `typestate_scan`
limits); private items are not scanned, by design.

### D-6 Order

Across records: QSL-4377, QSL-4412, the fsl-semantics cuts (QSL-4438), then the fsl-eval kernel cuts (QSL-4439); the population typed-identifier PR lands after QSL-4438; ADR-039 stop rule applies to overlapping files.

For this record:

1. This record.
2. Wave 2, first family (population), after QSL-4438: the `ident` module
   with `PopulationName` (moved from `fsl-package`) and `PopulationRef` (the
   `fsl-replay` type, renamed); `PopulationKey`; the 14 `ObjectEnvironment`
   functions and their 53 outside call sites; the public `population`
   fields; the guard with an empty population list; tests that prove wire
   bytes and map order unchanged. One PR.
3. Operation. Needs one ruling first: whether an operation's declaring type
   is keyed by `DeclarationKey` (as `OperationKey` is) or by `EffectiveId`
   (as the `fsl-eval` pairs are).
4. Role, then member, each one PR with its guard list emptied.

## Consequences

- A rename of a population identity, or passing an operation name where a
  population is expected, is a compile error at every crate boundary the
  family crosses.
- Wire documents, canonical bytes and the order of every keyed map are
  unchanged.
- Two public names change: `fsl_replay::PopulationName` becomes
  `PopulationRef`, and `fsl_replay::spine::clause::OperationName` becomes
  `OperationRef`. The planner's `OperationRef` is replaced by `OperationKey`.
  The FSL PR of each family updates every caller in this repository and
  `spec/architecture/replay-root-surface.txt` (which lists both names) as a
  deliberate surface change. `filament-contract-codegen` imports both names
  from the `fsl_replay` root (`tests/it/terminal_map.rs`), so it follows with
  its own PR and pin move: one PR per repository. There is no alias in
  between.

## Alternatives Considered

- All types in `filament-exact`. Rejected: FSL-only names would move pins in
  other repositories with every change. Only identities that other
  repositories read live there.
- One generic `Id<Family>` over `String`. Rejected: the three forms differ in
  shape, so a Ref or Key does not fit one string type. Concrete types are
  also what the guard and reviewers read.
- `DeclarationKey` as the population key. Rejected for the move: its order is
  by `(package, node)`, not by today's key text, so map order and bytes could
  change.
- Validating with `Identifier` on decode during the move. Rejected: it adds
  refusals, which is a behaviour change.
- Interned integer ids now. Rejected: out of scope (optimization phase), and
  they change both ordering and serialization.
