---
id: ADR-013
title: "Canonical type, package and conversion ownership (ARCH-12)"
type: ADR
relationships:
  - target: ix://agent-ix/filament-spec-language/ADR-010
    type: depends_on
  - target: ix://agent-ix/filament-specification/AD-016
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-009
    type: relates_to
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: relates_to
  - target: ix://agent-ix/filament-spec-language/ADR-012
    type: relates_to
---
# ADR-013: Canonical type, package and conversion ownership (ARCH-12)

## Context

[ADR-010](ADR-010-observed-architecture-baseline.md) records the architecture as
implemented and routes 16 findings and 17 duplicate or ambiguous authorities to
#211 as primary owner, and five findings as secondary owner (ADR-010 §9.2,
§9.3). This record decides them. DA-11 (Capabilities) belongs to #210.
agent-ix/filament-specification#134 (FR-290) owns the capability vocabulary and
wire spelling, and #229 aligns FSL's specification to it; this record states
only where capability values cross a boundary (O-19).

Inputs this record builds on:

- **AD-016** (FSpec, accepted): the seven-arrow extension path, the Shared-type
  strategy table and Owner decisions 1–6. The `filament-exact` kernel lives in the
  FSL repository (Owner decision 2); `filament.checked-package/v2` is the only FSL
  → Contract IR seam; replay places the packet in IR (amended by QC-29, OQ-H
  ruling: the packet is FSL's `WitnessEnvelope`), reconstruction in CG and
  the executor at FSL complete-V1 `value::expression::CheckedPackage::call`
  (Owner decision 3); renames of `DeclarationKey` and
  `CheckedPackage` are deferred until the owner asks (Owner decision 6). This
  record proposes no rename. Nine cells of this record differ from accepted
  AD-016 text. They are AD-016 amendments: QC-13 to QC-17 (OQ-3 ruling),
  QC-20, the Packet row's `ReplaySource`, QC-21, the kernel row's
  `PopulationId` (O-13 Population row), and QC-22, the kernel row's
  reference, quantity and enum component shapes (OQ-B to OQ-F rulings), and
  QC-29, the Packet owner (OQ-H ruling). The affected implementation
  waits for them (§7). The replay executor key, which AD-016 arrow 7 names as
  `function: &str`, is a typed `QualifiedName` (OQ-5 ruling), which keeps arrow
  7 unchanged.
- **FSpec contracts**: FR-201 (identity-domain vocabulary), FR-321 (model
  selection), FR-322 (`filament.checked-package/v2`), FR-323
  (`filament.native-runtime/v1`), FR-331 (`filament.backend-provider/v1`), FSpec FR-351
  (separating witness record), FSpec FR-352 (`native-run-result/2`), AD-014, and the
  `proposals/checked-package-v2/` schemas and vectors that FR-322 names as its
  normative transport.
- **Witness fact**: IR PR #139 defined `Witness` with
  one stored field, `transcript`. Harness symbol, check kind, check text and
  concrete values are methods that re-derive their answer from `transcript` on
  every call. This record adopts that shape for the witness (O-25) and adds
  admission-time validation. Under the OQ-H ruling the type is FSL's
  `fsl_replay::Witness` (FR-070), and IR's copy is deleted.
- **Sibling records**: ADR-011 (#209) and ADR-012 (#210), as amended by the
  #212 rulings (2026-09-19) in FSL PR #246. Section and item citations below
  refer to those texts.

Sibling Layer 1 tickets are authored in parallel. #209 decides stages, stage
order and the crate/module DAG. #210 decides family contracts and capability
selection. #222 decides boundedness. agent-ix/filament-specification#134 decides
the capability vocabulary and wire spelling, and #229 aligns FSL's specification
to it. Where this record needs one of their decisions it writes "decided in
#NNN" and lists the question in §8.

A #209, #210, #222 or #229
decision that contradicts a §3 cell reopens that cell and no other.

## Decision

Item ids `R-`, `O-`, `T-`, `C-`, `S-`, `QC-`, `TK-`, `Q209-`, `Q210-`, `Q222-`,
`Q229-` and `OQ-` are local to this record. Other artifacts cite them as
`ADR-013 O-nn`, the same form ADR-010 uses for its `OBS-` and `DA-` ids.

### 1. Ownership rules

| ID | Rule |
| --- | --- |
| R-01 | Every concept in §3 has exactly one canonical owner per layer: one repository, one stage and one public type. A layer is a repository, or, inside FSL, the pair (production stage, consumption stage) a §3 row names: a type produced at one stage and resolved at the next (O-11, O-12) has one owner per stage. Where a §3 object names two layers (for example clause in FSL and obligation in CG), each layer's type is listed with its owner, and the types are joined by a named conversion in §4. Lane-private types (§6) are outside this rule and fall under R-09. |
| R-02 | A normative cross-repository wire is authored in FSpec. The producing and consuming repositories implement it and never extend it locally. A missing wire member is an FSpec change (§8 QC table), not a local field. A Rust API that one repository links from another (IR types used by CG) is owned by the defining repository; its serialized form, where one exists, is an FSpec contract. |
| R-03 | FSL-internal compiler representations are FSL-owned. Contract IR, Runtime and Codegen keep a local representation only where §4 names the conversion and its test. |
| R-04 | Identity equality is one of four kinds (§2). Each §3 object names its kind or states that it is not an identity. Two identities of different §3 objects are unequal whatever their components. |
| R-05 | No consumer derives semantic identity from display text, diagnostic text, rendering, registration order, or the index of an item in a collection whose order no declaration defines (for example a hash-map iteration, a parse-result vector or a transcript's row order). A position is identity only where a declaration defines it (a tuple position, a parameter position). An encoding order, such as Kani's `concrete_vals` rows, is resolved only by joining it with a declared schema that names every position. |
| R-06 | A name is an authored identifier or qualified name of a declaration. After a package's check stage no consumer of that package resolves a name. The checker resolves names to checked node ids, and a later stage selects by node id. An importing package's checker resolving a library export by FR-322 `declaration.qualified_name` is that package's own check stage. Contract-defined keys (operation identities, node tags, semantic forms, catalog codes, capability wire strings) are lexical keys, not names. The replay executor key is a typed `QualifiedName` resolved against the recompiled package's declarations (OQ-5 ruling); that lookup, at ADR-011 E9, is the one exception to this rule. Amended by ADR-017 PF-3: the exception is the layer-6 entry selection (FR-100, FR-109, FR-115, FR-116), resolved once to a `NodeKey` and, at E9, checked against the packet's identities. |
| R-07 | A conversion is total over its admitted input: for a wire source, the values that pass the source contract's reader and schema; for an in-memory source, every value its type can construct. It refuses everything else with a typed cause and a catalog code. It drops no identity, provenance, version or bound. A target that cannot represent a source value refuses; it never truncates, rounds, defaults or approximates. |
| R-09 | A representation that §6 lists as lane-private carries no canonical authority. No conversion to or from a canonical type is defined for it, and no consumer added after this record is accepted uses it. Its deletion follows its lane's disposition, decided in #209. The #226 drift gate enforces the no-new-consumer rule; until it lands, the #216 and #219 gate walks check it by inspection (ADR-011 §3). |
| R-10 | Checked typestate is constructed only by the FSL S3 checker and the S4 link step over its output (O-15, T-1). Bytes read from any wire, including FSL's own emitted v2 package, never become checked typestate; a wire node id stays a `WireNodeId` (O-04). |

Evidence for the rules: R-10 and the typestate half of O-15 are shown by
`compile_fail` tests on every public constructor path (#213). R-05 and R-06 are
shown by adverse tests in #213 that change display text, diagnostic text and
collection order and assert unchanged identities, plus a static check in the
#226 drift gate that no post-check module calls a name-resolution function,
except the layer-6 `replay` lookup of the executor's `QualifiedName` at
ADR-011 E9, the one exception R-06 names.

### 2. Identity equality kinds

| Kind | Meaning | Example |
| --- | --- | --- |
| lexical | Equal iff the exact bytes or exact string are equal. No case folding, Unicode normalization or alias. | FR-201 domain labels, qualified-name identifiers, a witness transcript after admission (O-25) |
| declared | Equal iff the same declaration assigned it. The key is assigned by the declaring artifact, and its components compare lexically. | `DeclarationKey{package, node}` (FR-321-AC-3), a record field `(declaration, field)` |
| normalized | Equal iff the closed preimage values are structurally equal. The preimage is compared as a value, through its RFC 8785 JCS bytes where a byte form is needed, and is never hashed. | checked node key, `EffectiveId`, domain-package identity and version |
| semantic | Equal by meaning under a published law. | kernel `Value` equality under the FSpec operation catalog, `filament.op.ieee.numeric_equal` |

An identity and an integrity fingerprint are different things. An identity
says which thing a value is. Identities are compared by the kinds above, and
a normalized identity is never hashed. An integrity fingerprint is a SHA-256
digest of a value's canonical content bytes, encoded by the single RFC 8785
encoder below. It says only whether content held at an identity has changed
since it was first seen, so it cannot be compared in place of an identity,
cited, or used as a key. The temporal evaluator's content fingerprint of a
covered record sample (FR-993) is one integrity fingerprint FSL defines. The
other is the monitor checkpoint's (FR-643): a SHA-256 digest of the text of
each source the package was checked from, the libraries it imports included,
and of the canonical bytes of each domain package document, kept in the
`integrity` member of the state, apart from its identities. A record-sample position is identified by its index, and its fingerprint
lets FR-502 refuse a changed sample at that index. The fingerprint may
appear as an integrity member of a ledger's covered entry, which batch and
carried evaluation write and check the same way, and in carried state bytes
(FR-820, FR-643). It never appears as an identity or inside one, and never
in a report's verdict members. No report or ledger carries a sample's text
or value.

One RFC 8785 JCS implementation produces every RFC 8785 encoding: the
`filament-canonical` crate (`agent-ix/filament-canonical`; implementing ticket
PLAT-987). FSL encodes through it. IR's adoption (IR-274) and quoin's
(PLAT-989) are required. Every normalized identity
above and every lexical comparison over an RFC 8785 encoding (O-24, O-26,
O-27) encodes through it, in every repository that produces or reads one. It
orders object members by UTF-16 code unit itself, so its bytes do not depend
on how a JSON map type is backed or on any Cargo feature. Two RFC 8785
preimage schemas differ by their closed member lists, never by their
encoder. The FR-021 `NativePackageIdentity` (`filament.native.bound-package/v1`),
an identity over a typed-record encoding that was not RFC 8785, is removed
with its hash and its `canonical_identity` member (QSL-1260); the native
package's canonical content is compared by equality only.

### 3. Canonical owners

Each table gives: owner (repository and stage), implementing ticket, public type
and invariants, serialized authority and version, conversion directions with
loss and provenance rules, validation and diagnostics, and equality kind. Stage
names follow the #209 program flow (source, CST, parsed forms, checked graph,
linked/package form, backend IR, execution/proof, typed witness, replay), plus
the intake stage for domain packages. Where #213 or #231 creates a type, the
table states its invariants; §7 lists the #213 slice (S-1 to S-6) that builds
it.

#### O-01 Domain-package identity

| Field | Decision |
| --- | --- |
| Owner | FCD produces the semantic IR bytes. FSL `model::intake` is the only translation point (AD-016 intake boundary) and owns the identity at the intake stage. |
| Implementing ticket | #131 (FSL PR #200) wires intake to the existing `DomainPackageRef` on main; #213 S-2 then adds the single-selection rule below. |
| Public type | `filament-checked` `DomainPackageRef` (FR-321, FR-400): `identity`. Constructed only by intake after the document is read and its own identity equals the selection's. A package selects at most one domain package for an `identity`; a second selection of the same `identity` refuses at intake (§8 QC-5). |
| Serialized authority | FCD → FSL: the Semantic IR 2.0.0 schema, admitted under the FSpec FR-154 admission table. FSL → IR: FSpec FR-321; the model is recorded by its `model_root` node only (FSpec #510). |
| Conversions | FCD bytes → `DomainPackageRef` (intake only, C-01). `DomainPackageRef` → v2 `model_root` node (FSL emitter) → IR `CheckedDomainPackageRef` (read-only, C-17). No reverse conversion. |
| Validation and diagnostics | Intake refuses before name binding: a document whose own identity differs from the selection's `invalid_model_binding`/`wrong-model-selection`, duplicate identity (QC-5). |
| Equality | declared: `identity` compares lexically. `identity` is a label checked against the document's own identity at intake, so two refs with equal identity cannot both be admitted (QC-5). |

#### O-02 Checked-package identity (DA-03)

| Field | Decision |
| --- | --- |
| Owner | FSL, linked/package-form stage: the v2 emitter mints it, in layer-4 `package` (ADR-011 M-4). |
| Implementing ticket | #213 S-2 for the identity type; the v2 emitter itself (AD-016 WP6) is ADR-011 T-8 (M-4). |
| Public type | FSL package identity: the package's identity and version, read from a `CheckedPackage` by `value::package_identity`. Invariant: it is derived from a `CheckedPackage` and never accepted from a caller. |
| Serialized authority | FSpec FR-322: the wire members `package_id` and `identity_preimage` (FSL reads and writes the wire member as an opaque string); contract `filament.checked-package/v2`. |
| Conversions | `CheckedPackage` → `package_id` (FSL, one-way). Wire string → IR (read-only). A replay request names the package by its identity and version (the FSpec FR-323 `package_id` member is carried as an opaque string); the executor recompiles from the byte provision (O-26). An `import` names its library by identity alone (ADR-015 D-2). |
| Validation and diagnostics | IR reader refuses a mismatched `package_id` under FR-322 (IR TC-048). |
| Equality | normalized: identity and version compare for equality. |

`NativePackageIdentity` (native-v1, `native-checked-clauses/1`) is retired:
removed with its hash and its `canonical_identity` member (QSL-1260); the native
package's canonical content is compared by equality, with no identity value.

#### O-03 Model declaration identity (DA-01)

| Field | Decision |
| --- | --- |
| Owner | FSL, intake stage: `model::key` keeps the preimage encoding. The type lives in `filament-checked` (`agent-ix/filament-eval`, ADR-011 layer C). The domain package assigns the key; FSL never mints, renames or merges one (FR-321-AC-3). |
| Implementing ticket | #131 (FSL PR #200) lands native references as `ValueTypeRef::Native`; #213 S-2 reworks the key after #131 merges. |
| Public type | `filament_checked::key::DeclarationKey{package, node}` (`filament-checked`, ADR-011 layer C; FR-400), compared as the pair. It names declarations of a domain package only. The key has no version member; uniqueness across versions holds because O-01 admits one version per identity. A native type is not a declaration: native type references are `ValueTypeRef::Native(NativeValueType)` (AD-016). |
| Serialized authority | `model-effective-declaration.schema.json` `DeclarationKey`; v2 wire strings. |
| Conversions | FCD IR node identity → `DeclarationKey` (intake). `DeclarationKey` → checked node id by minting the node-identity preimage with `ModelOwner{identity, node}` (O-04, C-02). No reverse computation: a node id reaches its `DeclarationKey` only by lookup in the model correspondence the checker records (O-04), as O-08 does. |
| Validation and diagnostics | Intake refuses a `DeclarationKey` whose `package` is not a selected domain package. The pseudo-package form `DeclarationKey{package: "filament/native", …}` (ADR-010 OBS-006) is refused; a native reference resolves only as `ValueTypeRef::Native`, and it never shares the key space of a real package. #213 S-2 owns the adverse test for that refusal; #131 is asked to land it with PR #200. |
| Equality | declared. |

`linking::DeclarationKey` (native-v1 `RequirementRef` path) identifies native-v1
authored declarations and is lane-private (§6). Its canonical counterpart is the
checked node id (O-04), not `filament_checked::key::DeclarationKey`.

#### O-04 Checked node identity (DA-02)

| Field | Decision |
| --- | --- |
| Owner | FSL, check stage: the checker is the only minter (AD-016 arrow 1). The type lives in the `filament-exact` kernel (`NodeKey`, AD-016 kernel row). AD-016 also lists node ids in its Semantic identities row; this record follows the kernel row, and QC-17 reconciles the two rows. |
| Implementing ticket | #213 S-1. |
| Public type | `NodeKey`: the structural key of a node (its node-identity preimage: owner, declaration path, role, ordinal), a value compared by equality. Minting rule across crates: the kernel `NodeKey` has one public constructor, which takes the structural key. In FSL only `check` calls it, after building the node-identity preimage in FSL; the ADR-011 T-12 API-surface check (CG calls only the layer-6 `replay` facade, only `check` calls the `NodeKey` constructor, and only `model` calls the `EffectiveId` constructor) scans the FSL crates (its CG-role rule scans the CG checkout, for the replay-facade rule only); nothing scans RT, so that RT constructs no key is checked by inspection until a backend gate exists, and CG#89 and RT#56 are not that gate. RT may hold shared `NodeKey`s only inside `filament_exact::Value` and constructs none in non-test code (its library code and the CG-generated harness code it runs); CG holds none. The production source of the keys RT holds is an open owner question (ADR-012 §13.4 item 2). Both handle a node id read from the wire as a `WireNodeId`, and only FSL (E4 and the layer-6 `replay` facade) converts a `WireNodeId` to a `NodeKey`. RT runs inside harnesses CG generates from IR wire data, and ADR-012 keys RT's function lookup by `WireNodeId`, an id lookup, not name resolution (R-06). `NodeKey::from_bytes` (`value/node.rs:49`) is removed and `NodeKey::from_hex` (`value/node.rs:25`) is no longer public. A node id read from any wire is a `WireNodeId`: the opaque FSpec FR-322 node `id` string, defined in FSL F, compared lexically, and never a `NodeKey`. |
| Serialized authority | FSpec FR-322 node `id` (an FSpec wire member; FSL's `NodeKey` is a structural key with no hash, and the wire id is carried as an opaque `WireNodeId`); the preimage schema. |
| Conversions | preimage → `NodeKey` (checker). `DeclarationKey` → `NodeKey` through the `ModelOwner` preimage, recorded by the checker as the package's model correspondence (C-02). Consumers read the correspondence from the `CheckedPackage`; the caller-supplied `object_keys` map (ADR-010 §4.2) has no canonical role. `NodeKey` → v2 wire string → IR `CheckedNodeId` (read-only). Every node id read from a wire (packet, replay request, import view) is a `WireNodeId`. It becomes a `NodeKey` only by lookup in an FSL checked package: for an import, at E3 in the dependency's checked graph and at E4 in its checked package, both compiled from its source (ADR-011 §1 S4 and E4/I2; ADR-015 D-5); for a packet or request, in the layer-6 `replay` facade at E9, in the package recompiled from source (O-26). `ImportView` holds the structural keys of a package's exports as data (T-3), so R-10 holds. |
| Validation and diagnostics | IR reader refuses a node id outside the domain or a duplicate id (FR-322). Vectors: FSpec node-identity vectors for definition owners; model-owned vectors are QC-3. |
| Equality | normalized. Node keys are the node-identity preimage compared by equality: equal keys name one node identity. A key need not read the node's whole body (a declared node's path is its declaration path, FSpec FR-322; a refinement node's path does not read its rows, FSpec FR-375), so equal keys do not by themselves mean equal nodes: two checked packages may hold unequal nodes under one key, as a refinement does when only a row differs (FR-135). Each source occurrence of a node is keyed by (node id, role, ordinal) (O-07). Owner scope (QC-18): the preimage names the node's owner, not a `package_id`, so the preimage stays acyclic. A source-declared node's owner is `SourceOwner{kind: "source", authority, identity}` of its declaring source, and a definition-declared node's is `DefinitionOwner{kind: "definition", authority, identity}`; this covers the record, tuple and function nodes FSL compiles from source. A `ModelOwner` node's owner is the domain package's `DomainPackageRef` identity plus the IR node identity, with no version (FSpec FR-322-AC-28): the model is recorded by its `model_root` node only (FSpec #510), so a change of a domain package that leaves a node's content unchanged keeps its model-owned node ids. Revisions are not in the preimage, so an unchanged declaration keeps its node id across revisions of its source. A node's FR-322 `declaration` is package-local: it contributes its qualified name to the content key and carries no package. A declared node (a record, tuple, enum, dimension or unit type, or a function) carries its owner, so packages of one owner that declare the same structure under the same qualified name share its id, and a different owner or a different qualified name gives a different id. A builtin or anonymous type node (a builtin `scalar_type`, a `bounded_domain` such as `Int[0, 9]`, or an anonymous `composite_type`) has no owner and is keyed by content alone, so it shares one id across packages (OQ-G). Equal `NodeKey`s of declared nodes therefore never cross owners. Neither the source grammar nor the v2 wire carries a package name, and every owner component is recoverable at replay from the request and the sources it names (QC-1). Within one check and one replay, the I2 rules admit one `package_id` per owner, so two revisions of one owner never meet in one check. FSpec's `proposals/checked-package-v2/README.md` and `node-identity-preimage.schema.json` publish the owner member for nominal enum, dimension and unit nodes. Every other node whose body holds no application, including builtin and anonymous type nodes, declared record, tuple and function nodes, value nodes and parameter nodes, is keyed by FSL's proposed `filament.structural-node/v1` preimage, which carries the owner of a declared node and none otherwise (FR-092). A model-owned node, the `model` or `relation` node of a domain package declaration or a clause function synthesized from a domain package clause, carries `ModelOwner` and a `null` `declaration` on that preimage; `Reference<T>`, `Population<T>[N]` and compound-unit quantity types are anonymous structural nodes, and a declared unit's quantity type is the unit's nominal node (FR-094; QC-25, QC-26). A function node references its body's root expression node, so its body holds no application, and every application node is an undeclared `expression` keyed by `filament.application-node/v1` with no owner (FR-093). FSL conforms to FSpec's arm once FSpec publishes one (QC-18, QC-24; implemented in #384). A cross-package reference is a structural `NodeKey` whose `package` component names the dependency (T-3). A package is identified by its `LibraryName` alone, not by the node key. |

#### O-05 Effective declaration identity (ADR-010 OBS-018)

| Field | Decision |
| --- | --- |
| Owner | FSL `model`, model-normalization step of the check stage. |
| Implementing ticket | #213 S-2, after QC-2 and QC-15. |
| Public type | `EffectiveId`: the structural key of an `EffectiveDeclaration` (original `DeclarationKey` plus derivation facts), compared by equality. It is a kernel type (QC-15) with one public constructor that takes that key. In FSL only `model` calls it, after building the `EffectiveDeclaration` preimage, so the kernel never depends on `model`. The ADR-011 T-12 API-surface check (CG calls only the layer-6 `replay` facade, only `check` calls the `NodeKey` constructor, and only `model` calls the `EffectiveId` constructor) scans the FSL crates and fails any other FSL caller; nothing scans RT or CG for it, so a backend's compliance is checked by inspection until a backend gate exists. |
| Serialized authority | `model-effective-declaration.schema.json` and its vectors (FSpec TC-195); it adds no v2 wire member (checked-package-v2 README). |
| Conversions | None to or from `NodeKey`. FR-143 makes the `type` component of a `Reference<T>` value an effective-declaration identity. That component is therefore typed as `EffectiveId`, not `NodeKey`, so no byte transfer between the two domains exists. Because the kernel `Value` holds references, `EffectiveId`, `UniverseId` and `ObjectId` are kernel component types of `Value` (QC-15). `UniverseId` carries the structural key of the universe (the sorted effective keys of its object types) that `model` builds, and `ObjectId` carries the authored object identity (OQ-C ruling, below). |
| Validation and diagnostics | A reference whose type component is not an `EffectiveId` of the bound universe refuses at value admission. |
| Equality | normalized. |

This decides OBS-018: `NODE_KEY_DOMAIN` holds for node ids, FR-143 holds for
reference type components, and the `EffectiveId` ↔ `NodeKey` transfers at
`value/model_query.rs:108,123,155` have no canonical role.

Reference identity components (OQ-C and OQ-E rulings). A `Reference<T>`
value's identity is the FSpec FR-204 triple (universe, type, object), whose
components, universe definition and canonical key bytes
`ix://agent-ix/filament-specification/proposals/filament-v1/definitions/model-complete.md`
defines ("Object universe" and "Reference identity key"; FSpec FR-144
`Reference<T>` row and FR-144-AC-11). This record decides only which types
carry them and who computes them:

- **Universe.** `UniverseId`, carrying the universe's structural key (the sorted
  effective keys of the component's object types). FSL `model` builds one per connected component of
  the object-type supertype graph, so a model with two disconnected
  components has two universes.
- **Type.** `EffectiveId` (O-05).
- **Object.** `ObjectId`, carrying the authored object identity (FSpec
  FR-204; non-empty per FSpec FR-035) as its exact UTF-8 bytes. It is
  compared as that string.

In the code, `model` builds one universe per model over every root type
(`fsl-semantics-model/src/model/normalize.rs:1819-1832`) and types its identity as `EffectiveId`
(`fsl-semantics/src/model/population.rs:389`, `:501`), and the kernel's `UniverseId` and
`ObjectId` hold 32-byte values today (`filament-exact/src/identity.rs:105-119`);
the code change makes them the structural key and the authored string.

#### O-06 Member identity

| Field | Decision |
| --- | --- |
| Owner | FSL, check stage (the checker resolves every member). |
| Implementing ticket | #213 S-2. |
| Public type | One closed member type mirroring the v2 `OperationMember` union: `field{declaration, name}`, `position{declaration, position}`, `element{declaration}`, `relationship_end{declaration, name}`, `operation{declaration, name}`, `type_argument{declaration}`, `profile_operator{operator}`. `declaration` is a `NodeKey`, unique across owners (O-04); a reference into another package is a structural `NodeKey` carrying that package's name (T-3). The kernel carries a member only as an opaque `MemberId` structural key (QC-15). |
| Serialized authority | FSpec FR-322 and the preimage schema `OperationMember`. |
| Conversions | Checked member → v2 wire member (total over the union, C-18). A projection, navigation or dispatched call never resolves a member by search (FR-322). |
| Validation and diagnostics | FR-322 refusal order (`operation-member-mismatch`, `operator-ineligible`/`ill_typed`). |
| Equality | declared: (declaring node id, identifier or declared position). For a model `field` or `operation` member, the declaring node is the model node of the receiver's static object type, which exposes the member, even when a supertype declares it (FR-094). |

#### O-07 Source occurrence identity

| Field | Decision |
| --- | --- |
| Owner | FSL, check stage (binding source regions to a node). FSL is the only minter (AD-016). |
| Implementing ticket | #213 S-4. |
| Public type | An occurrence is keyed by (checked node id, `role`, `ordinal`), exactly the FR-322 `source_map` key. It carries one or more regions; each region is (`RawSourceRef`, byte start, byte end), where `RawSourceRef` names the source document by authority and identity alone. Every node has at least one occurrence (FR-322). |
| Serialized authority | v2 `source_map` entries (`SourceMapEntry`: `node_id`, `role`, `ordinal`, `regions`; FR-322). |
| Conversions | node id → occurrences through the package source map (O-12, C-14). Occurrences are excluded from the node-identity and package-identity preimages (FR-322 `identity_projection`). The clause, application and function forms of O-09 carry their subject occurrence key as a record field; the per-step record form excludes its occurrence key from content identity. No form includes regions. The occurrence key (node id, role, ordinal) of the failing node is carried in the counterexample packet (O-25, QC-8), and ADR-011 E9 resolves spans by it. Remaining work: agent-ix/filament-specification#141. |
| Validation and diagnostics | IR refuses a source-map entry naming an unknown node. On a refinement owner, FR-322-AC-88 through AC-91 require the declaration occurrence, require generated occurrences only when the refinement is proof-eligible, and refuse invalid generated keys or regions as `invalid_package`/`invalid-value`. |
| Equality | lexical over (node id, role, ordinal). |

For an FSV `StepSimulationRecord`, the occurrence key names the owning checked
`relation`/`refinement` node, with role `generated`; the record does not mint a
second checked node id. Only a proof-eligible refinement carries these
generated occurrences. FR-322 defines proof eligibility as no hidden field,
history field, or `any` step target; an ineligible refinement carries only its
`declaration` occurrence (FR-322-AC-91). The initial record has ordinal 0. A step record for
zero-based row `i` has ordinal `i + 1`, where `i` is the row's position in the
refinement's FR-375 `steps` total order (FR-375-AC-19), not its source order.
For a protocol subject, FSpec FR-375-AC-19 places `memory` rows after rows
that name a declaration, then breaks ties by the UTF-8 bytes of the alias-free
step-class spelling. These positions, not source order, determine the row
ordinals; a source permutation cannot change a record's key.
FSpec FR-322-AC-88 through AC-91 authorize and validate these owner-node
occurrences. FR-322-AC-87 separately covers a node derived from a step row;
its ordinal counts derived nodes, so its row index differs from this proof
obligation index. The O-07 occurrence key is assigned and carried as a locator, but is not
a member of the per-step record content identity in O-09. Each generated
occurrence has a `source_map` entry: `Initial` names the refinement declaration
region, and `Step` names its corresponding authored step-row region. Those
regions are location evidence and are excluded from that identity. CG refuses
an unknown selected refinement, an out-of-range step row, or a role/ordinal
that disagrees with this mapping as O-09 specifies; it does not silently
reassign an ordinal. IR reads the `source_map` under FR-322's validation rule.

#### O-08 Frame identity

| Field | Decision |
| --- | --- |
| Owner | FSL, check stage. Frame semantics belong to the frame family (decided in #210). |
| Implementing ticket | #213 S-3 for the identity; frame semantics follow #210. |
| Public type | The checked node id of the `state` node with `semantic_form: "frame"`. Its subject is the FR-340 `modifies`/`creates`/`deletes` sets of `NodeKey`s of `relation`/`model` nodes; each resolves to its `DeclarationKey` through the model correspondence (O-04). Amended (FR-105, STD-111): a `modifies` entry naming a field member is the pair (declaring `object_type` node, member name), as O-06 names every model member, and resolves by that node's `DeclarationKey` and the name. Amended by ADR-017 PF-5: at S3 the frame is `CheckedOperationFrame{operation, anchor, frame, frame_origin}` with subject `OperationEffect`; at S4 the `state`/`frame` node. |
| Serialized authority | FSpec FR-340 and the v2 frame body shape. |
| Conversions | Checked frame → v2 frame node (total). IR frame lowering is IR-owned (AD-016, agent-ix/filament-contract-ir#109). |
| Validation and diagnostics | FR-340 refusals; runtime frame violation `frame_violation`/`unauthorized-change`. |
| Equality | normalized (node id). Subject sets compare as sets of node ids. |

#### O-09 Clause and obligation identity

| Field | Decision |
| --- | --- |
| Owner | Clause: FSL, check stage. Obligation: CG, backend-IR stage (AD-016 arrow 5), except FSL issues the function-contract and operation-frame identities at `call_site`. |
| Implementing ticket | Clause: #213 S-3. Obligation: CG conformance work with no ticket (§7). #231 carries the obligation identity in its envelopes. The function-contract subject members (function node id and `declaration` occurrence key) reach CG through FR-121's `FunctionSite` (Linear QSL-352). |
| Public type | Clause: the checked node id of the `claim`, `temporal`, `protocol` or `state`/`state_clause` node (the last added, FR-105; one node per distinct clause, one `claim` occurrence per declaration). Obligation: a structural identity over its content. One clause yields one obligation per CG `ObligationKind` it requests, so an obligation is identified by the structural 3-tuple `ObligationIdentity { node: NodeKey, model: Option<ModelIdentity>, ordinal: u32 }` (FR-201, AD-016), compared by equality (its RFC 8785 bytes where a byte form is needed): the node key (the clause or function node), the model identity and the ordinal. The obligation kind, the `arguments` (each a parameter node id and its declared domain) and the occurrence key (O-07, QC-8) are record fields of the obligation record, compared field by field at CG equality; they are not part of the identity tuple. The source span is excluded (QC-14). CG builds this tuple for its clause and application obligations. FSL issues the function-contract and operation-frame tuples from its selected checked sites. The clause node id alone identifies the clause only. An operation-application item (FR-062 "Requirement records of a value function") is identified the same way with the application node id as the node key and the application's own occurrence key as a record field in place of the clause's, so two occurrences of one application node, with their own result bounds, are two obligations. Obligations that share a node key and model identity are kept apart by the ordinal the producer assigns per (node, model) (FR-201, AD-016); the obligation kind and the occurrence key are record fields, not identity members. A function contract (the function path: `call_site` over a `QualifiedName`, FR-121, and `replay`, FR-098) is identified the same way with the checked function declaration's node id (`node_tag` `function`, FR-092) as the node key and that node's one `declaration` occurrence key (function node id, `declaration`, 0) as a record field in place of the clause's; `arguments` are the function's parameters. The contract is the whole function: on every argument vector within the declared per-argument domains of `arguments`, a `Boolean`-result function returns `true`, and a counterexample is an argument vector on which it does not (FR-098 settles its replay against the verdict `violation`). A function therefore yields one obligation per CG `ObligationKind` it requests, not one per conjunct of its body, because the replay request selects the whole function by `QualifiedName` and settles one verdict for it (O-26). These three subject kinds need no separate tag: a function node is keyed over a preimage carrying `node_tag` `function` and its `declaration` (FR-092), so its id never equals a clause or application node id, and its occurrence role `declaration` differs from a clause's `claim` and an application's `expression`. The per-step record form below is a fourth subject kind and has an explicit `subject_kind` tag. A process provider's counterexample is a fifth subject kind, tagged `subject_kind` `process-provider`; its preimage is FSL FR-290's, and FSL computes it ("Who computes it"). A function-value parity claim (FR-357, function level) is a sixth subject kind, tagged `subject_kind` `function-value-parity`; its preimage is FSL FR-484's (the function node id, its `declaration` occurrence role and ordinal, and one `{parameter, position, type}` entry per declared parameter in declared order, with no obligation kind), and FSL computes it. Node ids and occurrence keys are content and carry no version, revision or tool identity. An edit that leaves the function unchanged (its owner, name, parameters, result type and body, with every node they reference) leaves its node id and its `declaration` occurrence key both unchanged, so its obligation identity and its record fields are unchanged; a source edit elsewhere in the unit, such as a comment, changes none of them. `arguments` are `Vec<ObligationBinding>` ascending by identifier (AD-016 arrow 5), each naming its parameter node id and declared per-argument domain. The harness argument order equals `arguments` order, so witness decode depends on this order (O-25); the join from decoded values to parameters is by node id. A parity claim is identified the same way, by one preimage that covers both an operator-parity claim (FR-357) and a composite equality claim (FR-358). The claim is an application of an operator (the integer operators of FR-357, or composite `Equal` or `NotEqual`); the subject is the application node id as the node key (identity) and that node's own occurrence key (the application's `expression` role) as a record field in place of the clause's, never the enclosing function, so two applications in one function are two obligations. `arguments` are one entry per operand position, in operand order, each `{operand, position, domain}`. The full preimage, its encoding and a worked example are under *O-09 parity preimage* below. |
| Serialized authority | Clause: FR-322. Obligation (QC-14, landed by agent-ix/filament-specification#140; the clause occurrence key is QC-8's): the structural identity above, which CG builds for its clause and application obligations and FSL issues for selected function contracts and operation frames. It travels as the FSpec FR-323 `obligation_identity` envelope member (an FSpec wire member; FSL's own identity carries no hash). `source_span` stays outside every identity preimage; the occurrence key of a clause, application or function is a record field of the obligation record, never part of the identity tuple and never its regions (O-07), while per-step record content identity excludes both occurrence key and regions. |
| Conversions | clause node id → obligation identity (CG, C-19: adds the model identity and ordinal; the kind and arguments are record fields; no re-mint of the clause id). The selected `FunctionSite` issues its function-contract obligation identity as `(function node, None, 0)` at its `declaration` occurrence. The selected `OperationSite` issues its operation-frame identity as `(frame node, selected model package identity, frame occurrence ordinal)`. CG carries these exact values unchanged, and kind and arguments remain separate record fields. |
| Validation and diagnostics | CG negotiation settles one disposition per `request_index` (AD-016 terminal-disposition rule). |
| Equality | normalized for both. |

For a per-step protocol subject, the subject is the checked
`relation`/`refinement` node. The record content identity preimage consists
only of an RFC 8785 object with exactly two members: `subject_kind` is the
string `protocol-refinement-step`, and `record` is FSV's canonical
`StepSimulationRecord` object with all three members `refinement`,
`obligation`, and `hypotheses`. CG compares these canonical bytes under O-09.
The O-07 occurrence key is carried separately
and excluded from this identity. Neither a CG proof-kind nor a CG
obligation-kind field is a member; those are CG packet concerns. The
`refinement` member
must equal the owning node key. `obligation` is `Initial` for ordinal 0, or
`Step { row: i }` for ordinal `i + 1`; `i` is a zero-based index in the
FR-375 `steps` total order; for an eligible refinement FR-468 assigns one
step query and one certificate step part to each such row. `hypotheses` are
supplied by FSL in FR-146's ascending node-key order without duplicates;
CG preserves that order and does no sorting or deduplication. Changing any of
these members, including only
the hypothesis list, changes the obligation identity; source regions and
`source_span` do not. A package refuses an out-of-range step row or a repeated
`(refinement, obligation)` pair, even if the repeated records differ in
`hypotheses`. CG refuses these at harness setup with `InvalidIdentity` and a
typed cause naming the invalid row or duplicate pair; it yields no harness or
proof-credit identity. The IR reader independently refuses a malformed
refinement-owner occurrence or `source_map` pair with FR-322's
`invalid_package`/`invalid-value` code and cause. CG
also refuses a mismatched owner or role/ordinal with `InvalidIdentity` before
building the identity. CG builds the obligation identity through
§2's one encoder; FSL supplies the checked owner, occurrence, and FSV record
without inventing another record type or node id. CG FR-015-AC-120 through
AC-122 specify its acceptance and refusal obligations.

##### O-09 parity preimage

*Encoding.* Every object is encoded by §2's one encoder, so its members sort by UTF-16 code units of the member name. The preimage is an object with the members `arguments`, `node` (lowercase hex of the application node id), `obligation_kind` (the CG `ObligationKind` wire string) and `occurrence_key` (`{ordinal, role}`, `ordinal` a JSON integer). A position, an ordinal and a path element are JSON integers; every integer that can exceed 2^53 (an integer bound, a cardinality or depth maximum) is a decimal string, and the encoder refuses a JSON integer beyond 2^53 (the claim then refuses, never hashes). Node ids are lowercase hex strings of 64 digits.

*Operand identity.* `operand` is a tagged object with the member `tag`. `{"tag": "graph_child", "node_id"}` is an operand that is a graph node, the application's child at that position. `{"tag": "inline_literal", "node_id", "occurrence_key", "position"}` is an IR v2 inline literal, which has no node id of its own: `node_id` is the application's, `occurrence_key` is the application's `{ordinal, role}` and `position` is the operand's position ordinal.

*Domain.* `domain` is a tagged object with the member `tag`, which names the kind of operand:
- `{"tag": "range", "lower", "upper"}`: a scalar operand's inclusive integer range, both bounds decimal strings. An inline literal's range is the singleton (value, value), so two literals at different positions of one application have distinct identities.
- `{"tag": "bounds", "entries"}`: a composite operand's harness bounds. `entries` is the list of `{key, bound}`, one per `ProofBound` (`fsl_foundation::bound`, ADR-014 B-4), ascending by the bytes of the RFC 8785 encoding of `key` (which is ASCII, so the order is the UTF-16 code-unit order the encoder itself uses), with no two entries having an equal `key`. The order is the encoded text's, so a path `[0, 0]` sorts before `[0]` (`,` is below `]`) and `[10]` before `[2]`; it is not `DomainKey`'s derived `Ord`.
  - A composite operand with no declared maximum (a collection with no maximum, or a recursive type) has the bounds the harness actually drew on its positions: its `entries` hold the drawn cardinality or depth, so two drawn maxima are two obligations. A declared domain the request substitutes for it (ADR-014 B-4) does not change the identity; the drawn bounds do.
  - A composite operand that is a literal (a record or collection literal in the application's source) is a graph node of its own, so its operand is `graph_child` with that node's id, and its domain is the empty `bounds`, `{"tag": "bounds", "entries": []}`. A composite has no `range` singleton and the domain gains no tag: the literal's content-addressed node id already binds its value, and it names no free position, so the empty list loses no information. An integer literal the checker wraps in a `numeric.narrow` application (an equality against a bounded peer such as `x: Int[0, 9]` in `x == 1`) is likewise an application operand: the operand is `graph_child` with the narrow node's id and the empty `bounds` domain. Only an unwrapped integer literal operand is `inline_literal` with the singleton `range`. An inline literal that is not an integer is outside the identity (`inline_literal` is the integer literal of FR-357), and FSL refuses it `ScalarIdentity::NotInlineLiteral`.

*Key.* `key` is a `DomainKey` (`filament_semantic_value::bound::DomainKey`) as a tagged object: `{"tag": "node", "node_id", "path"}` for `DomainKey::Node { node, path }`, `node_id` the node's hex and `path` the child-index path as an array of JSON integers (each a `u32`, empty for the node itself); and `{"tag": "population", "member_type", "ordinal"}` for `DomainKey::Population { member_type, ordinal }`, `member_type` hex and `ordinal` a JSON integer.

*Bound.* `bound` is a `FiniteBound` as a tagged object, one tag per kind: `{"tag": "cardinality", "maximum"}` (`maximum` a decimal string, the counts `0..=maximum`); `{"tag": "integer_range", "lower", "upper"}` (decimal strings, `lower <= upper`); `{"tag": "depth", "maximum"}` (a decimal string, at least 1); and `{"tag": "variants", "variants"}` (FR-358: `variants` the non-empty array of the enum's variant member identifiers as strings, ascending by UTF-8 bytes, with no duplicates).

*Worked example.* A record parameter `P` (node id `11` repeated 32 times) with one `Sequence` of `Int[0, 9]` field, as operand 0 of an `Equal` application, harness bounds cardinality maximum 3 at path `[0]` and the element range `[0, 9]` at path `[0, 0]`. Its argument entry in canonical form is
`{"domain":{"entries":[{"bound":{"lower":"0","tag":"integer_range","upper":"9"},"key":{"node_id":"1111111111111111111111111111111111111111111111111111111111111111","path":[0,0],"tag":"node"}},{"bound":{"maximum":"3","tag":"cardinality"},"key":{"node_id":"1111111111111111111111111111111111111111111111111111111111111111","path":[0],"tag":"node"}}],"tag":"bounds"},"operand":{"node_id":"1111111111111111111111111111111111111111111111111111111111111111","tag":"graph_child"},"position":0}`
and the identity is that entry's tuple, compared by equality.

*Who computes it.* FSL builds the structural identity for parity claims, for a function-value parity claim and for a process provider's counterexample. For a function-value parity claim FSL builds the identity from FR-484's preimage at `call_site` (`FunctionSite.value_parity`), carries it unchanged when `replay_value_parity` replays the claim; the request carries the identity alone, so no extra preimage member is read from it. A process item has no CG obligation (ADR-029 PV-4 ruling 3), so FSL mints its identity from FR-290's `process-provider` preimage, which carries an explicit `subject_kind` tag and follows this section's encoding rules. For an operator-parity claim (FR-357) and a composite parity claim (FR-358) FSL carries the request's `obligation_identity` unchanged and recomputes none. FSL checks the preimage against the recompiled package (FR-357): the occurrence key is one of the node's occurrences, each `graph_child` operand is the node's argument at its position, and each `inline_literal` operand is an inline integer literal there whose value and singleton range are the operand's; a mismatch refuses `ScalarIdentity` (`invalid-request`) with its own typed cause, so a well-formed but invented preimage never passes. On clause and application-item paths of a CG obligation the identity stays opaque to FSL: the caller builds it from the owning obligation's preimage, and FSL carries it unchanged. For a selected function contract or operation frame, `call_site` issues the structural identity from the checked node, owning model where applicable, and occurrence ordinal; CG carries that value unchanged, without a second mint.

#### O-10 Clause kind (DA-08, DA-17)

| Field | Decision |
| --- | --- |
| Owner | FSL, check stage: the checked clause kind in the layer-3 `check` core (ADR-011 M-5). Each downstream layer owns its own kind enum (AD-016 Shared-type strategy). |
| Implementing ticket | #213 S-3 for FSL; each downstream mapping is its layer's work (§7). |
| Public type | One closed checked clause-kind enum in the layer-3 `check` core. `syntax::ClauseKind` (native-v1) is lane-private (§6). |
| Serialized authority | v2 `node_tag` and `semantic_form` strings plus the clause operation identities (`filament.op.temporal.clause`, `filament.op.claim.clause`, `filament.op.protocol.control`, `filament.op.state.transition`, and `filament.op.state.clause` with its kind member for the state clause kinds, added and STD-111). `StateTransition` spells (`state`, `transition`); (`state`, `frame`) is a frame and spells no clause kind (FR-088-AC-4, as amended). |
| Conversions | FSL checked kind → v2 strings (FSL, total). v2 → IR `ClauseKind` (6 kinds; IR, total `From`, no `_` arm, C-05). IR `ClauseKind` → RT observation kind (RT, C-06). IR → CG obligation kind (CG, exhaustive, C-20). These are the layer-owned representations AD-016's Shared-type strategy names; each has one owner and a named mapping, so DA-17 is explained, not duplicated. |
| Validation and diagnostics | Wire-string totality tests in both directions; mutation tests on each mapping. |
| Equality | lexical on the wire string. A layer enum value is equal to another iff their wire strings are equal. |

This answers ADR-012 §13.2 Q2 for seam S5. The canonical clause kind is the FSL
checked clause kind in the layer-3 `check` core; `syntax::ClauseKind` is
lane-private and gains no variant. IR `ClauseKind`, the RT observation kind and
the CG obligation kind are layer-owned representations, not canonical. Totality:
FSL → v2 strings, v2 → IR (C-05) and IR → CG (C-20) are total with no `_` arm.
IR → RT (C-06) is total with refusal: each IR kind maps to one RT kind or
refuses with a typed cause, and the mapping table is RT's decision, fixed in its
C-06 test. A new clause kind (for example `Frame`, `ScopedAnchor`) is added
first to the FSL checked kind and its v2 spelling in FSpec, then to each layer's
enum, and each mapping fails to compile until it has an arm.

#### O-11 Qualified names (DA-18)

| Field | Decision |
| --- | --- |
| Owner | FSL, parsed-forms stage produces them; check stage resolves them. |
| Implementing ticket | #213 S-3. |
| Public type | A qualified name is a non-empty sequence of identifiers (`QualifiedName` in the preimage schema). It is a declared component of an identity preimage, not an identity. |
| Serialized authority | Preimage schema `Identifier` and `QualifiedName`; FR-322 `declaration.qualified_name`. |
| Conversions | name → node id by the checker only (R-06). No name → identity lookup exists after the check stage. The replay executor's selection key, `function: &str` in AD-016 arrow 7, is a typed `QualifiedName` (O-11, OQ-5 ruling), resolved against the recompiled package's declarations, never a bare string. `ir::SymbolName` in native-v1 is lane-private (§6). |
| Validation and diagnostics | Unresolved or ambiguous names refuse at check with a catalog code. |
| Equality | lexical over the identifier sequence. |

#### O-12 Source locations and provenance (DA-13)

| Field | Decision |
| --- | --- |
| Owner | FSL, source and check stages. FSL is the only span minter (AD-016). |
| Implementing ticket | #213 S-4 for the source map and `Locus` (landed, #399); #213 S-4b for the source reference of a source FSL reads itself, the `LocatedSpan` replacement and C-21. |
| Public type | One package source map keyed by the O-07 occurrence key, whose regions carry `RawSourceRef` document identity. A source FSL reads itself carries the `RawSourceRef` its caller names: the caller supplies the authority and identity, and S0 adds nothing to it (FR-001). `LocatedSpan` (`fsl-foundation/src/source.rs`) is replaced by the O-07 region type (`SourceRegion`), which carries the `RawSourceRef`; #213 S-4b makes that change. The kernel `Origin`/`Location` is a location tag that names a node id and occurrence key and carries no bytes. `source_map::SourceMap` maps embedded-body bytes to document bytes; it is a source-stage helper whose output feeds the node-keyed map (C-21), and it is not a provenance authority (OBS-021). CST spans (`LosslessCst`) are source-stage inputs to `SourceRegion`. |
| Serialized authority | v2 `source_map` (FR-322). |
| Conversions | FCD `Locus` → region (intake only). Body span → document span (source stage, C-21). `filament_semantic_value::location::ExpressionLocation` → region of the unit the declaration was read from, through the S2 form spans (S3 and S6a, FR-096); a position in a tree not read from a unit has no region. Occurrence key → regions at replay through the occurrence-key-keyed source map (O-07) in v2 (AD-016 arrow 7, C-14). RT reports the tag it is handed and computes none. No layer re-mints a span. |
| Validation and diagnostics | A tag naming no node in the package refuses at replay. A diagnostic names its position by the foundation `Locus` (T-5). |
| Equality | lexical over (`RawSourceRef` authority and identity, byte start, byte end) for a region. |

IR `SourceSpan` used in native-v1 and the native-v1 `LocatedSpan` rendering
are lane-private (§6). Native-v1 admits source through the F `Source`.

#### O-13 Semantic values, exact kernel and rational semantics (DA-06, DA-07, DA-16)

| Field | Decision |
| --- | --- |
| Owner | `filament-exact` kernel crate in the FSL repository (AD-016 Owner decision 2), execution stage. Consumers: FSL evaluator, RT host ABI, and CG oracles for kernel types only. A CG oracle never computes its expectation with the kernel operation under proof, or with a kernel helper that operation calls (ADR-011 §2.3 rule 8). The expectation for a kernel operation is derived from the FSpec operation vectors or a checked-in specification model that calls no `filament-exact` operation. AD-016 arrow 4 and its crate-table line 406 are stale here. Remaining work: agent-ix/filament-specification#141. |
| Implementing ticket | #213 S-1 for the FSL side. RT and CG adoption (AD-016 WP5a, WP5b) is TK-03: agent-ix/filament-contract-runtime#56 and agent-ix/filament-contract-codegen#89. |
| Public type | Kernel `Value`, `Undefined` and their operations. `Integer` is unbounded. Rational operations follow the `filament.op.rational.*` catalog entries and the FSpec complete-value vectors; that is the only rational semantics. |
| Population | Closes the AD-016 kernel-row gap: `ValueType::Population(u64)` had live `Value::Population` inhabitants (constructed at `fsl-semantics/src/model/population.rs:624` `admit_binding` and `:1097` `admit_invocation`; consumed at `fsl-eval/src/value/expression/evaluate.rs:921` and `:934`; type-checked at `src/value/expression/mod.rs:171` (formerly
`src/value/composite.rs:104`, before `ValueType`/`Value` became
`filament_exact`'s own kernel types)) with no kernel `Value` variant to pair it with. Kernel `Value` gains a `Population` variant carrying an opaque `PopulationId`: a structural-key newtype (QC-21) with one public constructor from that key, exactly like `VariantId`/`MemberId`. Only FSL `model` calls that constructor, exactly as O-05 states for `EffectiveId`'s constructor; ADR-011 T-12's API-surface check enforces both. `PopulationBinding` -- admission, membership, and the `allInstances`/`lookup` closure state -- stays a layer-3 FSL `model` type (`model::population`); the kernel imports nothing from `model`, so K → `model` → K does not open. FSL `model` computes a population's `PopulationId` exactly as FR-201 "Structural identities" defines it: the `NodeId` of the `relation`/`population` node that carries the declared population (FR-322 "Population references"). The binding, its anchor, its declared maximum, its member set and its admission role are not components, so every admission of one declared population shares one `PopulationId`. `model` records the `PopulationId → PopulationBinding` correspondence as it admits each binding; the evaluator, given a `Value::Population(PopulationId)`, resolves the `PopulationBinding` by lookup in that recorded correspondence -- never by carrying the binding inside the kernel value -- exactly as O-04's `NodeKey → DeclarationKey` lookup and O-05's `EffectiveId` lookup are resolved through a recorded correspondence rather than a payload. `ValueType::Population(u64)` (the declared maximum, unchanged) pairs with `Value::Population(PopulationId)` at the FSL layer: FSL `model`/the evaluator resolves the `PopulationId` to its `PopulationBinding` through the recorded correspondence, then compares that binding's declared maximum with the `u64`, the type-checking pairing `src/value/expression/mod.rs:171` performs (formerly `src/value/composite.rs:104`). The kernel, a leaf with no access to that correspondence, refuses every population pair: kernel `ValueType::admits` returns false for any `(Population, Population)` pair, `plan_pairs` refuses a population pair with `CheckedInvariant`, and `compare_keys` yields no key for one. This is unreadable as deleting the variant (`Value::Population` continues to exist) or as moving `PopulationBinding` into the kernel (the kernel component is `PopulationId` alone, an opaque key, never the binding or its fields). Implementer: #213 S-1b. |
| Serialized authority | v2 `literal` terms (`value_kind`, `value`, `type`); FR-323 `state_environment` typed values; FSpec complete-value vectors. |
| Conversions | v2 literal → `Value` (total over the closed `value_kind` set, C-07). Witness bytes → `Value` only through a typed `WitnessBinding` decode, widening `i64` into `Integer` without loss (AD-016, C-11). `Value` → a finite harness domain only when the value is inside the declared domain; otherwise `requires-bound` or refusal, never narrowing (C-22). |
| Validation and diagnostics | A kernel `Refusal` carries the kernel's own typed cause; FSL F `diagnostic` maps it to a catalog code (O-17). Agreement: kernel vs FSpec vectors; RT `conformance/fsl-agreement` retargeted to kernel vs FSpec vectors (AD-016). |
| Equality | semantic, under the catalog laws (IEEE values use the three distinct IEEE identities of FR-322). |

This decides DA-16, OBS-005 and OBS-032: `filament-exact` is the canonical owner
(AD-016 Owner decision 2). FSL `value` and RT `exact` hold no separate kernel
types; both consume `filament-exact`. RT keeps `Frame`, `Body`, its
`CheckedPackage`, `Evaluation` and `plan_call` (AD-016). Crate creation and
dependency direction are ADR-011 X-1's (Q209-4); T-6 lists the edge cuts. This
decides DA-07 and OBS-020: TC-120 records a divergence between two lane-private
checkers; neither is a semantic authority.

#### O-14 Type descriptors (DA-05)

| Field | Decision |
| --- | --- |
| Owner | FSL, check stage, for package types; `filament-exact` for the evaluation shape. |
| Implementing ticket | #213 S-3. |
| Public type | A package type is a checked graph node (`scalar_type`, `composite_type`, `bounded_domain`) identified by its node id; record, tuple and union identity is that node id (FR-143-AC-6). The kernel `ValueType` is the evaluation shape. Model field types are `ValueTypeRef{Clock, Native(NativeValueType), Package(DeclarationKey), Unit(String)}` (AD-016 intake). Amended by FR-088 (QSL-2175): `ValueTypeRef` gains a fifth variant, `Resolved(Box<ValueType>)`. It carries the checked value type of a source object member (FR-569) and has no wire form. |
| Serialized authority | FR-322 type nodes; `literal.type` and `application.result_type` are node keys and are never inferred. |
| Sum types | Answers ADR-012 §13.2 Q4 (first part). A sum type is a checked type node like a record or tuple, identified by its node id, with its variants as declared members (O-06). The kernel `ValueType` gains one sum shape whose variants are opaque `VariantId` keys (QC-15). An enum is the sum whose variants carry no payload. An enum variant's `VariantId` is its FSpec FR-141 enum member identity: the `filament.checked-semantic-node/v1` node key over the `filament.enum-member-node/v1` preimage, whose `declaration_node_id` is the enum's node key (OQ-F ruling). The enum's node id therefore reaches the kernel only inside each `VariantId`'s preimage, and the kernel shape and an enum value carry no `NodeKey`. An enum value carries its `VariantId` and its rank, the variant's zero-based index in the FR-141 canonical member list (OQ-D ruling). The kernel enum shape carries that ranked list, so a rank is a function of its `VariantId`, and value admission refuses a (`VariantId`, rank) pair that disagrees with the shape. Identity and equality use the `VariantId` only. The canonical key is the rank, which gives the FSpec FR-144 enumeration key order. Values of different enums never share a collection, because comparing them refuses `ill_typed` (FSpec FR-141-AC-2). The identity of a variant that carries a payload is not decided here; it follows the v2 sum node spelling. In the code, `compare_keys` orders enum values by `VariantId` bytes (`filament-exact/src/key.rs:103`), which does not conform to FR-144; `EnumShape` carries an unranked set (`filament-exact/src/value.rs:73`); the kernel `VariantId` domain is `filament.enum-variant/v1` (`filament-exact/src/identity.rs:129-135`); and `check` mints `VariantId` over a private `"sum-variant-member"` preimage (`fsl-semantics/src/check/identity.rs:570`). The v2 node spelling is agent-ix/filament-specification#115. While v2 is prerelease, FSpec revises its node-kind set in place, with no version bump per kind; a reader refuses an unknown node kind explicitly with a named code (QC-19). Amended 2026-09-29 (OQ-I, ARCH-41 #221): the "one sum shape whose variants are opaque `VariantId` keys" text above is superseded for a union carrying a payload (a payload-bearing sum). The kernel `ValueType` gains no inline sum shape for these; instead a union type is `ValueType::Composite(union node key)`, with its member list in the layer-3 type environment, as for records and tuples, and the kernel `Value` gains one union variant carrying the union node key, the active member's `VariantId` and the payload values. An enum (a sum with no payload) is unaffected and keeps the ranked `VariantId` shape above. See OQ-I in §8 for the ruling and its reason. |
| Conversions | Checked type node → v2 node (FSL). Checked type node → kernel `ValueType` (FSL checker, C-26). v2 → IR value type (IR, total `From` from checked forms, AD-016, C-05). `checking::types::NativeType` and native-v1's use of `ir::ValueType` are lane-private (§6). |
| Validation and diagnostics | FR-322 type checks (`ill_typed` and the operation refusal order). |
| Equality | normalized (node id): equal type node ids mean the same type (O-04): for a declared type, the same declaration of one owner, within and across that owner's packages; for a builtin or anonymous type, the same structure, within and across all packages. A declared type's identity is its `declaration`. Semantic (structural) for kernel `ValueType` during evaluation. |

#### O-15 Typestate (DA-04, OBS-017)

| Field | Decision |
| --- | --- |
| Owner | FSL. Stage order is ADR-011's (#209): S3 check, then the S4 link step. |
| Implementing ticket | #213 S-3. |
| Public type | One nominal type per stage output (T-1): unchecked `ParsedSource`; checked `CheckedGraph` (S3) and `CheckedPackage` (S4 in-process, defined in layer-4 `package`, with `call` in `value::expression`); packaged `EmittedPackage` (v2 bytes with their `package_id`); wire-admitted `ImportView` (I2, in layer-3 `library`, fields private; `ImportView::of(&LibraryPackage)` is its only constructor, and a package is identified by its `LibraryName` alone). `ResolvedSourcePackage` (complete-V1 lane C2) maps to I2 and `library` (ADR-011 §8) and is replaced by `ImportView`. `checking::CheckedPackage<'a>` is lane-private (§6). |
| Invariants | The checked type has no public constructor and no conversion from an unchecked or wire-admitted value. A package with an error diagnostic produces no checked package (AD-016 arrow 1). Wire-admitted values, including `protocol_artifact` reads and v2 bytes, never become checked typestate (R-10); the replay executor obtains a `CheckedPackage` by recompiling source (O-26). S3 refuses every recursive call-graph component with an unproved `decreases` obligation (FSpec FR-146), so a checked package, and every IR-admitted v2 package emitted from one, has every `decreases` measure discharged; admission carries the discharge, and the v2 wire has no per-function termination flag. |
| Serialized authority | None for unchecked and checked; `filament.checked-package/v2` for packaged. |
| Conversions | unchecked → checked graph (checker only); checked graph → checked package (link step only); checked package → packaged (emitter only); packaged bytes → `LibraryPackage` (the layer-4 `package` reader) → `ImportView` (`ImportView::of`, `library`, which validates the identity preimage structurally, T-2). No reverse conversion, and no conversion into a checked type from wire bytes. |
| Validation and diagnostics | Check refusals (O-17); `compile_fail` tests for every forbidden construction. |
| Equality | Not an identity; the package identity is O-02. |

#### O-16 Outcomes (DA-09)

Three outcome families exist, each with one owner. They are distinct and never
converted into one another except by the maps in the table below. #213 adds
one FSL type in F `diagnostic`, the outcome category, which is the target of
every map below and of each family map (Q210-3, answered in ADR-012 §13.5). It
has the ten values in the first column (the eight of #213, plus `pending` and
`indeterminate`, which FR-285 names as categories of their own: `pending` is the
exit-0 category of a supplied-trace clause still pending when the trace ends,
not a status of `inconclusive`, whose exit is 22; `indeterminate` is a finite-
window clause whose closed evidence stays unresolved, FR-501). It is not a kernel type.

| Family | Owner and type | Serialized authority |
| --- | --- | --- |
| Evaluation outcome | `filament-exact` `Outcome<T>{Completed, Undefined, Refused, Incomplete}` (AD-005, AD-016) | FR-323 per-item disposition |
| Negotiation disposition | CG `ObligationRecord.disposition`: `supported`, `requires-bound`, `unsupported`, `invalid-request` | FR-331 `dispositions` |
| Proof result | IR `KaniOutcomeKind` (10 kinds), together with the E9 replay result of a `Counterexample` (O-27: its settlement, or the `ReplayRefusal` that stopped it), mapped by one exhaustive CG-owned function (C-09) to one FR-331 terminal record | FR-331 `results` or `dispositions` |

Category mapping. Every source value has exactly one row.

| Category | Evaluation (kernel → FR-323) | Negotiation (FR-331) | Proof (IR kind → FR-331 terminal record) |
| --- | --- | --- | --- |
| success | `Completed(value)`, except `Completed(false)` of a claim → value | `supported` | `Proved` with at least one SUCCESS check → result `proved`. A backend result `tested` is also success; it keeps the value `tested`, is never promoted to `proved`, and never counts as proof evidence. Only `proved` does. Amended by ADR-024 SV-3: a result `measured` with decision Accepted is success on the same terms as `tested`. |
| violation | `Completed(false)` of a claim → false/violation | not applicable | `Counterexample` whose E9 replay settles `ReproducedWithEvaluatedWitness` (FR-072 `WitnessArmResult`) → result `refuted`. Amended by ADR-024 SV-3: a result `measured` with decision Rejected ("measured: rejected") is violation, fails the pipeline as a violation does, and is never `refuted`. |
| undefined | `Undefined` → `undefined` (FR-323-AC-1); S6a `FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(_))` → `undefined` | not applicable | not produced |
| refusal | `Refused(Refusal)` → refusal; S6a `FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(_))` → refusal | `invalid-request` | `Refused`, `InvalidInput`, `IncompleteInput` → one FR-331 result with a typed refusal cause and a `DeclineCode`; the result value is QC-9. `DeclineCode` carries an FSL catalog code (`Fsl`) or a STD-001 registry code (`Std001`, IR's `kani_*` codes among them). A code is never remapped from one registry onto the other, the `Std001` arm records no issuer, and it refuses no unregistered code |
| unsupported | not an evaluation outcome | `unsupported` or `requires-bound` | `Unavailable` (solver or backend absent after negotiation) → one FR-331 result with a typed unavailability cause; the result value is QC-9 |
| incomplete (timeout, cancellation, bound exhaustion) | stopped evaluation → incomplete with the common `StopRecord` | not applicable | `TimedOut`, `Cancelled`, `ResourceExhausted` → result `incomplete`, cause kept and stop details carried in the common record |
| pending | S6a `Pending` of a finite-prefix clause (FR-328) and FR-501's `Pending` → pending | not applicable | not produced |
| indeterminate | FR-501's `Indeterminate` (a closed finite-window clause whose evidence stays unresolved) → indeterminate | not applicable | not produced |
| inconclusive | not an evaluation outcome | not applicable | `Inconclusive` → result `inconclusive`. A vacuous `Proved` (a `Proved` run with zero SUCCESS checks in the obligation) stays `TerminalValue::Proved { basis: Checks { success_checks: 0 }, certification: Certified }`, which keeps its check count (C-09; `TerminalValue` has no separate vacuous variant and `Proved` carries no `NonZero` count). `TerminalValue::category` puts it in `inconclusive`, and its typed cause `kani_vacuous_proof` is `TerminalValue::vacuous_proof_cause` (Remaining work: agent-ix/filament-specification#141). Separately, a ValueValidity check whose premises admit no assignment settles `TerminalValue::Inconclusive(InconclusiveCause::KaniVacuousProof)` with the same `kani_vacuous_proof` cause, as FSpec FR-483 requires; this does not change the zero-check Kani `Proved` value. A `Counterexample` whose E9 replay settles `Inconclusive` (an FR-072 `WitnessArmResult` carrying a `DisagreementCause`: the replayed verdict differs from the proved one, or the replay completed no value) maps to result `inconclusive` with the typed cause `replay_parity`, never to `refuted`. A `Counterexample` whose E9 replay refuses (a `ReplayRefusal` other than a fault: an identity mismatch, a decode refusal, a limit reached) maps to result `inconclusive` with the typed cause `replay_refused`, carrying the refusal's catalog code (`ReplayRefusal::code`), never to `refuted` or `proved`. Amended by ADR-024 SV-3: a result `measured` with decision Undecided is inconclusive, its cause kept. |
| internal failure | not a kernel outcome; the executor produces `failed` when a runtime invariant breaks (`runtime_invariant`/`established-invariant-broken`, FR-323-AC-1) | not applicable | an IR invariant breaking while mapping → result `failed`; a `Counterexample` whose E9 replay faults (`ReplayRefusal::Fault`, or `ReplayRefusal::Admission` with `AdmissionFailure::Fault`: an `InternalFault`) → result `failed` (`TerminalValue::Failed`) |

Amended by ADR-018 §1 (temporal model checking). The proof column also takes
the verdicts of the temporal model-check engines (ADR-018 V-1 to V-8):
`TerminalValue::Proved` carries a `ProofBasis` (`Checks{success_checks}` for
Kani, `Exhaustive`, `BoundedComplete{depth}`, `Inductive{depth}`) and a
`certification: Certification`, exactly one value on every `Proved`
(`Certified` when the qualified core produced or checked the proof: a core
checker accepted its certificate, an EN-1 closure or component certificate
or an SMT certificate FR-314 verified, or it is a Kani proof, whose prove
path is in the qualified core; `Uncertified` from a first-party engine or
solver whose proof no core checker re-checked; `Trusted` from a third-party
plugin; ADR-018 PC-1, PC-6),
and every basis maps to success except `Checks{0}`, which maps to inconclusive with
`kani_vacuous_proof` as above. A ValueValidity inconclusive result may also
carry `InconclusiveCause::KaniVacuousProof` when no assignment satisfies its
premises; that shares the cause spelling but is distinct from a zero-check
Kani `Proved`. A model counterexample whose E9 replay settles
`ReproducedWithEvaluatedWitness` maps to `refuted`; one whose replay settles
`Inconclusive` maps to `inconclusive` with `replay_parity`, one whose replay
refuses maps to `inconclusive` with `replay_refused`, and one whose replay
faults maps to `failed`, as for a Kani counterexample. `InconclusiveCause` gains
`KaniVacuousProof` for ValueValidity no-assignment runs,
`BoundReached{depth}`, `InductionNotClosed{depth}`, `UndecidedSuccessor`,
`NoInitialState` and `CertificateRejected{rule, at}`, each in category
inconclusive. `DisagreementCause` also has a `HybridTrace` variant owned by
FSL `fsl-replay`: it carries a typed `HybridTraceDisagreement`, either
`NotReproduced{counterexample: HybridCounterexample}` or
`NotExact{counterexample: HybridCounterexample}`. These arms represent a
provider-refuted hybrid counterexample that exact replay did not establish;
they retain the complete counterexample and distinguish a completed negative
replay from an ineligible trace. They are not `SeparatingWitnessRecord`s and
do not populate the existing `Witness{proved, replayed, given, derived,
failure}` variant. The FR-331 `replay-parity` wire cause SHALL encode a
discriminator for each arm and the complete hybrid counterexample in FSpec
FR-193's hybrid trace wire form; decoding SHALL recover the same typed arm.
The existing shared `DisagreementCause::to_json` and `from_json` codec SHALL
receive the checked model associated with the routed hybrid claim as optional
context. The `HybridTrace` variant requires that context; the codec uses it to
map mode and variable indices to FR-193 names when encoding and to reconstruct
typed indices when decoding. Other cause variants continue through this same
codec without a hybrid model. No separate hybrid cause codec or adapter is
introduced.
FR-450 owns the settlement trigger and acceptance cases. A model-check run stopped by
a run limit, including `max_automaton_states`, maps to incomplete with the
common `StopRecord` (cause, setting, bound, needed, location, call stack and
position); a cancelled run maps to incomplete with that record's cancellation
cause (ADR-018 V-7).

Amended by ADR-028 (exact probabilistic checking). The proof column also
takes the verdicts of the exact probabilistic engine EN-5 (ADR-028 XV-6):
`Proved` with `ProofBasis::ExactValue` or `ValueBounds` is success and counts
as proof evidence, and settles only after its certificate check accepts; a
rejected certificate maps to `inconclusive` with `certificate_rejected`. A
`ProbabilisticCounterexample` whose replay settles
`ReproducedWithEvaluatedWitness` maps to `refuted`, and one whose replay
disagrees, refuses or faults maps as a model counterexample does. A run
stopped by an `ExactProbLimits` budget maps to incomplete, with
`PrecisionBudget{lower, upper}` when the interval still straddles the
threshold.

Amended by ADR-025 MV-1 (weak memory models). `InconclusiveCause` gains
`MemoryBoundReached{bound, states}`, category inconclusive. No access shape is an `Unsupported` cause (ADR-025 MA-4).

Agreement across backends ([FR-448](../functional/FR-448-cross-check-verification-backends-over-the-conformance-corpus.md)).
When two or more backends answer the same requirement item, their terminal
records are compared after the proof column above has mapped each one,
including the E9 replay of every counterexample:

- Definite records are `proved` (any `ProofBasis` that maps to success) and
  `refuted` (a counterexample whose replay settles
  `ReproducedWithEvaluatedWitness`, or, for a hybrid counterexample exact
  replay cannot decide, `ReproducedWithValidatedWitness`: FSpec FR-652's
  accepted `validated-witness` proves in exact interval arithmetic that
  every enclosed solution violates the claim, so the refutation is as
  definite as an exactly replayed one). Every other record is not definite:
  `tested`, `measured`, and the inconclusive, incomplete, unsupported,
  refusal and internal-failure categories, including a vacuous `Proved`
  and a counterexample settled `replay_parity` or `replay_refused`. A
  record that is not definite agrees and conflicts with nothing.
- Every success-category `proved` record is compared, whatever its basis.
  A `BoundedComplete{depth}` proof is complete: ADR-018 V-2 issues it only
  when the unrolling reaches the formula's horizon. A proof that covers
  only a depth is V-5's `Inconclusive(BoundReached{depth})`, which is not
  definite.
- A `proved` record from a backend that negotiated the item `supported`
  in `bounded` mode holds only over the item's declared finite domain
  (O-20). A `refuted` record is comparable with it only when the
  counterexample's witness lies inside that domain; otherwise the pair is
  not comparable, and a report names the domain. Every other pair of
  definite records is comparable: a reproduced counterexample refutes the
  item whatever run produced it.
- Two comparable definite records conflict when one is `proved` and the
  other `refuted`, and agree otherwise. A conflict means at least one
  backend gave a wrong verdict; it is never settled by preferring one
  backend, by `certification`, or by majority.

Invariants: no category collapses into a boolean, string or another category
through any conversion; missing anchors, exhausted limits and false predicates
stay distinct (FR-323-AC-3); a timeout and a cancellation keep their cause. The
proof column fixes the category part of AD-016's `OPEN — decided in WP9` cell
(QC-16); CG implements the map over the Kani outcome and the E9 replay result (C-09). Runtime `ExecutionOutcome`/`EvaluationOutcome`,
state `EvaluationOutcome` and the lane-D simulation outcome before convergence are lane-private (§6); the converged `fsl_eval::simulation::Outcome` is canonical, mapped by `Outcome::category()` (ADR-014 §7, ADR-017 FP-4); a
family result wraps kernel outcomes and maps to these categories under its
family contract (Q210-3). S6a returns `Result<Evaluation<T>, InternalFault>`,
where

```text
Evaluation<T> {                      // layer-5 value::expression
    outcome: FamilyOutcome<T>,       // T: the family's Observed
    location: Option<filament_semantic_value::location::ExpressionLocation>, // the evaluation's one locus
    losses: Vec<LocatedLoss>,        // empty unless Completed
}
FamilyOutcome<T> {
    Evaluated(kernel::Outcome<T>),   // the kernel outcome, unchanged
    FamilyEvaluated(FamilyResult),   // the family ran; its own result
}
FamilyResult {
    Refused(Box<dyn CatalogCoded>),     // category refusal
    Undefined(Box<dyn UndefinedCoded>), // category undefined
}
EvalOutcome<T> {                     // what a family's evaluate hook returns
    Kernel(kernel::Outcome<T>),
    Family(FamilyResult),
}
```

`FamilyOutcome`, `FamilyResult` and `EvalOutcome` are FSL layer-3
`check`-core types, `Evaluation` is a layer-5 `value::expression` type
because `LocatedLoss` holds value-layer types, and `InternalFault` is T-4's.
`EvalOutcome` is in the `check` core because it is the family hook's return
type and the `check` core defines the hook. A family's
`evaluate` hook returns `Result<EvalOutcome<T>, InternalFault>` (ADR-012 §2),
and the S6a seam passes `Kernel(o)` through as `Evaluated(o)`, `Family(r)` as
`FamilyEvaluated(r)` and `Err(fault)` as `Err(fault)`, each unchanged. The
hook has an `InternalFault` channel because it detects S6a invariant breaks
(a consumed environment, an unresolved identity) that FR-090-AC-3 requires
to reach the caller as `Err(InternalFault)`; refusal and undefined are
outcome categories, so they travel in `Ok`. S6a's input type admits no
family that ADR-012 does not evaluate natively (`Relation`): the family kind
S6a dispatches over has no `Relation` variant, so no family-dispatch refusal
is representable. `CheckedPackage::call` and `CheckedPackage::evaluate`
return `Result<Evaluation<Value>, CallFailure>` (T-4). A family's hook
records the location and losses in its layer-5 evaluation environment, and
the seam builds the `Evaluation` from the hook result and that
environment.

`FamilyOutcome::FamilyEvaluated` carries an evaluation-time result that a
family owns and the kernel does not. `FamilyResult::Refused` holds a family
refusal cause, category `refusal`; `FamilyResult::Undefined` holds a family
undefined cause, category `undefined`. The two arms keep the categories
distinct by type. The cause types are family-owned, and the `check` core never
names one: it holds them through two F `diagnostic` traits,
`CatalogCoded` (`fn catalog_code(&self) -> CatalogCode`, the O-17 method,
and `fn catalog_fields`, the catalog payload O-17's `RefusalRecord` carries)
and `UndefinedCoded` (`fn undefined_record(&self) -> UndefinedRecord`). F names
no family type.

`UndefinedRecord { reason, fields }` is an F `diagnostic` type, the
undefined-side counterpart of O-17's `RefusalRecord`. `reason` is an
`UndefinedReason`, the closed reason of the `filament.native.diagnostics/v1`
"Undefined reasons" table, which is not a refusal code. `fields` is the
payload that table requires for the reason. The trait returns the record, not
the bare reason, because the catalog requires the payload, and a consumer
outside the family holds only the trait object: without the record it could
reach the payload only by downcasting. The locus is `Evaluation.location`,
not a field of the record. A consumer outside the family reads the
O-17 `RefusalRecord` built from a `FamilyResult::Refused` cause, or the
`UndefinedRecord` of a `FamilyResult::Undefined` cause, never the cause
itself.

A cause belongs to the family whose construct produces it. The module path
does not decide the owner, because layer 5 `value::expression` holds every
family's evaluator (ADR-011 §6.1). The evaluation causes are:

- `WrongSnapshot` (`wrong-anchor` and `forbidden-pre-read`): an evaluation
  cause of `ProtocolClause`, the family that owns `Pre` (ADR-012 §4.3;
  FR-091-AC-8), defined in `value::expression` beside the `ProtocolClause`
  evaluator and carried in `FamilyResult::Refused` (T-6). It arises only
  from a `pre(..)` read.
- The model-query refusal: `model`'s `ModelRefusal`, a `StateModel` cause
  (ADR-012 §1 and §3 assign population evaluation to `StateModel`), carried
  in `FamilyResult::Refused` with its own `catalog_code()` (O-17).
- `PreconditionFalse` (FR-151 dispatch): a `StateModel` undefined cause,
  defined in `value::expression` beside the `StateModel` evaluator and
  carried in `FamilyResult::Undefined` with reason `precondition-false`.
  ADR-012 assigns dispatch and dispatch preconditions to `StateModel` (§1,
  §3, §4.3). The kernel `Undefined` has no `PreconditionFalse` reason.
- `AbsentKey` (FR-153 `lookup<T>(p, r) absent undefined` with no member of
  that key): a variant of the same `StateModel` undefined cause type,
  carried in `FamilyResult::Undefined` with reason `absent-key` and the
  catalog payload (the population binding and the requested key; the
  `lookup` locus is `Evaluation.location`). The
  kernel `Undefined` has no `AbsentKey` reason, and this record is the only
  carrier of undefined reason `absent-key`. Three reasons: the catalog
  requires a payload that a payload-free kernel variant cannot carry;
  `StateModel` lookup is the only code that detects an absent key; and a
  key-lookup cause is model vocabulary, which O-13 keeps out of the kernel.

`lookup<T>(p, r) absent refused` is a different query, which FR-153 has
refuse an absent key. Its cause is `ModelRefusal`'s `AbsentKey` cause, code
`invalid_runtime_input` with cause tag `absent-key`, category `refusal`,
carried in `FamilyResult::Refused` as the model-query refusal. The catalog
defines that refusal cause tag and the `absent-key` undefined reason as
separate entries (`filament.native.diagnostics/v1` `invalid_runtime_input` row
and "Undefined reasons" table; FSpec TC-198 L03), and each has one carrier.
The absence mode the query names selects which one S6a returns.

Representation. `CatalogCoded` and `UndefinedCoded` have the supertraits
`fmt::Debug + Send + Sync + 'static`. `FamilyResult` and `FamilyOutcome`
derive no `Clone`, `PartialEq` or `Eq`, so a test matches the arm with
`matches!` and compares `catalog_code()` or `undefined_record()`; the kernel
`Outcome` inside `Evaluated` keeps its own `Eq`. Assertions on a concrete
cause type live in the producing family's unit tests. Both types are
in-process only, with no serde implementation: a result crosses a process
boundary as the `RefusalRecord` or `UndefinedRecord` built from it.

The kernel `Refusal` holds kernel causes only. Simulation (lane D) converges
into S6a (ADR-011 §8): each clause evaluation inside an exploration returns the kernel `Outcome` through S6a, and the exploration itself returns `fsl_eval::simulation::Outcome`, mapped by `Outcome::category()` (ADR-017 FP-4).

Why a `FamilyEvaluated` arm (owner ruling on FR-090-OQ-1):

1. O-17 rules that each family owns its own `Cause` enum and that no shared
   enum lists every family's causes. Holding evaluation causes in one
   `check`-core enum would make it that shared list.
2. Families stay pluggable without editing the `check` core (ADR-012's
   extension contract). A shared enum would force a `check` edit for every new
   family cause; a trait object does not.
3. An evaluation refusal means "it ran and the answer is refused", which
   routing (#185) never retries. A "cannot run here" result, which routing
   could retry, has no S6a representation (the ruling on FR-090-OQ-2
   below), so `FamilyOutcome::FamilyEvaluated` always means the family
   ran.
4. The kernel stays free of model vocabulary (O-13). `PreconditionFalse`
   carries an operation, a selected method and a receiver, which come from
   FR-151 dispatch.

Rejected alternatives:

- Hold the evaluation causes in one `check`-core enum and move
  `PreconditionFalse` into the kernel `Undefined`: that enum becomes the
  shared cause list O-17 forbids, and model vocabulary enters the kernel.
- Put all three causes into the kernel `Refusal` and `Undefined`: the kernel
  then names FSL model and dispatch vocabulary, which O-13 forbids.
- Make `FamilyOutcome` and `FamilyResult` generic over the cause types
  (`FamilyOutcome<T, R, U>`): the S6a seam has one return type across every
  `FamilyKind` arm, so `R` and `U` would each have to be one type covering
  every family's causes. That is the shared cause enum O-17 forbids, and the
  `check` core cannot name layer-5 cause types.
- Give `ReferenceEvaluation` an associated cause type per family: one S6a run
  of a family's body can produce another family's cause (`allInstances` in a
  `Value` function body yields a `StateModel` `ModelRefusal`), so the
  associated type would have to name another family's cause. ADR-012 §1 lets
  `Value` read no other family's checked types. A trait object lets the cause
  cross that boundary without the family naming it.
- Hold `RefusalRecord` by value instead of a trait object: it would give
  `Eq`, `Clone` and serialization, but it discards the typed cause before the
  producing family's unit tests can assert it, and it ties the seam to #213
  S-5b's `RefusalRecord`. A consumer that needs the record builds it from the
  trait object at the consumer boundary.

Why S6a admits no `Relation` (owner ruling on FR-090-OQ-2):

1. Nothing produces an S6a evaluation of a `Relation` declaration. The
   abstraction relation has no FR-057 capability kind (ADR-012 §7.2), so no
   backend proves it and no counterexample of it exists. The refinement
   gates are test gates that request no kind (ADR-017 RF-1); their cases
   reach S6a as clause runs, not as a `Relation` declaration.
   `CheckedPackage::call` resolves functions only.
2. An unrepresentable state is better than a runtime refusal that nothing
   emits. ADR-012 §2's rule for contract parts with no construction
   applies: a contract part that nothing
   can legitimately construct is left out, not stubbed.
3. No catalog code is needed. The `filament.native.diagnostics/v1` catalog
   defines none for a family that does not evaluate natively,
   and O-17 forbids inventing one.

The catalog has no category column: it does not state that `unsupported_*`
codes are category `unsupported`. That mapping is FSL's native-v1 exit-code
rule (`Code::is_unsupported`, `fsl-foundation/src/diagnostic.rs:286-295`,
which feeds FR-301 exit code 21), a lane-private representation (R-09).
O-16's evaluation column ("unsupported: not an evaluation outcome") is the
rule that keeps an `unsupported_*` code out of an S6a result.

Reopen condition: a replay path that must evaluate a `Relation` declaration
itself. That change adds a family-dispatch refusal variant and its catalog
code together.

Why `Evaluation` carries the location and the loss records (owner ruling on
FR-090-OQ-3):

1. FSpec FR-140-AC-3 requires "the rounded value plus a canonical-rational
   loss record", so S6a cannot drop the loss records. ADR-011 §2.2's E6 row
   carries `Evaluation.location` and never re-derives it.
2. One locus per evaluation is enough. Each catalog locus of an S6a result
   (the `precondition-false` call locus, the `absent-key` lookup locus, the
   `invalid_runtime_input`/`absent-key` query locus) is the node whose
   evaluation raised the cause. For `precondition-false` that node is the
   dispatched call, not the root of the evaluated expression.
3. `FamilyOutcome`, `FamilyResult` and `EvalOutcome` stay location-free, and
   `Evaluated` holds the kernel `Outcome<T>` unchanged.

`location` is `filament_semantic_value::location::ExpressionLocation`, the declaration origin and child-index path
that every checked expression node carries (`fsl-semantics/src/check/refusal.rs`). A
`None` location is reported as "unavailable" under the catalog's
common-context rule.

Reopen condition: an evaluation that needs several loci, such as a cause
whose catalog payload names a locus other than the node that raised it, or
several diagnostics retained from one evaluation. The loci then belong in
each record.

Implementing tickets: #213 S-1 builds the kernel outcome and refusal types;
#213 S-5a builds the category type in F `diagnostic` (landed, #258); #231
carries them unchanged in its envelopes and builds the FR-331 result reader
(C-23). CG owns C-09. CG keeps its disposition type. C-09's terminal step takes two inputs: the IR `KaniOutcome` and, for a `Counterexample`, the result of its E9 replay: the `fsl-replay` `WitnessArmResult`, or the `ReplayRefusal` that `fsl_replay::replay` returned. A Kani counterexample's packet is `Witness`-sourced (C-10), so its replay returns the `ReplayResult::Witness` arm; an `Input`-arm result comes only from a corpus counterexample, which is no Kani outcome and has no C-09 row; the orchestrating driver (ADR-011 T-13) runs the Kani obligation and the replay and passes both. A replay refusal settles `inconclusive` with cause `replay_refused`; a replay fault (an `InternalFault`) settles `TerminalValue::Failed`, so a defect stays a tool failure. The `inconclusive` causes are `kani_vacuous_proof`, `replay_parity` and `replay_refused`. A vacuous proof is `TerminalValue::Proved { basis: Checks { success_checks: 0 }, certification: Certified }`; its cause `ReportedInconclusiveCause::KaniVacuousProof` is derived by `TerminalValue::vacuous_proof_cause` and carried in the envelope's `inconclusive_cause` (C-09 row). In `fsl-replay`, `InconclusiveCause` is the one enum `TerminalValue::Inconclusive` carries, and the one later causes extend (ADR-018 §1, ADR-020 RE-4, ADR-022, ADR-023 HV-4, ADR-025 MV-1 each say "`InconclusiveCause` gains"). It has `ReplayParity`, which carries the `DisagreementCause`, `ReplayRefused`, which carries the refusal's catalog `Code`, and `KaniVacuousProof` for ValueValidity premises with no satisfying assignment. The envelope reports the same `kani_vacuous_proof` cause for this inconclusive ValueValidity terminal and for a zero-check Kani `Proved`; the terminal values remain distinct. The envelope reports a cause as `ReportedInconclusiveCause`, which is `KaniVacuousProof` or `Cause(InconclusiveCause)`.

Validation and diagnostics: one test per row of the category table (C-08, C-09,
C-23); each map is exhaustive with no `_` arm; a source value with no row fails
to compile. The category's wire strings are stable and compared lexically.

Equality: not an identity. Category and disposition values compare lexically on
their wire strings.

#### O-17 Refusals and diagnostic codes (DA-10, OBS-023, OBS-035)

| Field | Decision |
| --- | --- |
| Owner | Codes: FSpec `native-diagnostics.md` (`filament.native.diagnostics/v1`). Typed causes: each layer and stage. |
| Implementing ticket | #213 S-5a for `CatalogCode` and FSL `catalog_code()` (landed, #258); #213 S-5b for the shared `RefusalRecord` type; each downstream layer implements its own mapping (IR reader codes: IR conformance work with no ticket, §7). |
| Public type | Each stage keeps its typed refusal cause (`SemanticCheckRefusal`, `InputRefusal`, `PackageRefusal`, `LibraryRefusal`, `ModelRefusal`, IR `CheckedPackageRefusalCode`, …). Each cause type has one exhaustive `fn catalog_code(&self) -> CatalogCode` with no `_` arm (AD-016), and a fixed O-16 category. |
| Serialized authority | The catalog in `agent-ix/filament-specification` `main`. Code claims no catalog revision. |
| Conversions | typed cause → catalog code (total, C-15). Catalog code → typed cause does not exist; a consumer reads the code and its structured fields, never the message. |
| Validation and diagnostics | Per-layer `catalog_code()` totality test against the catalog. IR's reader implements every FR-322 code; the 13-of-16 gap (OBS-035) is IR-owned conformance work. |
| Equality | lexical on the code string. |

Family refusals (answers ADR-012 §13.2 Q3): each family owns its own `Cause`
enum with its own exhaustive `catalog_code()`. No shared enum lists every
family's causes. The shared part is `RefusalRecord` in FSL F `diagnostic`
(#213 S-5b). It carries the `CatalogCode`, the O-16 category, the `Locus` (T-5)
and the structured fields the catalog defines for that code. It is produced
from a family cause by that family's `catalog_code()` and `catalog_fields()`,
or from a kernel `Refusal` by FSL's map of the kernel cause, which is F's
`CatalogCoded` implementation for the kernel `Refusal`. `catalog_fields()`
returns one entry for each payload item the catalog row requires for the
cause, other than a location, read from the cause's own variant and never
from a message. A location item is the record's `Locus`. At S6a the locus is
`Evaluation.location` resolved by the checked package, and it is absent
when that location is `None` or names a tree not read from a source unit
(FR-096). The kernel `Refusal` carries only
the kernel's own typed cause; `CatalogCode` and the category are not kernel
types. A consumer outside the family reads the `RefusalRecord`, never the
family cause.

Stage failures, the limit cause and the internal-fault kind are T-4. The
native-v1 `Box<Diagnostic>` with its 45-variant `Code` and the native-v1
catalog copy are lane-private (§6). `Diagnostic` is a foundation module
(ADR-011 §6.1, Q209-6).

#### O-18 Hash records (DA-15), RETIRED

| Field | Decision |
| --- | --- |
| Owner | None. FSL mints and reads no hash record. |
| Implementing ticket | #213 S-2 (retired). |
| Public type | RETIRED. The string-triple hash record in `state::input`, the byte-hash wrapper and `model::key`'s hash string are removed with the machinery that required them. Identities are structural values (§2 normalized), compared by equality. |
| Serialized authority | FSpec FR-201 and the FR-322 hash-valued members are FSpec-owned wire members; FSL carries them only as opaque strings and neither mints nor checks them. |
| Conversions | None. |
| Validation and diagnostics | None. |
| Equality | Not applicable. |

#### O-19 Capability values at boundaries (DA-11 is #210's)

Ownership chain, recorded and not redesigned here:
agent-ix/filament-specification#134 owns the capability vocabulary and wire
spelling in FR-290, which it widens to value, state, replay and temporal
capability kinds; #229 aligns FSL's capability specification to it; #213 S-6
implements the canonical Rust `Capability` value type; #185 alone implements the
registry and routing; #210 decides the selection contract. The code owner of the
value type is FSL. This record fixes only where capability values cross a
boundary:

| Crossing | Carrier | Owner of the carrier |
| --- | --- | --- |
| FSL check → v2 package | `capability_report`: FR-322's feature-level report, one `{feature, disposition}` entry per required feature (ADR-011 §2.2 E4). Per-item requirement records stay in the in-process `CheckedPackage` (ADR-011 §2.2 E3) | FSpec FR-322; FSL emits, IR reads as data |
| Provider manifest → negotiation | FR-331 `manifest.capabilities` | FSpec FR-331; CG |
| Negotiation → result | FR-331 `dispositions` | FSpec FR-331; CG |

Each crossing carries the value in its wire form with a total wire ↔ enum
conversion in the consuming layer (AD-016 capability row, C-24). The wire
spelling and version are agent-ix/filament-specification#134's (FR-290).

Backend identity is not a capability value. `BackendId` is the typed identity
#185 registers (ADR-012). Its wire form (answers ADR-012 §13.2 Q4, second
part) is one member, `backend`: the provider identity string exactly as the
FR-331 manifest states it (lexical).

The counterexample packet and the replay request carry this `backend` member
unchanged (QC-8). Two backend identities are equal iff their strings are
equal. The Rust `BackendId` converts to and from this member totally (C-27).

The `backend` member is the identity string alone, in every proof-result envelope, witness envelope and replay request: nothing else travels in it. FSL keeps no manifest hash: the `BackendDescriptor` and each `duplicate-backend` refusal are keyed by the backend identity (FSpec FR-290); `Candidate` is the identity alone, and `fsl_replay::Backend` has the identity only.

`BackendId` uniqueness within the `#185` registry is the identity alone (agent-ix/filament-specification#134,
FR-290 "Candidate set and negotiation": "a backend identity is unique within
a registry"). Two admitted registrations of one identity that carry an equal
complete descriptor -- same identity, provider origin, advertised pairs,
retained `domains`, and evidence-kind set -- are one
registration, and a repeat is not refused. Two admitted registrations of one
identity that disagree in any member conflict: the identity is refused once
`invalid_capability`/`duplicate-backend`, keyed by the identity; any
registration already held is withdrawn, and the identity is permanently
unregistered, so a later request naming it -- even after a later, otherwise-
identical registration arrives -- receives the unknown-backend mark. The
registry snapshot, its refusals and every candidate set are a function of
the set of admitted registrations alone, independent of the order they
arrived in (FR-075-AC-4, FR-075-AC-7, FSpec FR-290-AC-10,
filament-specification TC-282).

`BackendDescriptor`, the candidate set and `Capability` cross from FSL to CG
as data, not as shared Rust types (T-7).

Equality: lexical on the capability wire string.

#### O-20 Proof modes

| Field | Decision |
| --- | --- |
| Owner | Decided in ADR-014 §4 (Q222-3): the extent vocabulary, the unbounded domains and the available finite bound, which FSL's request writer computes into the FR-331 extent classification. Recorded mechanics: CG negotiation settles the disposition (AD-016 arrow 4); it is not an FSL-emitted value; IR's `requires-bound` (AD-016) classifies which lowered forms carry an unbounded domain and agrees with FSL's extent, checked by a conformance test (ADR-014 §4); CG reads the classification and reports the FR-331 disposition value. |
| Implementing ticket | CG (existing negotiation code). #213 S-6 implements only FSL's typed request representation to #222's design. |
| Public type | CG's disposition plus the declared finite domain per argument. A `proved` result qualifies only over that declared subset, and the subset is part of the obligation identity (AD-016 arrow 5, O-09). |
| Serialized authority | FR-331 request item `extent.bounds`, `temporal.subject.proof_bounds`, item temporal and probabilistic limits and `deadline_ms`, `requested claims`; FR-331 `dispositions`. |
| Conversions | authored bound → negotiation → `supported` over a declared finite domain, `requires-bound`, or `unsupported` (C-25). An unbounded domain is never narrowed implicitly. |
| Validation and diagnostics | FSL's request writer computes whether a finite bound is available (ADR-014 §4); IR `requires-bound` classifies the unbounded forms (AD-016) and agrees with FSL's extent under a conformance test. An unbounded claim settles as ADR-012 §1.1 states: `requires-bound` on a bounded-only candidate when a finite bound is available, `unsupported` with a warning when none is, and the form's own disposition on an unbounded-mode candidate. An unadvertised claim settles `unsupported` with a warning, and a malformed request `invalid-request`, each as one FR-331 disposition with its catalog code (AD-016 terminal-disposition rule). |
| Equality | lexical on the FR-331 disposition string. |

#### O-21 Bounds and limits (DA-12, OBS-025)

This record assigns owners to the bound representations that exist. The bound
taxonomy, derivations between kinds, and the meaning of absent bounds are
#222's boundedness design (Q222-1, Q222-2), decided in ADR-014 §1 and §2. #213 S-6 implements the FSL bound
types to that design, and #188 and #189 consume them.

| Existing representation | Owner and type | Serialized authority |
| --- | --- | --- |
| Authored bound values | FSL `model`: `Extent{Closed, Open}`, `ValueType::Population(u64)`, bounded-domain nodes; kernel `BoundedInteger`, `CardinalityBound`, `BoundViolation` | v2 `bounded_domain`, `model_population` (the finite domain travels once) |
| Proof-bound forms | IR `requires-bound` forms; CG declared per-argument domain | FR-331 `domains` |
| Evaluation limits | Caller-owned value, search, live-frame and storage bounds with a finite operation deadline | Typed request value/search limits and owner-specific storage settings |
| Native identity joins | Contract IR `NativeJoinBudget`, with independent discrete join visits and logical-storage bytes | `i2.work_units` and `i2.native_join_storage` (FR-531) |
| Backend tool budget | IR `ResourceBounds` (unwind, solver) | IR `ResourceBounds` |

Each evaluator and compiler stage owns its value, search, storage, deadline or
discrete-visit limits. Model normalization and population admission use their
own record, fact, candidate, edge, member and phase-visit counts. These limits
are not converted into one another. `NativeJoinBudget` remains the separate
contract for native identity joins; its discrete join visits and logical
storage bytes are not evaluator limits.

Conversions: authored bound → v2 `bounded_domain`/`model_population` (FSL
emitter, total); v2 → IR bound forms (IR, total `From`); authored bound →
negotiation disposition (CG, C-25). Caller value and search limits pass to
the evaluator without conversion to a shared kernel budget. None narrows an
unbounded domain.

Validation and diagnostics: a bound outside its type refuses with
`BoundViolation`; a reached value or search bound yields the common typed stop
with its setting, configured bound and needed amount or count; a stage limit
refuses with `LimitExceeded` (T-4); an unbounded proof claim settles as O-20
states.

Equality: not an identity. Each bound value compares under its owning type.

#### O-22 Contract identifiers (DA-14)

| Field | Decision |
| --- | --- |
| Owner | FSpec for each contract identifier; the producing repository writes it in each artifact. |
| Implementing ticket | #213 S-5b for the I2 reader, which carries IR's refusal of a document of another contract as `unknown_wire`/`unsupported-wire` located at `Locus::Artifact{raw-artifact-identity, /contract_version}` (FR-096). #231 for its envelopes (the replay request and the proof result). The native-v1 readers are lane-private (§6). |
| Rule | The contract identifier says which contract a document is. A reader reads the documents of its own contract and refuses a document of any other contract with `unknown_wire`/`unsupported-wire`, naming the actual and expected contract identifiers. The order of that refusal relative to structural parse errors follows each contract's own refusal order (FR-322, FR-323, FR-331). |
| Package schema | `filament.checked-package/v2` is the FSL → IR package contract (AD-016). |
| Tests | IR TC-048 (v2 reader); FSpec TC-255 (FSpec FR-352). |
| Equality | lexical on the contract identifier. |

#### O-23 Dependency versions (OBS-022, OBS-034)

Package versions live in each repository's `Cargo.toml` and `Cargo.lock`
only. First-party dependencies are on `branch = "main"`.

#### O-24 Proof results

| Field | Decision |
| --- | --- |
| Owner | FSL `fsl-replay` owns the FR-331 terminal record (`TerminalValue`, `TerminalRecord`), its O-16 category map (`TerminalValue::category`) and the proof-result envelope (`ProofResultEnvelope`, FR-069), OQ-H ruling. IR keeps `KaniOutcome`, the typed result of one Kani run before it becomes a terminal record. CG maps it, with the E9 replay result of a `Counterexample`, into FSL's `TerminalValue` (C-09) and settles the FR-331 `dispositions` at E7 as the backend provider. The orchestrating driver (ADR-011 T-13) is the one writer of each item's FR-331 terminal record in `results`. |
| Implementing ticket | #231 for the terminal record, its category map, the proof-result envelope and the FR-331 reader (FR-069). CG for the map from `KaniOutcomeKind` and the E9 replay result to `TerminalValue` (C-09, TK-05). |
| Public type | FSL: `TerminalValue` (nine FSpec FR-331 result values, `measured` added by ADR-024 SV-1, `Proved` carrying its SUCCESS check count so a vacuous run is distinguishable; amended by ADR-018 §1: `Proved` carries a `ProofBasis`, whose `Checks{success_checks}` member is that count, and a `certification`), `TerminalRecord` (the item's typed `request_index`, FSL's one `RequestIndex`, and its value; one record per `request_index`), `TerminalValue::Inconclusive` carrying an `InconclusiveCause` (`ReplayParity(DisagreementCause)`, `ReplayRefused(Code)`, or `KaniVacuousProof` for ValueValidity premises with no satisfying assignment). `DisagreementCause::HybridTrace(HybridTraceDisagreement)` has distinct `NotReproduced` and `NotExact` arms, each carrying a complete `HybridCounterexample`; the existing `DisagreementCause::Witness` remains reserved for separating-witness records. `TerminalValue::Declined { cause, code: DeclineCode }` (the refusal's typed cause and its code: `DeclineCode::Fsl(Code)` an FSL catalog code, `DeclineCode::Std001(Std001Code)` a STD-001 registry code, never remapped from one registry onto the other, with no issuer recorded and no unregistered code refused), `TerminalValue::from(&ReplayRefusal)` and `TerminalValue::from(&CallSiteRefusal)` (the replay-refusal and call-site-refusal rows), the envelope's reporting `ReportedInconclusiveCause` (`KaniVacuousProof` or `Cause(InconclusiveCause)`), and `ProofResultEnvelope`, carrying the O-16 category, the terminal record, the `backend` member (O-19) and the typed `inconclusive` cause (`kani_vacuous_proof`, `replay_parity` or `replay_refused`; amended by ADR-018 §1: also `bound_reached`, `induction_not_closed`, `undecided_successor`, `no_initial_state` and `certificate_rejected`); amended by ADR-028: `ProofBasis` also has `ExactValue` and `ValueBounds`, and the incomplete causes include `precision_budget`. IR: `KaniOutcome` with `KaniOutcomeKind` (10), which defines no terminal-record type of its own. |
| Serialized authority | FSpec FR-331 `filament.backend-provider/v1` `results`, `dispositions`, `counterexamples`, `accounting`, manifest and tool lock. |
| Conversions | Kani run → `KaniOutcome` (IR). `KaniOutcomeKind` with the E9 replay result of a `Counterexample` (settlement or `ReplayRefusal`) → FSL `TerminalValue` (CG, O-16 proof column, C-09). `TerminalValue` → O-16 category (FSL `TerminalValue::category`, one exhaustive map). FR-331 → FSL envelope (#231, C-23). |
| Validation and diagnostics | Exactly one terminal record per `request_index` (AD-016); unknown version, duplicate keys and non-canonical encodings refuse before consumption (FR-331). |
| Equality | lexical over the RFC 8785 encoding of the FR-331 result-identity members (artifacts, results, execution provenance). |

#### O-25 Counterexamples and witnesses (OBS-027)

Two witness objects exist; they are different concepts, not duplicates.

| Field | Backend witness | Separating witness |
| --- | --- | --- |
| Owner | FSL `fsl-replay` `Witness` (FR-070), OQ-H ruling. CG's backend adapter parses the Kani run output into the transcript `Witness::parse` admits. IR's `src/kani/witness.rs` copy (IR PR #139) is deleted. | FSL replay executor produces it; FSpec FR-351 defines it |
| Public type | `Witness{transcript}`. `transcript` is the only stored field. `harness_symbol()`, `check()`, `check_text()`, `concrete_values()` and `decode(&[WitnessBinding])` are derived from it on every call. `parse` selects the single assertion block; cover and unwinding playback refuse (AD-016 allow-list). | FSpec FR-351 record: deciding element, index, value path, trace position |
| Admission | A `Witness` is admitted only through `parse`, including on deserialization: the stored transcript is the selected, trimmed assertion block, and a transcript that differs from its own selected block refuses. A malformed or cover transcript never reaches an accessor. | FSpec FR-351 and FSpec FR-352 readers |
| Carrier | FSL: `WitnessEnvelope.source: ReplaySource` (FR-070), with `Witness(Witness)`, `Input(values)` and `ProtocolAssumption(ProtocolAssumptionWitness)` variants. The first two keep the O-25/FR-323 target; the protocol-assumption arm carries FSL's checked refinement identity as `ReplayTarget::ProtocolRefinement`, `backend: fsl-analyze`, and no transcript or backend-evidence authority. CG builds `Witness` and `Input` envelopes from its backend run or corpus input; FSL `fsl-analyze` builds the protocol-assumption envelope from FR-148's paired product outcome. IR defines no packet or `ReplaySource` of its own (OQ-H). For `Witness` and `Input`, an FR-331 `counterexamples` entry names either the transcript's `artifacts` entry, whose assignments are its decode and are not stored, or the canonical assignments of a counterexample with no transcript (QC-6). `ProtocolAssumptionWitness` remains in the typed FSL inconclusive cause/replay payload carried by the FR-071 request and FR-072 result and replayed by FR-145; it is never an FR-331 `counterexamples` entry or an FSpec refinement-failure payload. This replaces the AD-016 Packet row `witness: Option<Witness>` (QC-20). | `native-run-result/2` (FSpec FR-352) for `Witness` and `Input`; typed FSL replay request/result payload for `ProtocolAssumption` |
| Identity | lexical over the admitted transcript | declared over its components (deciding element, index, value path, trace position); the deciding value compares under O-13 semantic equality |
| Implementing ticket | #231 built `Witness`, `ReplaySource` and the counterexample envelope that stores the transcript (FR-070): `transcript` is private and `Witness::parse` is the only constructor. IR deletes its copy (OQ-H, TK-04). CG's backend adapter owns the Kani transcript parser that feeds `parse`. | #231 builds the common record carrier; #186 adds only its state-specific payload |

Replay source. With `ReplaySource::Witness`, the replay input is derived from
the transcript by `decode`; no separate input is stored, so the two cannot
disagree. With `ReplaySource::Input`, the counterexample did not come from a
backend transcript (a corpus counterexample). It is replayed from its stored
input, its agreement settles the AD-016 WP9 category
`reproduced-without-witness`, and it never counts as backend evidence. ADR-011
E9 is aligned to this rule.

With `ReplaySource::ProtocolAssumption`, the input is FSL's typed
`ProtocolAssumptionWitness` from the admitted FR-148 product. It carries the
checked refinement identity, exact source-typed assumption identities, and
paired lasso or finite prefixes for replay. FR-071 carries it in the typed
FSL replay request and FR-072 retains it with the typed FSL inconclusive
cause/result after FR-145 replay. It is not a backend transcript, is not an
FR-331 `counterexamples` entry or an FSpec FR-379 `RefinementFailure`, and can
settle only the typed FSL inconclusive outcome.

The counterexample packet and the #231 envelope carry, for deterministic replay:

- the obligation identity (O-09, with its declared per-argument domains) and the
  clause node id;
- the selected function's `QualifiedName` (the replay selection, OQ-5 ruling);
  for a frame packet, ADR-017 PF-4 fixes what `clause_node`, the occurrence
  key and the obligation identity hold, and `replay_frame` reads no selected
  function (ADR-017 Q-4);
- the occurrence key of the failing node (O-07, QC-8);
- the `package_id` of the package the harness was generated from, and the
  `RawSourceRef` labels in its `sources`;
- the semantic profile selections of the proving run (FSL FR-071's closed
  known set, role `replay.semantic_profile_selections`). They are not the
  package's `profile_selections` entries: each entry is a clause-profile
  law (a role and a `DefinitionRef`) that the packet binds through
  `package_id`, and no packet member copies it. A packet with no proving run (a function-value parity claim, FSL
  FR-484) carries the empty list;
- the proof bounds and declared domains;
- the `backend` member (O-19);
- the trace position, where the family has one;
- the `ReplaySource`.

A packet missing any member is refused at reconstruction
(`WitnessEnvelope::reconstruct`). The members are FSL's (FR-070); the obligation
identity is FSL's `ObligationIdentity` type. CG builds it for its clause,
application and per-step obligations; FSL issues it for selected function
contracts and operation frames (O-09). CG uses the resulting value directly
(OQ-H).

Conversions: `Witness` + `KaniObligationIdentity.arguments` → `WitnessBinding`s
→ typed `WitnessValue`s (FSL `Witness::decode`) → reconstructed arguments keyed by
`WireNodeId` (CG reconstruction, lossless widening, C-11). The layer-6 `replay`
facade converts each `WireNodeId` to a `NodeKey` by lookup in the recompiled
package at E9. The join between witness rows and parameters is by
declared identity, never by position: harness argument order equals
`arguments` order; each binding names its parameter node id; reconstruction
keys each value by parameter node id and orders the call arguments by the
function's declared parameter positions. A binding with no parameter, a
parameter with no binding, or a width or type mismatch refuses. `decode`
refusals carry the packet's obligation identity as provenance, not placeholder
strings. The FSpec FR-351 record's deciding element is a kernel `Value`; its value
path names members by O-06 member identity, never by collection position.

`decode`'s input and output types, `WitnessBinding` and `WitnessValue` (with
`WitnessValueType`), are FSL's and live in `fsl-replay` next to `Witness`
(OQ-H). `decode` is a `Witness` method, and an FSL method that took or returned
an IR type would need a `fsl-replay` → IR root dependency. IR defines all
three today in its `src/kani/witness.rs` (IR FR-039), beside the `Witness`
copy it deletes, and deletes them with it; CG builds bindings from
`KaniObligationIdentity.arguments` against FSL's types. `fsl-replay` has no
dependency on the IR root crate. A `WitnessBinding` names its parameter node
id and its `WitnessValueType` (`Boolean` or `I64`); `decode` returns one
`WitnessValue` (`Boolean` or `Integer`) per binding, in binding order. The
`ReplaySource::Input` arm's canonical assignments carry the same
`WitnessValue`.

Envelope invariant (#231): the counterexample envelope stores the backend
witness as its admitted transcript only. Every other witness fact the envelope
exposes is derived from that transcript, so an envelope cannot disagree with its
own backend evidence, and a round trip preserves the stored transcript byte for
byte.

The AD-016 Replay-ownership row lists five `Witness` fields; this decision
stores one and derives four (QC-13).

#### O-26 Replay requests

| Field | Decision |
| --- | --- |
| Owner | FSL owns the typed request type (`ReplayRequest`, FR-071) and every packet member it copies (`ReplaySource`, `ObligationIdentity`, O-25), in the ADR-011 layer-6 `replay` module (#231, OQ-H). CG's replay adapter builds the request from the FSL envelope (reconstruction, agent-ix/filament-contract-codegen#50). IR takes no part in a replay request. |
| Implementing ticket | #231 for the typed request and its round trip. agent-ix/filament-contract-codegen#50 for C-12. The executor entry (C-13) is TK-01. |
| Public type | Typed replay request. It is the O-25 packet plus the #231 envelope members, and nothing else: from the packet, the exact FR-322 package reference (`package_id`, source labels, and one `dependencies` entry per `dependency_selections` entry naming that dependency's identity, `package_id` and source labels, ADR-015 D-4), the selected function's `QualifiedName` (OQ-5 ruling), for a function selection the occurrence key of the failing node (O-25, FSpec FR-323 `occurrence_key`), which selects the claim the replay decides (the function's `declaration` occurrence for its function contract, an application's `expression` occurrence for that application's claim, FSL FR-098), the `ReplaySource`, the `obligation_identity` (the O-09 obligation identity: for a function selection, the obligation of the claim its occurrence key selects, the function contract or an application's; a process provider's is FSL FR-290's; as on the frame and state-clause paths) and the `backend` member (O-19); from the #231 envelope, the state environment, caller-owned value and search limits, finite deadline, and the S1 to S4 stage limits copied from the proving run (QC-8). The `ProtocolAssumption` source uses FSL's checked `ProtocolRefinement` target and FR-148 witness payload, with no function occurrence key or FSpec FR-323 function/frame/state-clause target. FSpec fixes the outcome → verdict map per O-16 category (FR-323, QC-8), and `Undefined` and `FamilyOutcome::FamilyEvaluated` never count as agreement. Arguments are keyed by parameter `WireNodeId`, taken from the `ReplaySource`; the `replay` facade converts the keys to `NodeKey`s (O-04). The packet and the replay request are separate types. |
| Serialized authority | FSpec FR-323 `filament.native-runtime/v1` (`package`, `selection`, `state_environment`, `limits`, `replay`), plus the byte provision QC-1 adds (sources and definitions keyed by source labels, domain packages by identity). |
| Conversions | Packet + #231 envelope members → request (CG, C-12); CG copies them and invents no member. Request → execution (FSL executor, C-13): the executor obtains every source, definition and domain-package input from the byte provision the request names, by source labels or package identity. It never reads a path, environment variable or search location. It recompiles under the stage limits the request carries, resolves the `QualifiedName` by name lookup in the recompiled package's declarations (OQ-5 ruling), selects the claim by the occurrence key, and calls the selected function. `CheckedPackage::call` admits the arguments before any evaluation. |
| Validation and diagnostics | An input absent from the byte provision (`missing_import`/`missing-selection`, naming the requested source labels or package identity and where the package reference names it); a selection naming no function node; a function selection with no occurrence key (`invalid_runtime_input`/`missing-member` at `/replay/occurrence_key`, FSL FR-071); an occurrence key that selects no claim of the selected function (`ClaimOccurrence`, `missing_declaration`/`missing-name`, FSL FR-098); arity or type mismatch; a value outside the declared domain (an `InputRefusal`, carried by `replay` as a `StageFailure::Refused` cause, which yields no parity verdict; C-09 gives the item's terminal value); a recompile that reaches a stage limit (`LimitExceeded`); and a limit above the reader limit (`invalid-request`, exit 20: the request asks for more than the reader allows, which is invalid input, not an exhausted limit) each refuse with a structured outcome and no partial substitute. |
| Equality | lexical over the RFC 8785 encoding of the FR-323 request-identity members (package, selection, inputs, limits, options). |

#### O-27 Replay results

| Field | Decision |
| --- | --- |
| Owner | FSL owns the result type (`ReplayResult`, FR-072) and the executor produces it and settles parity in each arm result's `settle` (FR-072). The orchestrating driver (ADR-011 T-13) calls the executor. CG's parity comparator builds its sealed backend-evidence verdict only from an agreeing `Witness`-arm result (AD-016 Replay-ownership). IR takes no part in a replay result (OQ-H). |
| Implementing ticket | #231 for the common result type and record carrier; #186 for its state-specific payload. |
| Public type | One typed per-item result carrying the O-16 category, the evaluated value, the FSpec FR-351 separating witness when the settlement basis is decisive, and the resolved nested regions (O-12). Its arm sum includes `Witness`, `Input`, observed-temporal and `ProtocolAssumption` results; the last carries its typed non-proof cause and paired witness data and can settle only inconclusive, never an FSpec refutation. Parity compares completed semantics and deterministic value-limit and search-limit outcomes under the same package and input domain, each verdict taken from the FSpec outcome → verdict map per O-16 category (QC-8); a disagreement is `inconclusive` with a typed cause and is never repaired (AD-016 arrow 7). Agreement on an `Input`-sourced packet settles `reproduced-without-witness` (AD-016 WP9), not backend evidence. |
| Serialized authority | For `Witness`, `Input` and observed-temporal replay, the result goes in the FSpec FR-323 envelope: one entry per item, with the per-item disposition and nested FSpec FR-351 record where applicable (OQ-2). FSpec FR-352's `native-run-result/2` is the native run result wire, `/1` plus the FSpec FR-351 witness (AD-014; ADR-031 SW-10); it does not carry the replay result. The FSL `ProtocolAssumption` result and its witness remain in the typed FSL inconclusive cause/replay payload defined by FR-070/071/072 and FR-145; neither is encoded as an FR-331 `counterexamples` entry or FSpec refinement failure. Each arm result carries its own `settlement` (#231; AD-016 as amended by agent-ix/filament-specification#140, QC-7). |
| Conversions | kernel `Outcome` → per-item disposition (total, category-preserving, O-16, C-08). |
| Validation and diagnostics | A `contract_version` other than FR-323's refuses. |
| Equality | lexical over the RFC 8785 encoding of the FR-323 result-identity members. The embedded FSpec FR-351 record compares as in O-25. |

### 3.1 Stage contracts for ADR-011

ADR-011 (#209, FSL PR #235) leaves eight questions to #211. Each row below
decides one. The O rows above hold the full decision where one exists.

| ID | ADR-011 question | Decision |
| --- | --- | --- |
| T-1 | Typestate encoding and names for the S2, S3 and S4 outputs | One distinct nominal type per stage output, each with private constructors in its stage module. No type is generic over a state parameter, so no `impl` block can accept two states. S1: `LosslessCst`. S2: `ParsedSource`. S3: `CheckedGraph`, new. S4 in-process: `CheckedPackage`, defined in layer-4 `package` (ADR-011 §4), with `call` and `evaluate` methods of the `CheckedPackageEvaluation` extension trait that `value::expression` defines and implements for it (ADR-011 §4; callers bring the trait into scope; AD-016 Owner decision 6 keeps the name `CheckedPackage::call`). S4 wire: `EmittedPackage`, the v2 bytes with their `package_id`, new. I2: `ImportView`, defined in layer-3 `library` and built only by `ImportView::of(&LibraryPackage)`, new. The layer-4 `package` reader reads bytes into a `LibraryPackage` and calls down into `library`. `ImportView` is not checked typestate (R-10). The only conversions are S2 → S3 (checker), S3 → S4 (link step), S4 → wire (emitter), wire → `LibraryPackage` (`package` reader) and `LibraryPackage` → `ImportView` (`ImportView::of`, `library`). #213 S-3 builds them (O-15). |
| T-2 | The binding form for the verified binding, and whether I2 re-checks declarations | The binding is the package's identity and version. The reader carries the FR-322 `package_id` wire member as an opaque string; it computes no hash. For E3, I2 re-checks no declaration: `ImportView` exposes the verified package's exported declarations as data, and the importing check refers to them by T-3 keys. For E9, the executor re-checks every declaration: it recompiles the source through S1 to S4 (O-26). No `CheckedPackage` is built from wire bytes. ADR-011 applies this (Q209-8). |
| T-3 | The canonical cross-package node key | `DeclarationKey{package, node}` does not serve: it names domain-package declarations only (O-03). A bare `NodeKey` names no package (O-04): a declared node's key is unique across owners and shared by the packages of one owner, and a builtin or anonymous type's key is shared across packages. One check admits one `package_id` per owner. A structural `NodeKey` names its package, so an I2 reference is a `NodeKey` whose `package` component is the dependency's `LibraryName`; `ImportView` holds these keys as `(name, NodeKey)` data. Equality is structural: package, path and ordinal compare in that order. The v2 member for a reference into a dependency package is FR-322's `dependency_reference`, which has this shape (QC-10). |
| T-4 | Stage outcome and refusal types, the limit cause and the internal-fault kind | Stages S1 to S4 and the I2 reader return `Result<Staged<T>, StageFailure<C>>`. `Staged<T>` carries the output and its warnings. `StageFailure<C>` has three variants: `Refused{causes, diagnostics}` with at least one typed cause `C` of that stage (O-17), `Limit(LimitExceeded)` and `Fault(InternalFault)`. A limit names its cause, setting, configured bound, needed amount and `Locus` (T-5) when available. Evaluation and replay stops use the same `StopRecord` shape, including call stack and position with optional build-specific steps. A locus is absent only where no producer can know it: a position in a tree not read from a source unit, the I2 reader's own artifact byte ceiling, and an IR limit IR reports no position for (FR-096). Each compiler, reader and evaluator enforces its own discrete counts; there is no shared accounting contract or work-unit pool across stages. Finite deadlines and direct cancellation use the same stop record. `InternalFault` names the stage and violated invariant by a stable identifier; it maps to the O-16 internal-failure category and is never a `Refusal`. `CheckedPackage::call` and `CheckedPackage::evaluate` admit arguments before evaluation and return `Result<Evaluation<Value>, CallFailure>`, with `CallFailure { Input(InputRefusal), Fault(InternalFault) }`; `replay` carries `Input` as a `StageFailure::Refused` cause and `Fault` as an internal fault. The layer-6 `replay` facade and layer-R `route` module return `Result<Staged<T>, StageFailure<C>>`, each with its own cause type. The types live in F `diagnostic`: `InternalFault` is built by #213 S-5a (landed, #258); `Staged<T>`, `StageFailure<C>` and `LimitExceeded`/its limit-kind enum are #213 S-5b's. Catalog codes for each limit cause and internal fault are QC-11. #225 renders them to exit codes. |
| T-5 | The foundation `diagnostic` locus type (DA-13) | `Locus` has three variants. `Region(SourceRegion)` is the O-07 region (`RawSourceRef`, byte start, byte end). It names a position in a source FSL reads itself: S0 to S2 name their spans, and S3 and S6a name a `filament_semantic_value::location::ExpressionLocation` resolved through the unit's form spans (O-12, FR-096). `Occurrence(Location)` is the kernel location tag (node id and occurrence key, O-12). It names a position that reaches FSL as an occurrence key, such as the counterexample packet's (O-25) at the `replay` facade, and resolves to regions through the source map when rendered. `Artifact{identity, pointer}` is the artifact's document identity and a JSON pointer into that artifact, used by wire readers. F depends on K, so `Locus` uses the kernel `Location` directly. A stage converts its own position into a `Locus` when it emits a diagnostic (ADR-011 §6.1). #213 S-4 builds it. |
| T-6 | The kernel edge cuts for X-1 | Each payload either moves into `filament-exact` as a component type of an AD-016 kernel-row type (QC-15), or its variant leaves the kernel type. The `Reference` payload moves in: a `UniverseId`, an `EffectiveId` and an `ObjectId` (O-05). `UniverseId` is the structural key of the object's universe (the sorted effective keys of its object types), one universe per connected supertype component (OQ-C and OQ-E rulings). `ObjectId` is the authored object identity (FSpec FR-204; non-empty per FR-035) as exact UTF-8 (OQ-C ruling). The `Quantity` payload moves in: magnitude and a `UnitId`, with no reference to `quantity` declarations. `UnitId` is a tagged structural value with equality restricted to two forms: a declared unit carries its node key (`NodeKey` over the `filament.unit-node/v1` preimage), and a compound unit carries its ordered `{unit, exponent}` terms (FSpec FR-142). The kernel holds the declared unit's key as an opaque value under its tag and names no declaration type. FSL `semantic_value` mints every `UnitId`, including the compound result of a quantity multiplication, division or power, which stays in `semantic_value` over the unit graph; the kernel's quantity operations take the identical unit and mint none. A consumer that adopts the kernel (TK-03) and forms a compound unit builds the FSpec FR-142 compound-unit term list itself. Equality is lexical on tag, then value, so a declared unit and a compound unit are never equal (R-04; OQ-B ruling). The `Enum` payload moves in as the O-14 sum shape: an enum value is a `VariantId` and its rank in the canonical member list, with no `NodeKey` (OQ-D and OQ-F rulings). The `Population` payload moves in as the O-13 Population row's shape: a `PopulationId` only, with no `PopulationBinding`. `VariantId` and `MemberId` are opaque structural-key newtypes with no dependency on `check` (QC-15); FSL builds their keys. `PopulationId` is likewise an opaque structural-key newtype, with no dependency on `model` (QC-21); FSL `model` computes it, exactly as it computes `EffectiveId` (O-05), and only `model` calls its constructor (ADR-011 T-12). `PopulationId` is the `NodeId` of the declared population's `relation`/`population` node (FR-201 "Structural identities"); the binding, anchor, declared maximum, member set and admission role are not components. `ValueType::Population` keeps its `u64` count only (AD-016 model row); `Value::Population` carries `PopulationId`, never `PopulationBinding`, which stays in `model`. Any other `model::population` payload -- membership, closure and `allInstances`/`lookup` state -- leaves the kernel type and stays in `model`. In `Refusal`, the `expression::WrongSnapshotCause` variant leaves: it becomes an evaluation cause of `ProtocolClause`, the family that owns `Pre` (ADR-012 §4.3), defined in `value::expression` and mapped through its own `catalog_code()` (O-16, O-17). A family that does not evaluate natively (`Relation`) is not an S6a input, so no family-dispatch cause exists (O-16); family causes are never kernel causes. `diagnostic::Code` leaves: the kernel `Refusal` carries the kernel's own typed cause, and FSL F `diagnostic`, which holds `CatalogCode` and the O-16 category type, maps that cause to a code. `NodeKey` and `EffectiveId` minting follows O-04 and O-05: one public constructor from the structural key, so the preimage types and JCS stay in FSL and the kernel imports none of them. `collection`, `equality`, `division` and `ieee` then import only kernel types. Code that needs a `definition` or `model::key` value stays in `semantic_value` and passes the kernel shape in. #213 S-1 makes the cuts as part of X-1. |
| T-7 | Which crate holds the FR-331 routing vocabulary | FSL `fsl-route` owns the shared `Candidate`, `Mode`, `EvidenceKind`, `ProviderOrigin`, `BackendDescriptor` and `BACKEND_PROVIDER_CONTRACT` definitions. Codegen uses those FSL types directly. The FSpec FR-331 bytes remain the wire contract: the shared Rust definitions do not change member names or values. Codegen's negotiation envelope is a distinct type named `NegotiationDescriptor`; it embeds the FSL `BackendDescriptor` and carries Codegen-only bounds and profile data. Codegen's cause-preserving settlement type is `SettlementDisposition`; FSL's routing `Disposition` remains the smaller status input to `route`. These distinct types describe different data and are not duplicate vocabulary. `Capability` remains separately decoded from its FSpec FR-290 spelling by FSL and Codegen (C-24). |
| T-8 | The executor key | Ruled 2026-09-19 (OQ-5), as O-26 states: the replay request carries the selected function's `QualifiedName` (O-11), and E9 resolves it by name lookup in the recompiled package's declarations. It keeps AD-016 arrow 7 unchanged. ADR-011 E9 is aligned to this. |

### 4. Boundary conversions

Every conversion below is total over its admitted input and refuses everything
else with a typed cause (R-07). "Test" names the evidence and who supplies it.
C-05, C-06, C-09, C-15 and C-20 each carry `cargo mutants` evidence on their
mapping functions: a surviving mutant in any of them fails the gate, and no
mutant is allow-listed (ADR-012 §5.3).

| ID | From → To | Owner | Loss and provenance rule | Test |
| --- | --- | --- | --- | --- |
| C-01 | FCD semantic IR bytes → `DomainPackage` | FSL `model::intake` | Keeps every declaration key, `Locus` → region | #131 intake test over an FCD fixture, including the `filament/native` refusal |
| C-02 | `DeclarationKey` → `NodeKey` | FSL checker | One-way mint through the `ModelOwner` preimage; recorded as model correspondence | Model-owned node-identity vectors (QC-3); #213 S-2 test against them |
| C-03 | `CheckedPackage` → `filament.checked-package/v2` bytes | FSL emitter | A family with no v2 arm fails to compile; no partial package | Emitter test against the v2 positive fixtures on the members they fix (FR-093 "Comparison with FSpec's v2 positive fixtures", FR-093-AC-13, TC-416), FSpec TC-233 as reference (emitter ticket ADR-011 T-8) |
| C-04 | v2 bytes → IR `CheckedPackageV2` | IR | Refuses under FR-322 codes; ids read-only | IR TC-048; FSpec TC-217 |
| C-05 | v2 checked forms → IR value type, `ClauseKind`, `Operator` | IR | Total `From`, no `_` arm | IR test enumerating every v2 form; `cargo mutants` on the mapping functions |
| C-06 | IR `ClauseKind` (6) → RT observation kind | RT | Each of the six kinds maps to an RT kind or refuses with a typed cause; none is dropped | RT test over all six IR kinds that fixes RT's mapping table (RT work, no ticket, §7); `cargo mutants` on the mapping functions |
| C-07 | v2 literal ↔ kernel `Value` | FSL emitter, kernel | v2 literal → `Value` is total over the closed `value_kind` set. `Value` → literal is total over the values that have a `value_kind`; any other value refuses with a typed cause. Exact round trip on that set | Round trip of every `value_kind` in the v2 positive fixtures and FSpec complete-value vectors (#213 S-1) |
| C-08 | kernel `Outcome` → FR-323 disposition | FSL executor | Category-preserving (O-16) | One adverse test per O-16 evaluation row (#213 S-1) |
| C-09 | `KaniOutcomeKind` with the E9 replay result → FSL `TerminalValue` | CG | One exhaustive map, O-16 proof column. A `Counterexample` maps to `Refuted` only when its `WitnessArmResult` settles `ReproducedWithEvaluatedWitness`; one that settles `Inconclusive` maps to `inconclusive` with cause `replay_parity`; a replay refusal maps to `inconclusive` with cause `replay_refused` and the refusal's catalog code; a replay fault maps to `Failed`. A vacuous Kani proof maps to `Proved { basis: Checks { success_checks: 0 }, certification: Certified }`, which keeps its check count; `TerminalValue` has no separate vacuous variant, and `TerminalValue::category` puts `Proved { basis: Checks { success_checks: 0 }, certification: Certified }` in the `Inconclusive` category with cause `kani_vacuous_proof` (`TerminalValue::vacuous_proof_cause`) | CG test enumerating all ten kinds against O-16, and a `Counterexample` under each `WitnessArmResult` settlement, under a replay refusal and under a replay fault, plus a run mutation of the map that loses the check count (a vacuous proof mapped to `Proved { basis: Checks { success_checks: 1 }, certification: Certified }`, so its category becomes `Success`) and turns C-09 red; `cargo mutants` on the mapping functions |
| C-10 | Kani run output → transcript → `Witness` | CG backend adapter (parser), FSL `Witness::parse` (admission) | Stores the selected, trimmed assertion block; cover and unwinding refuse | FSL FR-070 admission tests; #231 byte-for-byte envelope round trip |
| C-11 | `ReplaySource` + bindings → reconstructed arguments keyed by `WireNodeId` | FSL `Witness::decode`, CG | `Witness` decodes its transcript; `Input` carries the canonical assignments. Lossless widening; join by parameter `WireNodeId`; mismatch refuses. The `replay` facade converts the ids to `NodeKey`s at E9 (O-04) | AD-016 seed counterexample vector; CG widening test at `i64::MIN` and `i64::MAX` (agent-ix/filament-contract-codegen#50) |
| C-12 | Packet + #231 envelope members → FR-323 replay request | CG | Copies every O-25 member and the envelope's state environment and accounting limits, and the S1 to S4 stage limits copied from the proving run; invents none (O-26) | CG contract test (agent-ix/filament-contract-codegen#50); #231 round trip of the request type |
| C-13 | Replay request → execution | FSL executor | Label-keyed inputs, select by `QualifiedName` lookup (OQ-5) | Executor tests (TK-01): a missing input refuses |
| C-14 | Occurrence key → nested regions | FSL | Through the occurrence-key-keyed source map (O-07) in v2: occurrence key → regions | Source-map lookup test over the v2 positive fixtures (#213 S-4) |
| C-15 | Typed cause → catalog code | every layer | Exhaustive, no `_` arm | Per-layer `catalog_code()` totality test against the catalog; `cargo mutants` on each `catalog_code()` |
| C-16 | RETIRED (no hash record; FSL carries FSpec hash-valued wire members as opaque strings) | none | none | none |
| C-17 | `DomainPackageRef` → v2 `model_root` node → IR `CheckedDomainPackageRef` | FSL emitter, IR | Read-only on the IR side | IR reader test on the v2 fixtures |
| C-18 | Checked member → v2 `OperationMember` | FSL emitter | Total over the seven variants | #213 S-2 test per variant |
| C-19 | Clause node id → `KaniObligationIdentity` | CG | Adds kind and arguments; no re-mint | CG test that one clause with two kinds yields two identities |
| C-20 | IR `ClauseKind` → CG obligation kind | CG | Exhaustive | CG test over all six IR kinds; `cargo mutants` on the mapping functions |
| C-21 | Embedded-body span → document region | FSL source stage | Keeps the document's `RawSourceRef` (FR-001) | #213 S-4b test on an embedded body |
| C-22 | kernel `Value` → finite harness domain | CG | In-domain only; otherwise `requires-bound` or refusal, never narrowing | CG adverse test with an out-of-domain value |
| C-23 | FR-331 terminal record → FSL proof-result envelope | FSL (#231) | Category-preserving (O-16) | #231 test per O-16 proof row |
| C-24 | Capability wire string ↔ layer capability enum | each consuming layer | Total; unknown value refuses | Per-layer test over the agent-ix/filament-specification#134 (FR-290) vocabulary |
| C-25 | Authored bound → negotiation disposition | CG | Never narrows an unbounded domain | CG tests with an unbounded domain: `requires-bound` with an available finite bound, `unsupported` (warned) without one, and no narrowing |
| C-26 | Checked type node → kernel `ValueType` | FSL checker | Total over the checked type nodes; a sum keeps each variant's `VariantId`, and an enum's `VariantId` preimage names the enum's node id; an enum shape carries each variant's rank (O-14) | #213 S-3 test per type-node form, including a sum; #213 S-1b for the enum member key and rank (FR-088-AC-11) |
| C-30 | Enum member node key → `VariantId`; unit node key → declared-arm `UnitId` | FSL checker for the enum member key; FSL `semantic_value` for the unit key (`value::unit::UnitGraph::declared_unit_id`, which admits only an admitted unit's key), called by the stage that resolves a quantity unit (T-6) | The same `filament.checked-semantic-node/v1` bytes, typed for the kernel. Admitted only for a node key minted over the `filament.enum-member-node/v1` or `filament.unit-node/v1` preimage respectively; any other node key refuses. No reverse conversion | #213 S-1b test that an enum-declaration or dimension node key is refused (FR-088-AC-11, AC-12) |
| C-27 | `BackendId` ↔ `backend` wire member | #185 registry type, each reader | Identity kept verbatim; the member is the identity alone | FR-075-AC-6 (TC-433, planned): the identity round trip, the verbatim identity and the empty-identity refusal in `fsl-route/src/lib.rs` |
| C-28 | FR-331 provider manifest → FSL `BackendDescriptor` | The driver reads the manifest; FSL `route` (#185) admits what it read | FSL reads no manifest bytes. The driver passes the backend identity, the advertised (kind, mode) labels, the manifest's `domains`, and its `evidence_kinds` to `descriptor_from_manifest`. Admission checks the requested-pair rules, requires nonempty exact evidence kinds `statistical` or `exact` when `probabilistic-satisfaction` is advertised, and refuses defects keyed by backend identity with `invalid_capability` and the applicable cause, including `absent-kind`, `unknown-kind`, `unknown-mode`, `invalid-domains` or `unknown-evidence-kind`. `duplicate-backend` is the registry's refusal at `Registry::register`. It keeps admitted domains and evidence kinds on the descriptor. A defective `domains` (absent while a `bounded` pair is advertised, empty, a kind other than `collection`, `population`, `integer` or `recursive`, or a repeated kind) is refused as `invalid_capability`/`invalid-domains` (FSpec FR-290) | FR-057-AC-8 (TC-155 step 3) and FR-057-AC-12 (TC-155 step 7), `fsl-route/tests/it/routing.rs` |
| C-29 | Candidate set → FR-331 `candidates` (QC-12) | FSL `route` returns the typed value; the FR-331 envelope writer serializes it; CG reads | One value per request item: the candidate list ordered by identity, or the unknown-backend mark. The registry holds at most one descriptor per identity, and a conflicted identity holds none, so a list never carries two candidates of the same identity. FSL defines no candidate-set wire; the member layout is agent-ix/filament-specification#134's | FR-057-AC-8 and FR-075-AC-1 to AC-4 and AC-7 over `CandidateOutcome`; the wire round trip and CG's duplicate-member adverse test follow agent-ix/filament-specification#134 |

Conversions that do not exist: `EffectiveId` ↔ `NodeKey`; any lane-private type
(§6) ↔ its canonical counterpart; v2 bytes → FSL checked typestate; name →
node id after the check stage; one contract version → another; wire bytes →
`CheckedGraph` or `CheckedPackage` (T-2).

```mermaid
flowchart LR
  FCD[FCD semantic IR bytes] -->|C-01 intake| DP[DomainPackageRef and DeclarationKey]
  SRC[FSL source] --> CHK[FSL checker]
  DP --> CHK
  CHK -->|C-02 mint| NK[NodeKey in filament-exact]
  CHK --> CP[CheckedPackage]
  CP -->|C-03 emit| V2[checked-package v2 wire]
  V2 -->|C-04 read| IRP[IR CheckedPackageV2]
  IRP -->|C-05 From| IRN[IR forms]
  IRN -->|C-19 and C-20| CG[CG oracle and harness]
  CG --> K[Kani run]
  K -->|C-09 and C-10| PKT[FSL WitnessEnvelope with ReplaySource]
  PKT -->|C-11 and C-12 plus 231 envelope| REQ[FR-323 replay request]
  REQ -->|C-13 label inputs and key lookup| EXE[FSL executor]
  EXE -->|C-08| RES[replay result with FSpec FR-351 record]
```

### 5. Artifact regeneration

- Each contract has one form (O-22). An artifact is regenerated from source.
- `run` produces `native-run-result/2` (FSpec FR-352, OQ-1 ruling, AD-014). #231
  builds the carrier and #186 the serializer.

### 6. Lane-private representations

These types exist in the native-v1 (lane A), composed (lane B) or simulation
(lane D) lanes. Under R-09 they carry no canonical authority, have no conversion
to a canonical type, and gain no consumer after this record is accepted. Lane
disposition is ADR-011's (§8, Q209-1): lane A retires, lane B converges, and
lane D converges into S6a as the layer-5 `simulation` module, whose `Outcome` is canonical (ADR-017 FP-4). Only the
M-6a paths are deleted before #216; each other lane-private type is deleted in
the change that lands its lane's replacement, and the simulation types when
lane D converges.

| Concept | Lane-private type | Canonical owner |
| --- | --- | --- |
| Declaration identity | `linking::DeclarationKey` | O-04 checked node id |
| Package identity | `NativePackageIdentity` (retired, QSL-1260; no replacement) | O-02 |
| Checked typestate | `checking::CheckedPackage<'a>` | O-15 |
| Types | `checking::types::NativeType`; native-v1 use of `ir::ValueType` | O-14 |
| Values | `runtime::input::ValueNode`, `state::input::Value` | O-13 |
| Clause kind | `syntax::ClauseKind` | O-10 |
| Names | native-v1 use of `ir::SymbolName` | O-11 |
| Spans | native-v1 use of IR `SourceSpan`; the native-v1 `LocatedSpan` rendering of the F-hosted native `Diagnostic`. The native-v1 lane admits source through the F `Source` and `SourceIdentity` and lexes with the spine's `fsl-cst` lexer: it has no source type of its own, so there is no lane-private source type to split off (FR-001) | O-12 |
| Outcomes | runtime `ExecutionOutcome`/`EvaluationOutcome`, state `EvaluationOutcome` | O-16 |
| Diagnostics | `Box<Diagnostic>` 45-variant `Code` | O-17 |
| Budgets | `artifact-work/1`, `temporal-work/1`, `evaluation-work/1`, `native-ref-cost/1-draft` | O-21 |

The string-triple hash record in `state::input` and the byte-hash wrapper are not
lane-private: #213 S-2 removes them (O-18 is retired).

### 7. Layer 2 consumers

| Ticket | Implements | Waits on |
| --- | --- | --- |
| #229 | Aligns FSL's capability specification to the agent-ix/filament-specification#134 vocabulary and wire spelling (O-19). | agent-ix/filament-specification#134 |
| #185 | Capability registry and routing (O-19), including C-28 and C-29 (T-7), and removal of the `requests` backend disposition (ADR-011 SEAM-2). | #213 S-6, QC-12 |
| #222 | Bound taxonomy, derivations and absent-bound meaning (O-21, Q222-1, Q222-2). It runs in parallel with #212 (ADR-012 §1.1). | agent-ix/filament-specification#112, agent-ix/filament-specification#113 |
| #213 | All of O-01 to O-23 that name #213, in the six slices below. | #212 |
| #231 | FSL-side envelopes, in the ADR-011 layer-6 `replay` module and part of its public API, which is CG's only route to them (FB-05): proof-result envelope and FR-331 reader (O-24, C-23), counterexample envelope with the O-25 members, replay request type (O-26), result type and record carrier (O-27), round trips and adverse tests. No replay execution. | #213 S-1, QC-13, QC-1, QC-6, QC-8; the proof-result half also waits on QC-9 |
| #186 | State payload of the replay result (O-27). The `native-run-result/2` serializer and the deletion of `/1` land with the change that lands FR-100's clause runner (FR-312's reader plus `run_clause`) (OQ-1, ADR-031 R-1). | #231 |
| #131 / FSL PR #200 | O-01 intake wiring, O-03 native references as `ValueTypeRef::Native` with an adverse test for the `filament/native` refusal. | FCD PR #200 |
| #215, #226 | R-09 and R-06 static checks. | #209 accepted |
| agent-ix/filament-contract-codegen#50 | C-11 widening, C-12 reconstruction, parity comparison (O-27). agent-ix/filament-contract-codegen#50 uses #231's counterexample envelope and builds no second one, and it targets the FSL executor entry (TK-01), not `runtime::execute`. Amending the agent-ix/filament-contract-codegen#50 body to say so is an owner action. | #231, QC-8 |
| agent-ix/filament-specification#114 | FSpec FR-351 and `native-run-result/2` (O-25, O-27). | — |
| agent-ix/filament-specification#81, spec-objects-business PR #8 (merged), agent-ix/filament-core-data#172, agent-ix/filament-core-data#173, agent-ix/filament-core-data#199 | ADR-010 §7.5 downstream tickets routed to #211; they implement the owners above (compiled-protocol `Model`, object tables, Semantic IR producer and intake shapes) and receive no new ownership decision here. | — |

Proposed #213 slices, in order. The split itself is an owner action on #213.
Each Gate cell names the immediate slices and FSpec items this slice's own
deliverable cannot compile without; a transitive gate (for example S-1,
reached through S-4 → S-3 → S-2 → S-1) is implied by the chain and is not
repeated in the cell. A Gate names a dependency whether or not it has landed,
and a sibling slice is named explicitly, since only ancestors on the chain
are implied. A slice's objects may mention a later slice's type in
prose without gating on it, when the code that touches that type is a
separate, later ticket (for example the v2 emitter, ADR-011 M-4) rather than
this slice's own deliverable — that carve-out restates the same rule rather
than excepting it: a Gate cell records compile dependency, nothing else. A
slice that would compile while remaining functionally incomplete is not
resolved by gating it on the slice that completes it; the incomplete work is
assigned to the slice that can do it instead. That is what O-05 and O-15
already do with `value/model_query.rs`: the node-id → `DeclarationKey`
direction is S-3's, not a gate on S-2 (Consequences).

| Slice | Objects | Gate |
| --- | --- | --- |
| S-1 | `filament-exact` kernel (ADR-011 X-1), exactly the AD-016 kernel row: O-04 `NodeKey`, O-13 values, O-16 kernel outcome and refusal types, `Origin`/`Location`, the kernel bound value types (O-21), and the QC-15 `Value` component types, with the T-6 edge cuts (ADR-011 X-1). It did not remove the FSL `negotiate_*` copies from `division` and `ieee` itself; #213 S-1b has since removed them, and has since deleted `value::division` (K2, #339) and `value::ieee` (O3) as modules entirely, so neither file exists to cite any more — the predicates themselves stay in RT (OBS-004). It leaves the FSL `value` kernel's byte-identical duplicate copies (`CollectionKind`, `Integer`, `IntegerInterval`) in place; a separate consolidation removes those and moves `AbsenceMode` into F. `CatalogCode` and the category type are S-5a's, in F `diagnostic`. `filament-exact`'s `ValueType`/`Value` are a redesigned target shape, not a byte-identical duplicate of the FSL copy (their `Enum`, `Reference` and `Quantity` payloads diverge), so consolidating them is not S-1's or that consolidation's removal. #213 S-1b owns `ValueType`/`Value`. If it exceeds one bounded effort it splits into values and outcomes first, then stop records and location. | TK-10 (QC-15, QC-21) |
| S-2 | Identities: O-01 single selection, O-02, O-03 rework, O-05, O-06, O-18 retired | S-1, #131 merged, QC-15 (adds `EffectiveId` and the reference identities to the kernel), QC-3, QC-5 |
| S-3 | Typestate, clause and type: O-08, O-09 clause id, O-10, O-11, O-14, O-15, T-1, T-3 | S-2, QC-10 |
| S-4 | Provenance: O-07, O-12 occurrence-key-keyed source map (O-07), T-5 `Locus`. Landed (#399). | S-3 |
| S-4b | Source references: FR-001's four-label `SourceIdentity` for every source admission, spine and native-v1, and the `RawSourceRef` S0 mints from it; S0's refusal regions (FR-001-AC-8); FR-010's `parse` and `format` grammar; the native-v1 request wire, native-run-result/1, native-linked-package/1 and native-state-input/1 with their schemas and test vectors, each carrying the four labels (FR-026, FR-027, FR-031, FR-018, FR-024), with `docs/native-runtime-inputs.md`; the consumers of those labels, the verified package reader and its bindings (FR-020) and the static package identity, whose manifest source identity gains two labels (FR-021); package declarations and the `CheckedGraph` carrying the unit's `RawSourceRef`, their `SourceOwner` taken from it, for the M-4 emitter to emit as the `sources` entry; O-12's `LocatedSpan` replacement in the canonical S0 to S2 diagnostics; C-21. The replay executor's recompilation under the reference's labels (FR-001) is TK-01's (the replay recompilation, ADR-011 §2 S8), not S-4b's. | S-4 |
| S-5a | Refusals: O-17 FSL `catalog_code()`, the `CatalogCode` and O-16 category types in F `diagnostic`, T-4's `InternalFault` — no `Locus`. Landed (#258). | S-1, QC-11 |
| S-5b | Refusals and readers (FR-096): O-17 `RefusalRecord`, T-4's `LimitExceeded`/`LimitKind` and `Staged<T>`/`StageFailure<C>`, O-22's I2 reader — all carry `Locus` (T-5). The check-stage loci resolve through the unit's `RawSourceRef` (S-4b) and the forms' spans (FR-091-AC-10). The I2 reader's loci need `Locus::Artifact{identity, pointer}` (S-2) and three IR reader changes (FR-096 Dependencies). | S-5a (landed, #258), S-4 (landed, #399), S-4b (landed, #408), FR-091-AC-10 (landed, #413), QC-11 (met), QC-28 (met) |
| S-6 | Bounds, modes and capability: O-19 `Capability`, O-20 request representation, and the #222 bound types (O-21) that ADR-014 §11 names | S-1, ADR-014 (#222) accepted, agent-ix/filament-specification#134 |

Work that this record assigns and that no ticket owns is listed in §8
Tickets to open at #212 (OQ-4 ruling).

### 8. Open questions

FSpec changes this record requires. Each blocks the named work until it merges.
Each is filed as the ticket named in Tickets to open at #212 below; QC-12 is
already agent-ix/filament-specification#134 scope item 4. #212 can pass with them
open, because each names its contract owner (FSpec) and the blocked work.

| ID | Change | Blocks |
| --- | --- | --- |
| QC-1 | FR-323: a byte provision for the source, definition and domain-package inputs a replay recompiles, keyed by source labels or package identity (amended: the `package` reference carries labels only). | #231 request type, TK-01 executor, agent-ix/filament-contract-codegen#50 |
| QC-2 | **RETIRED (FSL uses no hash domain; EffectiveId and the other model identities are structural keys).** | none (retired) |
| QC-3 | Node-identity vectors with `ModelOwner` owners for general model declarations. FR-094's model declaration node vectors M1, M3, M4 and M5 equal FSpec's published `model_declaration_nodes` vectors (`model-member-type-vectors.json`); its clause-function vectors C1, C2 and C4 to C6 remain FSL's proposal (QC-25). | #213 S-2 (C-02) |
| QC-4 | **RETIRED (the CG obligation identity is the structural O-09 tuple, with `source_span` outside it; no hash domain is requested).** | none (retired) |
| QC-5 | FR-321: a refusal code for a second selection of the same domain-package identity, if the catalog has none. | #213 S-2 |
| QC-6 | FR-331 `counterexamples`: an entry names either the transcript's `artifacts` entry, whose assignments are its decode and are not stored, or the canonical assignments of a counterexample with no transcript, never both (O-25). | #231 counterexample envelope |
| QC-7 | AD-016 WP9 as amended by agent-ix/filament-specification#140: the parity carrier is the `ReplaySource` arm, and each arm has its own result type. | agent-ix/filament-contract-codegen#50 parity, #231 result type |
| QC-8 | FR-323 request and FR-331 `counterexamples`: the replay members O-25 and O-26 add: the `ReplaySource` variant and the rule that an `Input`-sourced replay settles `reproduced-without-witness` and never counts as backend evidence; the selected function's `QualifiedName`; the #231 envelope members (state environment, caller-owned value and search limits, finite deadline, and the S1 to S4 stage limits copied from the proving run); the outcome → verdict map, fixed by FSpec per O-16 category, with `Undefined` and `FamilyOutcome::FamilyEvaluated` never counting as agreement; arguments keyed by parameter node id; the semantic profile selections; the failing node's occurrence key (O-07) in the packet and as a field of the obligation record (O-09); the O-16 vacuity row (`kani_vacuous_proof`), replay-parity row (`replay_parity`) and replay-refusal row (`replay_refused`, carrying the refusal's catalog code) as FR-331 typed `inconclusive` causes, and a replay fault as FR-331 `failed`; the proof bounds and declared domains; the trace position; and the `backend` member (O-19). Remaining work: agent-ix/filament-specification#141. | #231 counterexample envelope and request type, agent-ix/filament-contract-codegen#50 |
| QC-9 | FR-331: the result value for a `supported` item whose Kani run ends in `Refused`, `InvalidInput`, `IncompleteInput` or `Unavailable`, so the item keeps exactly one terminal record with a typed cause (O-16). | CG C-09, #231 C-23 |
| QC-10 | FR-322: the member for a reference to a dependency package's node, (`package_id`, node id) (T-3), if FR-322 has none. Resolved: FSpec FR-322 defines `dependency_reference` as a structural node id `{package, path, ordinal}`, where `package` is the dependency's `LibraryName` and the rest names the declaration in that dependency's own package, resolved only against the named dependency's admitted package and refused `missing_declaration`/`missing-selection` for a `package` absent from `dependency_selections` (FR-322-AC-26). This is T-3's shape. | #213 S-3, the v2 emitter (ADR-011 T-8) |
| QC-11 | `filament.native.diagnostics/v1`: one catalog code per stage limit kind and one for internal fault (T-4), if the catalog has none. | #213 S-5a (the internal-fault code) and S-5b (each limit-kind code) |
| QC-12 | An FSpec wire for the candidate set: per `request_index`, a sorted list of `backend` members or the unknown-backend mark (T-7). FR-331 `candidates` defines both alternatives; the member layout is agent-ix/filament-specification#134 scope item 4. | #185, CG negotiation input |
| QC-13 | AD-016 amendment: the Replay-ownership `Witness` row stores `transcript` only, with the other four facts derived. | #231 |
| QC-14 | AD-016 amendment: the obligation identity is the 3-tuple O-09 states (node key, model identity, ordinal; source span excluded); the obligation kind, the arguments with their domains and the occurrence key are record fields compared field by field at CG equality, not identity members; the AD-016 seed vector is replaced by tuple equality. Landed by agent-ix/filament-specification#140. | CG obligation conformance (TK-05) |
| QC-15 | AD-016 amendment: the kernel row gains exactly these `Value` component types and no other: `EffectiveId` (O-05), and the opaque structural-key newtypes `UniverseId` and `ObjectId` (reference), `UnitId` (quantity), `VariantId` (enum and sum) and `MemberId` (record member). Each has one public constructor from its key, which FSL builds; none depends on `check` or `model` (T-6). QC-22 amends the shapes of `ObjectId`, `UnitId` and `VariantId` and the domain of `UniverseId`. | #213 S-1 edge cuts and S-2 |
| QC-16 | AD-016 amendment: the WP9 category mapping of the ten `KaniOutcomeKind`s is the O-16 proof column. | CG C-09, #231 C-23 |
| QC-17 | AD-016 amendment: node ids are listed in the kernel row only, reconciling two AD-016 rows. No rename. | nothing; #213 S-1 follows the kernel row |
| QC-18 | The node-identity preimage schema and vectors: name the node's owner (not `package_id`), `SourceOwner` or `DefinitionOwner` `{authority, identity}` for a source- or definition-declared node and the domain package identity and IR node, with no version, for a `ModelOwner` node, so a `NodeKey` is unique across owners (O-04). FSpec publishes this for nominal enum, dimension and unit nodes (`proposals/checked-package-v2/README.md`); for every other node whose body holds no application, FSL proposes the `filament.structural-node/v1` preimage (FR-092): builtin `scalar_type`, `bounded_domain` and anonymous `composite_type` nodes keyed by content with no owner (O-04, OQ-G), and declared record, tuple and function nodes with their owner. The application-node preimage needs no owner member, because FSL's application nodes are undeclared expressions (FR-093). Amended by ADR-015 D-5: a preimage never holds its own package's `package_id`; a `dependency_reference` term holds a dependency's, fixed before the importing unit compiles and kept acyclic by ADR-015 D-1's cycle refusal. | #213 S-2, TK-01 |
| QC-19 | FR-322: a named refusal code for an unknown node kind, and the rule that FSpec revises the v2 node-kind set in place while v2 is prerelease (O-14), if FR-322 has neither. | IR reader only: I2's `library` reader re-checks no declaration and exposes exported declarations as opaque data (T-2), so it never classifies a node kind; no #213 slice emits this code. |
| QC-20 | AD-016 amendment: the arrow 6 output and the Replay-ownership Packet row replace `witness: Option<Witness>` with `source: ReplaySource { Witness(Witness), Input(values) }`. An `Input` replay settles `reproduced-without-witness` and never counts as backend evidence (O-25). ADR-011 E8 follows. | #231 (FSL `WitnessEnvelope`, OQ-H) |
| QC-21 | AD-016 amendment: the kernel row gains one more `Value` component type beyond QC-15's six: the opaque structural-key newtype `PopulationId` (O-13 Population row). It has one public constructor from the key, which only FSL `model` calls (ADR-011 T-12); the type itself depends on neither `check` nor `model`. Its key is the `NodeId` of the declared population's `relation`/`population` node (FR-201 "Structural identities"); the binding, anchor, declared maximum, member set and admission role are not components. `PopulationBinding` is not a kernel component type; it stays in FSL `model`. | #213 S-1b |
| QC-22 | AD-016 amendment to the kernel row, from the OQ-B, OQ-C, OQ-D and OQ-F rulings: `UniverseId` is the universe's structural key; `ObjectId` is the authored UTF-8 identity of FSpec FR-204 (non-empty per FR-035), with one constructor from a string; `UnitId` is a tagged structural value over the declared-unit node key and the compound-unit term list, with one constructor per form; an enum's `VariantId` is its FR-141 enum member node key; and the kernel enum value carries its FR-144 key rank. This decides part of the row's `OPEN — decided in FSL #213` cell. `MemberId`'s key shape, and which callers ADR-011 T-12 allows for the `UniverseId`, `ObjectId`, `UnitId`, `VariantId` and `MemberId` constructors, stay open. | nothing; #213 S-1b follows this record |
| QC-23 | FR-201: list the `filament.value.compound-unit/v1` domain, which FR-142 defines as an evaluator-owned value identity and which `UnitId` carries (OQ-B ruling). FR-201's value table does not list it. | nothing; #213 S-1b follows FR-142 |
| QC-24 | FR-322 node shapes FSL emits and FSpec does not yet define (FR-092, FR-093): a `value` node of `semantic_form` `parameter` for a binder, whose body binds its `name` and its binder `level`, which carries no `declaration` and whose binder site is an `expression` occurrence (FSpec FR-341-AC-10), and a `reference` to it denoting the enclosing binder at that level; a function node whose body is `aggregate{[parameters, body, decreases]}` bindings, with the root expression by `reference`, so unread parameters keep the arity; the `collection_bounds` binding names `min` and `max`; the rational literal spelling `"n/d"`; an optional record field's `{optional}` Group marker; the `Attribute` lowering, `filament.op.record.project` over a `filament.op.model.deref` result, whose operand FR-322 families as `reference`; recursion groups (FR-092 "Recursion groups"): FR-322 derives an in-group node's `ordinal` from graph order, which the writer chooses, so two writers can key one group two ways. FSL orders a group by content, an anonymous refinement pass and then a full one over each member's preimage with its in-group positions as placeholders, and its emission writes each group in that order under the group key as its `recursion_group` label (FR-093), so a reader such as IR-242's recomputes FSL's keys from graph order. FSL asks FSpec to adopt that order, so the ordinal is canonical. FSL also asks for three changes: a group identity in the application-node `recursion` member, since without one two groups that differ only in declared names give their in-group application nodes one key and FSL refuses the package (FR-092-OQ-1); the `group` member of the structural `recursion`, the group key over the members' group-local preimages; and `group_reference` at a `semantic_type` position, which a recursive record's `collection_bounds` node over its own collection needs. The row also covers the text-leaf list of a recursive composite (FR-093 "Text leaves"): FR-322's `LeafSegment` admits `field:<name>`, `position:<n>` and `inner`, so a structural comparison, `contains` or `result_inner` over a recursive record from which a text type is reachable has unboundedly many leaf paths. FSL asks FSpec to adopt a `recursion:<d>` segment that ends a leaf path where the walk reenters a declared record or tuple it is already walking, names the path prefix of `d` segments at which the walk entered it, carries `laws` `[]` and `mode` `null`, and stands for that prefix's leaves re-rooted at its path; the walk appends it only when a text type is reachable from the composite, so a type with no recursion gets no recursion leaf. FSL also asks that an optional field's leaf path pass through `inner`, because its slot holds a value of the field's `Option` node. A reader that recomputes the leaves walks the same rules; FR-093's vectors E14 to E17 fix them. Until FSpec adopts this, a v2 reader that validates against the published `LeafSegment` pattern refuses a package holding a recursion leaf, and a reader that derives an optional field's leaf without `inner` refuses its leaves. The row also covers, for `fold` and `reduce`, a binder operand that holds the element binding in a Group bound to the accumulator, whose bound is the inner binding's. The published all-families fixture's `Example::run` holds its root application inline and has no parameters; FSL's function shape differs from it. | `check` keys by the FSL proposal now (#384), the text-leaf walk included; IR's reading of function and parameter nodes, and IR-242's in-group ordinals; v2 readers that validate `LeafSegment` against FSpec's published pattern |
| QC-25 | FR-322 and the preimage schema, for model-owned nodes and `StateModel` types (FR-094): a `model` or `relation` node of a domain package declaration keyed by `filament.structural-node/v1` with `owner` `ModelOwner{identity, node}`, `declaration` `null`, `semantic_type` itself and body `aggregate{[]}`, the record-to-form table (`object_type`, `systems_interface`, `relationship`), and one node per declaration that a checked node references, none for a field, operation or relationship-end member; a clause function with the `ModelOwner` of its operation member, `declaration` `null` and a trailing `clause` text binding; `Reference<T>` as the anonymous `composite_type`/`reference` over `T`'s model node; `Population<T>[N]` as `bounded_domain`/`model_population` over `Set<Reference<T>>` with binding `max`, and its FR-322 family, `population`, which the base-chain rule would otherwise read as `set`; a `field` or `operation` member naming the receiver's static object type; how a reader recovers `ModelOwner.node`, which no v2 member carries, and the v2 spelling of the model correspondence (`correspondence`/`model_correspondence`); the occurrence role of a model-owned node, which has no `declaration` occurrence in FSL source; how a reader derives a model `field` or `operation` member's type for FR-322's `member` result form and `member_of`, since a model node's body names no member; that a relationship record is `relation`/`relationship` whatever FR-152 role it also plays; and the v2 link from a `dispatch_call` to its candidates' clause functions, which the graph carries only through each clause function's owner. | `check` keys by the FSL proposal now (#384); IR's reading of model-owned nodes and the correspondence |
| QC-26 | FR-322, for quantity types (FR-094): a `scalar_type`/`compound_unit` type node for a compound-unit quantity, anonymous, self-typed, with one `{unit, exponent}` term per root unit in `filament.value.compound-unit/v1` order, whose family is `quantity`, so a compound quantity has a `result_type`; the `same_dimension` constraint over a compound unit, which has no `dimension_node_id`; and that a declared unit's quantity type is the unit's nominal node itself. `type_pinned_modes` lists `quantity` for the `rounding` mode, and an FSL quantity type fixes `exact`, because its magnitude is an exact rational with no numeric domain. `filament.op.quantity.convert` therefore carries `rounding` = `exact` (FR-093). FSL asks FSpec to state which mode a quantity type fixes. The checked-package-v2 README states that compound-unit values are not graph nodes; this row asks for a node for the compound-unit type. | `check` keys by the FSL proposal now (#384); IR's reading of quantity types |
| QC-28 | `filament.native.diagnostics/v1` `stage_limit_exceeded`: the cause for each of IR's checked-package reader limits `Edges`, `Occurrences` and `Diagnostics` (FR-096-OQ-1). Answered by STD-95: the catalog adds `edge-count-exceeded`, `occurrence-count-exceeded` and `diagnostic-count-exceeded` (and `token-count-exceeded` for S1's token ceiling). | #213 S-5b's I2 limit conversion |
| QC-27 | FR-322 `dependencies` for every node kind (FR-093 "Node dependencies"): FR-322 fixes the list for an application node (the unique id-ascending reference targets and member declarations of its body), for a nominal enum, dimension or unit node (its preimage joins) and, through FR-340, for a frame node (its entries). FSL asks FSpec to state the rule for every other node: the unique id-ascending targets of each `reference` in the wire body at any depth, plus a `bounded_domain` node's `semantic_type`, the type it bounds; a literal's `type`, an application's `result_type` and every other node's `semantic_type` are type annotations, and a reference to a recursion-group member counts by the member's `node_id`, `group_reference` being a preimage-only spelling. `positive-operation-identities.json`, `positive-control-operations.json`, `positive-clause-operations.json` and `positive-nominal-identities.json` follow this rule at every node. `positive-all-families.json` departs from it at three nodes: the `expression`/`reference` node `eeee…` and the `correspondence`/`source_locus` node `7070…`, whose bodies reference `dddd…`, and the `bounded_domain`/`integer_range` node `cccc…`, whose `semantic_type` is `aaaa…`, each carry `dependencies: []`. FSL asks FSpec to correct those three lists, and to state whether an application's join counts a `dependency_reference` (QC-10), which FSL lists nowhere. Until FSpec states the rule, `package_id` depends on the writer's choice for these nodes. The `dependency_reference` half is answered (ADR-015 D-5, FSpec FR-322-AC-36): the term enters the referencing node's preimage and is never listed in its `dependencies`. | The M-4 emitter writes `dependencies` by this rule (FR-093-AC-12); v2 readers that join a non-application node's `dependencies` |
| QC-29 | AD-016 amendment (OQ-H ruling): the Replay-ownership Packet row, the `Owner \| Packet: IR` cell and Owner decision 3's "replay places the packet in IR" name FSL `fsl-replay` `WitnessEnvelope` (FR-070) as the packet's owner. IR defines no packet, `Witness` or `ReplaySource` and names no FSL type; CG builds the packet over FSL's types (O-25). | #231 (FSL `WitnessEnvelope`); IR deletion of its copies (TK-04) |
| QC-30 | Source-declared object types (FSL FR-569). (1) Shared grammar (`proposals/filament-v1/shared-grammar.md`): add `object-decl` with its `field`, `population-member` and `operation-member` productions and the frame clauses, widen `type-name`, `operation-name` and the population positions to a one-segment source name (keeping `role w on M` for a model alias), and replace "A native declaration cannot declare a domain object" with the rule that a native `object` declaration declares a source-owned object type. (2) FR-322: (a) a `model`/`object_type` node carrying a `declaration` is a source-declared object type with the unit's `SourceOwner`, self-typed, whose body is an aggregate of one record-style field binding per field of its effective view and whose `dependencies` are the bound type nodes; a `field` member whose declaring node is such a node resolves to the binding of its name; (b) a `state`/`operation_anchor` (FR-342) and a frame entry (FR-340) whose `context` or declaring node is such a node name a member of the source declaration and are not resolved against a domain document; (c) an exception to `DeclarationTagRules` admitting a `relation`/`population` population reference that carries a `declaration` and a `SourceOwner`, for a source-declared population; (d) a clause function of a source-declared operation carries the `SourceOwner`, a distinct `declaration` (`[<type>, <operation>, "precondition", <label>]`, `[<type>, <operation>, "effective_precondition"]` or `[<type>, <operation>, "body"]`), that name as its id path with ordinal 0, and one `declaration` occurrence, so the existing one-holder-per-qualified-name rule admits sibling clause functions and every segment meets the existing identifier rule `[A-Za-z_][A-Za-z0-9_]*` (a `pre` label is an identifier) (the owner-presence table's clause-function row names only `ModelOwner` today); (e) an FR-496 `operation_effects` row for a source-declared declaring node: `document` keeps its string type and holds the declaring node's `SourceOwner` `identity`, so the `(document, declaring, operation)` UTF-8 sort is unchanged; `declaring` is the source-declared node; `provenance.origin` gains the variant `source_declaration_operation_frame`; `provenance.member` is the source identity `<type>::<operation>`; (f) an FR-494 dispatch-table row whose receiver context and candidate declaring types are source-declared nodes, each candidate `selection_key` the FSpec FR-150 `EffectiveId` over the source declaration key `{package: <SourceOwner identity>, node: "ix://<SourceOwner identity>/<type>"}` (FSL FR-569 "Source declaration keys"), never a bare type name; (g) a source clock-place join: a `timed_model` root whose `model` is a source-declared object type node joins each `clock_place` `resolved_path` row through source rows, a row whose `declaring_type` is `ix://<identity>/<type>` to the source-object identity row of that type under the root's `SourceOwner` (member name, presence and rendered member type) and a row naming a native record to that record node's field binding, never through a selected model declaration (FSL FR-088-AC-13, FR-230-AC-65, FR-996); (h) source `operation_bodies` rows: the FR-576 carrier holds one row per operation member of every source-declared `object_type` node, `document` the declaring node's `SourceOwner` `identity` as in (e), `body` a `function` exactly when the package holds a clause function with that `SourceOwner` and `declaration` `[<type>, <operation>, "body"]` (FSL FR-997). (3) FR-464 and FR-465: a protocol clause's `owner_model` and a role's `model` may be a source-declared object type node, joined through its `SourceOwner` to a `lock.sources` entry instead of through a selected model row. (4) IR (filament-contract-ir), the complete ask: the protocol-body owner join for a source `owner_model` and role `model` (`protocol_body.rs`, `owners.recover`); admission of the source population reference node of (2c); `operation_effects` validation for a source declaring type (`operation_effects.rs` `validate`, which requires a selected `document`, `declaring.package` and `owner_by_key` today): accept the `source_declaration_operation_frame` origin (`CheckedOperationEffectOrigin` has only `model_document_operation_frame` today), join `document` to the declaring node's `SourceOwner` `identity` (the field stays a string) and `member` `<type>::<operation>` to the source-operation identity, and check `effect` against the source frame; dispatch-table validation for a source context and declaring family (`dispatch_projection.rs` `validate_checked_term_data`, which requires `owner_by_key` today), admitting each candidate `selection_key` exactly as (2f) spells it and refusing any other spelling; clock-place admission for a source timed root by the join of (2g) (clock-place admission resolves rows only through selected model owners today and refuses a source root `malformed-clock-place`); `operation_bodies` validation for a source declaring node by (2h) (the carrier joins only selected documents and `ModelOwner` clause functions today); the source-object identity rows' join in the reader view; and the FR-352 witness kind for a source-declared operation anchor (IR-1213, QSL-1398). No change to IR's qualified-name identifier rule (`identity.rs` `validate_qualified_name`) is needed: every source declaration and clause-function segment is an identifier. | FSL specifies the target emission now and implements the source route now (parse, check, in-process evaluation, monitors). S4 emits every unit that declares a source object type per FSL FR-995 and FR-996 (the source declaration keys of (2f), the clock-place join of (2g), the `operation_bodies` rows of (2h) and the source identity rows), and refuses only the cases those requirements name. FSpec adopts items (1) to (3): FSpec FR-610 (the declaration, its member-type rule, under which every type a source record field admits is admitted for an object member, and its identity), the shared grammar's `object-decl` productions, FR-322 "Source-declared object types" (items (2a) to (2h), reusing the domain-package node forms with a `SourceOwner` and a `declaration`), FR-464 and FR-465; item (4) remains with IR. After those land and before IR's FR-352 witness kind, a protocol reaching a source-declared operation anchor gets the view refusal `MissingSelectedJoin` (FSL FR-390) |

Questions for #209:

| ID | Question |
| --- | --- |
| Q209-1 | Which lanes (native-v1, composed, simulation) remain after Layer 2, and when are the §6 types deleted? Answered by ADR-011 §8 and M-6: lane A retires, lane B converges, lane D converges into S6a. Only M-6a is deleted before #216; each other lane is deleted with its replacement (§6). |
| Q209-2 | In the complete-V1 lane, does a linked form exist after the checked form, and which stage owns `ResolvedSourcePackage`? ADR-011 §1 answers the first part: S4 links after S3, and binding is a phase inside S3. ADR-011 §8 answers the second: C2 maps to I2 and `library`, and `ResolvedSourcePackage` is replaced (O-15). T-1 names the types. |
| Q209-3 | Module paths of the v2 emitter (AD-016 WP6) and of the occurrence-key-keyed source map (O-07). ADR-011 answers it: layer-4 `package` (M-4) and F `source`, keyed occurrence key → regions. |
| Q209-4 | Creation and dependency direction of `filament-exact`. ADR-011 X-1 answers it: a leaf crate, extracted first, that FSL, RT and CG depend on. T-6 lists the edge cuts. |
| Q209-5 | Retirement of IR `replay_with_native_runtime` and the CG → FSL normal edge for the executor (OBS-028, OBS-039, AD-016 WP9). Answered by ADR-011 FB-05 (§3): no backend repository (IR, RT, CG) depends on FSL Rust types, except the CG replay adapter's normal dependency on the public API of the FSL layer-6 `replay` module. T-12 checks it. IR names no FSL type (OQ-H), so CG is the only backend on the `replay` facade. |
| Q209-6 | Where the diagnostic envelope sits in the module DAG (OBS-016). ADR-011 §6.1 answers it: `diagnostic` is foundation. T-5 fixes the locus. |
| Q209-8 | Does ADR-011's I2 reader yield checked values? Answered and applied by ADR-011: I2 yields `ImportView`, not checked typestate, and E9 recompiles source (R-10, T-2). |

Questions for #210, answered in ADR-012 §13.5:

| ID | Question | Answer |
| --- | --- | --- |
| Q210-1 | Does a selected capability travel in the counterexample packet or replay request, or only in FR-331 negotiation? | Only in FR-331 negotiation. The packet and request carry the `backend` member, not a capability. |
| Q210-2 | Do the ADR-012 §1.1 selection mechanics need a representation beyond O-20 once #222 fixes the mode vocabulary (Q222-3) and probabilistic evidence-kind matching? | Yes. Requirement records and backend descriptors carry the evidence kind(s), and candidates match the exact item evidence kind; no other selection rule changes. |
| Q210-3 | How does each family result (including the simulation lane) map to the O-16 categories? | By O-16's columns; `Relation` has no S6a result, because S6a's input type admits no `Relation` (O-16, owner ruling on FR-090-OQ-2). No family adds a category. |
| Q210-4 | Do family witness payloads use the FSpec FR-351 record unchanged? | Yes; a family adds only its witness binding schema, so O-25 needs no family-specific envelope. |

Questions for #222:

| ID | Question | Answer |
| --- | --- | --- |
| Q222-1 | The bound taxonomy: which kinds exist (authored semantic bound, proof bound, execution resource bound, backend tool budget, profile ceiling), which are distinct types, and which derivations between them exist. O-21 records only the existing representations and their owners. | ADR-014 §1: six kinds (B-1 to B-6), each its own type; no value of one kind converts into another. |
| Q222-2 | The meaning of an absent bound, and the owner and representation of trace position, interval, horizon and the infinite-trace facet. | ADR-014 §2 (absence), §3 (TR-1 to TR-8) and §5 (the facet). |
| Q222-3 | The proof-mode and extent vocabulary and its rules, which O-20's owner row defers to #222. | ADR-014 §4: `ClaimExtent`, `fsl_route::Mode` and the available finite bound predicate. |

For #229:

| ID | Item |
| --- | --- |
| Q229-1 | Answered: agent-ix/filament-specification#134 (FR-290) owns the wire spelling and version of capability values in v2 `capability_report` and FR-331 `manifest.capabilities`. #229 aligns FSL's specification to it. |

Owner rulings (2026-09-19). The #205 coordinator made these under the
owner's delegation ("do what is reasonable"). Each closes its question.

| ID | Question | Ruling |
| --- | --- | --- |
| OQ-1 | Which `native-run-result` version the FSL `run` command produces | `/2` only (AD-014, FSpec FR-352). `/1` is deleted in the change that lands `/2`; #231 builds the carrier and #186 the serializer. No build produces both (§5). |
| OQ-2 | Which record is the replay result: FR-323 `results` or FSpec FR-352 `native-run-result/2` | The replay result goes in the FSpec FR-323 envelope. FSpec FR-352's `native-run-result/2` is the native run result wire, `/1` plus the FSpec FR-351 witness (OQ-1, ADR-031 SW-10) (O-27). |
| OQ-3 | The AD-016 amendments this record requires | Accepted. They are QC-13 to QC-17, filed as one FSpec AD-016 amendment PR (TK-10). QC-15's six types (`EffectiveId`, `UniverseId`, `ObjectId`, `UnitId`, `VariantId`, `MemberId`) and no others: confirmed 2026-09-19 by Agent A under the owner's delegation. QC-20 joins the same PR. |
| OQ-4 | Tickets for the work no ticket owns | Opened at the #212 consolidation, as listed in Tickets to open at #212. |
| OQ-5 | The replay executor key (ADR-012 §13.2 Q1) | Option 1: a typed `QualifiedName` (O-11), resolved against the recompiled package's declarations. AD-016 arrow 7 stays unchanged. R-06 names this lookup as its one exception. The packet and the replay request carry it (QC-8). Option 2 (node id) is not taken. |

Cross-questions Q209-8 and Q210-1 to Q210-4 are answered by ADR-011 and
ADR-012 (above).

Owner rulings (2026-09-22), kernel convergence. The FSL
lead ruled these. Each closes its question until its reopen condition holds.

| ID | Question | Ruling | Reason | Reopen if |
| --- | --- | --- | --- | --- |
| OQ-A | May layer 2 (`forms`) depend on K (`filament-exact`)? FR-091 recorded the same question. | Yes. ADR-011 §6.1's layer-2 row depends on "1, F, K", and the §7.1 graph has the `fsl-forms` → `filament-exact` edge. `forms` carries kernel types directly as parsed-form payloads, such as `filament_exact::CollectionKind`, and carries an integer literal as `IntegerLiteral`, its canonical decimal spelling, from which the consumer builds a kernel `Integer` on demand under its own bounds and storage. The parsed-form rewriters clone expression nodes, and the kernel `Integer` is not `Clone` because a copy can stop on a bound, which a `Clone` impl cannot return. A parsed form still holds no `ValueType` and no `NodeKey` (FR-091-AC-11). | S2 is the stage that interprets the CST (ADR-011 §2.1 E2 row), and E3's input is parsed forms. Carrying an integer literal as spelled text would make E3 recover the value from token text, which ADR-011 FB-01 forbids. ADR-011 §7.3's duplicate removal already repointed the parsed form at `filament_exact::CollectionKind` and deleted FSL's byte-identical copy; a `forms`-owned collection kind would restore that duplicate. The edge closes no cycle: K is a leaf, and F already depends on K. | `forms` needs a kernel operation rather than a kernel type, which would pull evaluation semantics into S2. A kernel operation is one of the scalar and collection operations of the ADR-011 §6.1 K row; constructing or parsing a kernel value is not one. |
| OQ-B | What is `UnitId`'s preimage? | `UnitId` is a tagged structural value over the two unit identities FSpec FR-142 defines: a declared unit's node key (over the `filament.unit-node/v1` preimage) and a compound unit's ordered `{unit, exponent}` terms. No other form is admitted (T-6). | It needs no new preimage: both identities and their preimages are FSpec's, and FSL already computes both (`fsl-semantics/src/value/unit.rs:36`, `:39`). A compound `UnitId`'s terms can be checked against FSpec's compound-unit vectors (`ix://agent-ix/filament-specification/proposals/filament-v1/definitions/value-compound-unit.md`). It matches how `check` already encodes a unit, as a declared or compound tag plus that identity (`fsl-semantics/src/check/family.rs:349-365`). Collapsing every unit to its canonical root would make km and m one unit and break FR-142's identical-unit rule (FR-142-AC-2, AC-9). | FSpec changes FR-142's unit identities. |
| OQ-C | What are `UniverseId`'s and `ObjectId`'s preimages? | `UniverseId` is the universe's structural key (the sorted effective keys of its object types). `ObjectId` is the authored UTF-8 object identity (O-05, T-6, QC-15). `model` already builds the universe identity (`ObjectUniverse::identity`, `fsl-semantics-model/src/model/normalize.rs:548-550`) and types it `EffectiveId`, so the change is a retype. | FSpec decides both: `model-complete.md` (`ix://agent-ix/filament-specification/proposals/filament-v1/definitions/model-complete.md`, the universe definition and "Reference identity key") and FR-204 ("authored"). A hashed `ObjectId` would reorder references away from the FSpec TC-198 L09 reference-key vectors and change the set visiting order, which determines traversal order (FR-144, FR-144-AC-11). | FSpec FR-204 or `model-complete.md` changes the object or universe identity. |
| OQ-D | What canonical key order does an enum value use? | The kernel enum value carries its rank in the FR-141 canonical member list next to its `VariantId`, and the kernel orders enum values by that rank (O-14). The canonical member list is in declaration order for an ordered enum and in case-name byte order for an unordered one. Identity and equality use the `VariantId` only. | FSpec FR-144 (enumeration key row, FR-144-AC-9) fixes the order: declaration position for an ordered enum, case identifier bytes for an unordered one. Ordering by the `VariantId` bytes (`filament-exact/src/key.rs:103`) violates FR-144, and the bytes change with the declaring node's owner, which O-04 puts in every node-identity preimage (QC-18). FSL's `EnumValue::position` is already this rank, because an unordered enum's member list is required to be sorted (`fsl-semantics/src/value/enumeration.rs:195`). The kernel's byte ordering does not conform today; the code fix is #213 S-1b's. | FSpec changes FR-144's enumeration key. |
| OQ-E | How many object universes does a model have? | One per connected component of the supertype graph restricted to object types, as FSpec defines (O-05). | FSpec decides it (`model-complete.md` "Object universe"; FR-201's `filament.model.object-universe/v2` row, "for a connected supertype component"). `model` builds one universe per model over every root type (`fsl-semantics-model/src/model/normalize.rs:1819-1832`). The two agree for a model with one connected component and differ for a model with disconnected components, where the universe keys change. The code fix goes with #213 S-1b's reference slice. | FSpec changes the universe definition. |
| OQ-F | What is an enum variant's identity, and how does the sum's node id reach the kernel shape (C-26)? | An enum variant's `VariantId` is FSpec FR-141's enum member identity: the node key over `{version: filament.enum-member-node/v1, declaration_node_id, case}`. It replaces FSL's private `"sum-variant-member"` preimage (`fsl-semantics/src/check/identity.rs:570`). The sum's node id reaches the kernel only inside each `VariantId`'s preimage (O-14, C-26). | The same rule as OQ-B: use the identity FSpec already defines rather than a private preimage. FSL already computes the FR-141 member key for enum values (`fsl-semantics/src/value/enumeration.rs:34`). | FSpec changes FR-141's member identity. |
| OQ-G | How are type nodes keyed across packages (ADR-011 M-6a OQ-7)? | Node keys are content keys scoped only by owner. A declared record, tuple or function carries its owner in the key, so only packages of the same owner share its id. Builtin and anonymous structural types (builtin `scalar_type`, `bounded_domain`, anonymous `composite_type`) carry no owner and share one id across all packages (O-04, T-3, QC-18). | 1. Declared records and tuples are nominal, like enums, and FSpec already scopes enum, dimension and unit node identity by owner, so the rule stays consistent. 2. Without the owner, two unrelated packages' `NodeKey`s could collide inside one check: two packages declaring `geo.Point` with the same fields would get equal keys, and anything keyed by `NodeKey` would merge them. 3. Builtin and anonymous types have no owner, so they still share one id across packages, which keeps structural types shared. | FSpec rejects the QC-18 request for an owner-bearing preimage of declared nodes (FR-092's `filament.structural-node/v1`). FSL then conforms to FSpec and adds explicit collision handling. |

Owner ruling (2026-09-28), replay-type consolidation. The Contract IR and
Codegen lead ruled this; IR PR #202 records the same fact in IR's AD-001.

| ID | Question | Ruling | Reason | Reopen if |
| --- | --- | --- | --- | --- |
| OQ-H | Which repository owns the witness, the replay source, the counterexample envelope, the FR-331 terminal record and the obligation identity type? | FSL, in `fsl-replay`: `Witness`, its `decode` input and output types `WitnessBinding`, `WitnessValue` and `WitnessValueType`, `ReplaySource`, `WitnessEnvelope`, `TerminalValue`, `TerminalRecord`, `ProofResultEnvelope`, `ObligationIdentity`, `ReplayRequest` and `ReplayResult` (O-24, O-25, O-26, O-27). IR names no FSL type. CG, which depends on IR and on the `fsl-replay` facade, maps IR's `KaniOutcome`, with the E9 replay result of a `Counterexample`, into `TerminalValue` (C-09), builds the O-25 packet as FSL's `WitnessEnvelope` over the `fsl-replay` witness types, uses FSL's `ObligationIdentity` directly and keeps the Kani transcript parser in its backend adapter (C-10); IR has no obligation identity type. IR keeps `KaniOutcome`, `KaniProfile`, `CapabilityEntry` and its lowering requests, which are its lowering vocabulary, not replay types. CG's replay paths move onto the `fsl-replay` witness and outcome types first, and IR deletes its witness and replay copies after that (TK-04, TK-05). The AD-016 Packet owner amendment is QC-29. | The same concepts were defined in FSL, IR and CG. CG already depends on both IR and `fsl-replay`, so placing the C-09 map and the packet in CG adds no dependency edge. IR stays off FSL (ADR-011 FB-05): an IR → `fsl-replay` edge would close an FSL ⇄ IR repository cycle through `fsl-package` → `filament-contract-model` (ADR-011 FB-11). FSL builds every one of these types (FR-069 to FR-072), including the three `decode` types (O-25). | IR needs a replay type in its own code. |

Owner ruling (2026-09-29), SC-Q1 union kernel shape (ADR-012 §16.11). The
ADR-013 owner ruled this and, per this record's Status (a #209, #210, #222
or #229 decision reopens a cell, and no other), authorizes #221 (ARCH-41)
to reopen the O-14 "one sum shape" cell this ruling amends.

| ID | Question | Ruling | Reason | Reopen if |
| --- | --- | --- | --- | --- |
| OQ-I | How does a union type reach the kernel (ADR-012 SC-Q1)? ADR-012 §16.11 posed two options: (a) `ValueType::Composite(union node key)`, member list in the layer-3 type environment as for records, `Value` gains one union variant carrying the union node key, the active member's `VariantId` and the payload values; (b) an inline sum shape per O-14, with union recursion refused until the kernel gains named-type indirection. | (a). O-14's "one sum shape whose variants are opaque `VariantId` keys" text is amended: it no longer applies to a payload-bearing sum (a union); an enum, which carries no payload, is unaffected. | O-14's original inline-sum-shape decision predates FSpec's acceptance of AD-015/FR-143-AC-13 (recursive unions, e.g. `Tree`). An inline shape structurally cannot represent recursion — this is not a preference between two working designs, it is that (b) is incompatible with an accepted spec requirement that postdates the original O-14 decision. Option (a) reuses the kernel's existing record/tuple precedent (`ValueType::Composite(NodeKey)` / `CompositeValue`), so it introduces no new kernel invariant, and the blast radius is exactly what #221 scoped: compile-forced arms for one new `Value` variant in RT and CG, nothing else. | FSpec withdraws AD-015/FR-143-AC-13 recursive-union support. |

Tickets to open at #212. Each row is one proposed ticket. Where an ADR-011
row or an existing FSpec issue already covers the work, no second ticket is
opened.

| # | Proposed change | Proposed owner and repository |
| --- | --- | --- |
| TK-01 | FSL replay executor entry, which is ADR-011's layer-6 `replay` facade module: recompilation, the `package_id` check, `QualifiedName` selection (O-26, C-13). #231 excludes replay execution and #217 owns integration only. #243 lands the `replay` facade first with the skeleton spine (ADR-011 T-2), and each family's implementation ticket widens it for that family. | FSL #243, then each family's implementation ticket |
| TK-02 | The v2 emitter (AD-016 WP6, O-02, C-03). Covered by ADR-011 T-8 (M-4); no second ticket. | FSL (ADR-011 T-8) |
| TK-03 | RT and CG adoption of `filament-exact` (AD-016 WP5a, WP5b) and the RT C-06 mapping table. The FSL-side extraction is ADR-011 T-6 and the RT agreement retarget ADR-011 T-9. | RT and CG |
| TK-04 | IR: FR-322 reader code completeness (OBS-035); the raw-byte agreement-vector accessor in `filament-contract-model` (ADR-011 §7.1); and deletion of IR's `Witness`, `ReplaySource`, packet, terminal-record, `WitnessBinding`, `WitnessValue` and `WitnessValueType` copies (OQ-H), after CG's replay paths move onto the `fsl-replay` witness and outcome types (TK-05). IR keeps `KaniOutcome`, `KaniProfile`, `CapabilityEntry` and its lowering requests. FR-031-AC-3 is retired on the IR side, because IR no longer crosses into replay. | IR |
| TK-05 | CG obligation identity conformance (O-09, C-19, C-20, C-22, C-25), minting the identity in the `filament.ir-proof.obligation-identity/v1` domain that FSpec FR-201 defines and CG has confirmed (QC-4); the WP9 map (C-09) from IR's `KaniOutcomeKind` and the E9 replay result into FSL's `TerminalValue`, with the `kani_vacuous_proof`, `replay_parity` and `replay_refused` rows; the O-25 packet, built as FSL's `WitnessEnvelope` over the `fsl-replay` witness types (#231, FR-070); and CG's replay paths unified onto the `fsl-replay` witness and outcome types. | CG |
| TK-06 | FR-323 and FR-331 replay and counterexample members: QC-1, QC-6, QC-8, QC-9. | FSpec (`filament-specification`) |
| TK-07 | RETIRED (QC-2 and QC-4 are retired). | none |
| TK-08 | Model-owned node-identity vectors (QC-3), FR-321 duplicate-selection code (QC-5), FR-322 dependency node reference (QC-10, resolved by FR-322's `dependency_reference`), catalog codes for stage limits and internal fault (QC-11), the node-identity preimage owner scope and the structural-node arm (QC-18), the unknown-node-kind code (QC-19), the parameter and function node shapes (QC-24) and the `dependencies` rule for every node kind with the all-families fixture corrections (QC-27). | FSpec |
| TK-09 | Candidate-set wire (QC-12). Covered by agent-ix/filament-specification#134 scope item 4; no second ticket. | agent-ix/filament-specification#134 |
| TK-10 | One AD-016 amendment PR: QC-13 to QC-17 (OQ-3 ruling), QC-20, and QC-7 (the WP9 parity carrier, confirmed 2026-09-19). agent-ix/filament-contract-ir#139 is merged. | FSpec |

### 9. ADR-010 items decided

Primary-owner items:

| Item | Decision |
| --- | --- |
| DA-01 | O-03: `filament_checked::key::DeclarationKey` for model declarations; checked node id for FSL-authored ones; `linking::DeclarationKey` lane-private. |
| DA-02 | O-04, O-05: `NodeKey` (checked-semantic-node) and `EffectiveId` (effective-declaration) are distinct identities with no conversion; correspondence is checker-recorded. |
| DA-03 | O-02: v2 `package_id` minted by FSL; `NativePackageIdentity` retired (QSL-1260). |
| DA-04 | O-15, T-1: `CheckedPackage`, defined in layer-4 `package`, canonical for S4; one nominal type per stage output; checker-only construction. |
| DA-05 | O-14: package types are checked nodes; kernel `ValueType` for evaluation; `ValueTypeRef` for model fields. |
| DA-06 | O-13: kernel `Value`. |
| DA-07 | O-13: kernel rational operations and FSpec vectors; TC-120 is a lane divergence. |
| DA-08 | O-10: one checked clause kind in the layer-3 `check` core. |
| DA-09 | O-16: three outcome families, one FSL category type, total category-preserving maps. |
| DA-10 | O-17: catalog codes shared, typed causes per stage, one `catalog_code()` each. |
| DA-12 | O-21: each evaluator and stage owns discrete limits; the NativeJoinBudget for identity joins remains independent; taxonomy to #222. |
| DA-13 | O-07, O-12, T-5: FSL sole minter; FR-322 occurrence key; occurrence-key-keyed source map (O-07), occurrence key → regions; kernel location tag; foundation `Locus`. |
| DA-14 | O-22, O-23: a contract identifier names a document's contract; package versions live only in `Cargo.toml` and `Cargo.lock`. |
| DA-15 | O-18: retired; FSL keeps no hash record. |
| DA-16 | O-13: `filament-exact`; RT and FSL hold no kernel copies. |
| DA-17 | O-10: layer-owned kinds with named mappings (AD-016). |
| DA-18 | O-11: qualified names resolved only by the checker; the replay executor key is a typed `QualifiedName` (OQ-5 ruling). |
| OBS-005 | O-13: `filament-exact` is the canonical owner; crate direction Q209-4. |
| OBS-006 | O-03: native references are `ValueTypeRef::Native`; the `filament/native` pseudo-package refuses. |
| OBS-017 | O-15: two `CheckedPackage` types; complete-V1 canonical, native-v1 lane-private. |
| OBS-018 | O-05: domains distinct; the byte transfers have no canonical role. |
| OBS-019 | O-13, O-14: one value kernel; lane types private. |
| OBS-020 | O-13: kernel rational semantics canonical. |
| OBS-021 | O-12: the occurrence-key-keyed source map (O-07), occurrence key → regions, is the authority; body↔document map is a source-stage helper. |
| OBS-022 | O-23: package versions live only in `Cargo.toml` and `Cargo.lock`. No wire carries revision literals, and no reader checks one. |
| OBS-023 | O-17, O-23: code claims no catalog revision; the native-v1 copy is lane-private. |
| OBS-025 | O-21: model normalization and population admission use their own discrete record, fact, candidate, edge, member and phase-visit bounds; evaluator value/search limits and NativeJoinBudget remain separately owned. |
| OBS-026 | `native-run-result/2` is FSpec-owned and FSL-produced as the clause-run result document; `run` produces `/2` only (OQ-1 ruling, ADR-031 R-1). The replay result is FR-323's (O-27). |
| OBS-027 | O-25: FSL `Witness{transcript}` admitted through `parse`, with derived accessors; IR's copy is deleted (OQ-H). |
| OBS-032 | O-13: single kernel ends the RT/FSL drift. |
| OBS-034 | O-23: package versions live only in `Cargo.toml` and `Cargo.lock`, so CG deletes its revision literals and `pins.json`. |
| OBS-035 | O-17: FR-322 code set canonical; IR conformance work. |

Secondary-owner items (the #211 part only):

| Item | Decision |
| --- | --- |
| OBS-001 | O-02, C-03: the v2 emitter mints `package_id` and is the only FSL → IR package producer; emitter ticket ADR-011 T-8. |
| OBS-031 | O-23: first-party dependencies on `branch = "main"` resolve to their current heads in each repository's `Cargo.lock`, so each lock update integrates current heads and no separate heads workspace is needed. |
| OBS-037 | R-10, O-15: wire-admitted `v2::AdmittedPackage` values never become checked typestate; the handoffs are lane-private, and removal of the bypass is decided in #209. |
| OBS-039 | O-26: the executor request type follows AD-016 arrow 7, with its key a typed `QualifiedName` (OQ-5 ruling). ADR-011 closes OBS-039 against the amended #205 text. |
| OBS-041 | O-23: package versions live only in `Cargo.toml` and `Cargo.lock`. |

Tickets and work in progress routed to #211 by ADR-010 §7.2 to §7.4 and §8:

| Item | Disposition |
| --- | --- |
| #120 | O-14, O-03, O-05: IR type-node shape, native references and effective identity. |
| #132 | SEAM-3: the seam's lane-private types are deleted with it. |
| #164 | O-14: the canonical type representation; `TypeEnvironment` stays in layer 3. |
| #199, #195, #193, #184 | O-17 refusal causes and catalog codes; O-21 execution limits. |
| #183 | O-21: bounds and accounting. |
| #165 | O-21 and ADR-011 M-2. |
| #146 | T-4: stage failures, including `LimitExceeded` with its `Locus`. |
| #27 | O-17, C-15: the `catalog_code()` totality test. |
| #85 | SEAM-3 deletion (ADR-011 M-6d) and O-22 readers. |
| agent-ix/filament-contract-ir#137 | O-25: the witness test. The witness is FSL's (OQ-H), so its tests are FSL FR-070's; IR retires FR-031-AC-3 (TK-04). |
| Timed-refund worktree | Proceeds against O-02 and O-23. |
| Checked-package V2 application operation identity | Revised against O-06 and O-09; feeds #217. |

## Amendments

- 2026-11-03: FR-001 admits a source by its two labels, authority and
  identity; the revision namespace and revision labels are dropped
  (FR-001-AC-6 to AC-12). S-4b's "four-label `SourceIdentity`" and "each
  carrying the four labels" now read "two-label" and "the two labels"; the
  `RawSourceRef` S0 mints from the identity is unchanged. This amends the
  wording only: the rows' decisions stand. The code still carries four labels
  until the follow-up named in FR-001 "Code still carrying four labels" lands.

## Consequences

- Every object in #211's list has one owner per layer, one implementing ticket
  or a Tickets to open at #212 row, one serialized authority, and an equality
  kind or a not-an-identity statement. Every remaining duplicate is either a
  layer-owned type with a named conversion (§4) or a lane-private type (§6).
- #213 and #231 implement from §3 and §7 without choosing an owner. #212 can
  place its scenarios against O-01 to O-27; a scenario that needs an owner not
  listed here reopens this record.
- PR #200 already encodes native references as
  `ValueTypeRef::Native`; the adverse test for the pseudo-package refusal is
  #213 S-2's, and #131 is asked to land it with PR #200 (O-03).
- The byte transfers in `value/model_query.rs`, `NodeKey::from_bytes` and the
  caller-supplied `object_keys` map lose their role. #213 S-2 replaces the byte
  transfers with typed reference components (O-05). The checker's model
  correspondence, read from the `CheckedPackage` (O-04, O-15), is #213 S-3's:
  a `model_query.rs` site needing the node-id → `DeclarationKey` direction is
  not fixed at S-2.
- Twenty FSpec changes go to FSpec: QC-1 to QC-12, the six accepted AD-016
  amendments QC-13 to QC-17 and QC-20, and QC-18 and QC-19. They are filed as
  TK-06 to TK-10, and QC-7 and QC-20 join the TK-10 amendment PR. Work that
  waits on them is listed in §7 and §8. QC-21 and QC-22 amend the AD-016
  kernel row further, QC-29 amends AD-016's Packet owner (OQ-H), and QC-23
  adds one FR-201 domain; QC-22, QC-23 and QC-29 have no filed FSpec ticket yet. The owner questions
  OQ-1 to OQ-5 are ruled (2026-09-19), and OQ-A to OQ-F (2026-09-22).
- ADR-012 §13.2 questions 1 to 4 are answered in OQ-5, O-10, O-17, O-14 and
  O-19; O-20's owner row is decided in #222 (ADR-014 §4). The eight ADR-011 questions to
  #211 are answered in §3.1 (T-1 to T-8). ADR-011 applies Q209-8, and
  ADR-012 §13.5 answers Q210-1 to Q210-4.

## Alternatives Considered

- **Make one lane's types canonical by conversion from the others.** A
  converter from native-v1 or composed types into canonical types is a bridge
  between lanes; #211's non-goals forbid it, and those lanes admit no new
  families (AD-016).
- **Unify `EffectiveId` and `NodeKey` as one identity.** FR-201 keeps
  identity domains distinct and FR-143 fixes the reference component's domain;
  one type would erase the domain check.
- **Store the witness facts as fields beside the transcript.** A deserialized
  packet could then claim an assertion while its transcript is a cover block;
  deriving from the transcript removes that disagreement.
- **Resolve replay inputs from the local checkout.** The executor would read
  whatever source is on disk, so a replay could silently run a different
  revision; the byte provision is the only input source.
