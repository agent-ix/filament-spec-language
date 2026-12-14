---
id: FR-103
title: "Admit a domain package's operations and their frames on the spine"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-003
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-056
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-084
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/ADR-012
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-086
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-154
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-154
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-340
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-322
    type: depends_on
---
# FR-103: Admit a domain package's operations and their frames on the spine

## Description

When a `1-draft` unit's `model M` selects a domain package whose object types
or processes declare operations, spine intake (ADR-011 I1) SHALL read each
operation's `frame` into the operation's `OperationEffect`, and the E3
assembler SHALL declare each operation on its object type, with its
parameters, its result and its effect, so that a `pre` or `post` clause can
name it as `M::T::op` (FR-104).

This amends FR-056's Complete-V1 paragraph, which this PR edits to match.
Today intake refuses any operation whose frame declares an entry
(`fsl-semantics/src/model/intake.rs:1263-1289`,
`unsupported_at(.., "operation.frame")`), and the assembler refuses every
`OperationMember` record as `AssemblyCause::UnsupportedModelMember` (the match
arm at `fsl-semantics/src/check/assemble.rs:405-409`), so no unit can use a
model that has an operation. This is the `StateModel` share of ADR-012 §15.3.

Beyond frames, this FR keeps and checks each operation's own `requires` and
`ensures` clauses. It amends this FR's earlier rule that domain-package
operation `pre`/`post` text is shape-checked and not kept (QSL-726).

## Inputs

- One admitted domain package (FR-056, FSpec FR-154), Semantic IR 2.0.0.
- `ModelNormalizationLimitsV1`.

## Outputs

- For each operation member: an `OperationMemberRecord` whose `effect` holds
  the `DeclarationKey`s its frame names, in each member's declared order, and
  whose `requires` and `ensures` hold the operation's kept contract clauses
  (see "A domain package operation's own requires and ensures"). In
  the compiled unit's selected model view, the assembler SHALL set its
  `has_body` value true when a retained unit `OperationBodyForm` (FR-102)
  resolves to that operation's `DeclarationKey`, and false when no such
  declaration exists.
- In the assembled `PackageDeclarations`: each object type or process `M::T`
  with its operations, each operation with its name, its parameters (name and
  value type, in declared order), its result value type or none, and its
  effect.
- Each population record of the package, with its member types and its
  declared extent, available to the checker and to observation admission
  (FR-106) by its declaration key.

## Behavior

- Normalization SHALL apply FR-366's closed clause-language admission to
  caller-constructed operation `pre` and `post` clauses as well as type clause
  records. An invalid language SHALL refuse
  `invalid_model_binding`/`malformed-declaration` at
  `Operation.pre[k].language` or `Operation.post[k].language`, retaining the
  operation identity and the clause's available artifact and span. This check
  follows the existing operation owner, signature, frame and redefinition checks
  and precedes its duplicate-key check, without adding normalization charges.
- Model source metadata SHALL retain its artifact identity and raw original
  line/column fields without inventing original-artifact bytes. A source origin
  that supplies only line and column has no `LocatedSpan`; byte zero is not a
  substitute. Structural checks for a required model source position inspect
  those original fields independently of byte-span availability. Clause
  records, normalization refusals and operation-contract witnesses
  retain those authored positions as byte-free `SourceCoordinates`, separately
  from the clause-text source unit and its genuine expression byte regions.
  Imported operation expressions and checking refusals use FR-105's genuine clause-text
  coordinates instead.
- Intake SHALL resolve each `modifies` entry to a field declaration or a
  navigation relationship of the package, and each `creates` and `deletes` entry to an object type or process
  declaration, under FSpec `model-complete.md`'s Frames row, checking the
  entries of `modifies`, then `creates`, then `deletes`, each in document
  order, and reporting the first that fails.
- A `modifies` entry has a scope and a `deletes` entry has a scope (FSpec
  FR-013). FR-154 states how intake reads them, which entries a scope admits,
  and the refusals a scoped entry gives; the scoped members are
  checked in the order FR-154 states, in document order within each member, and a conflict between
  two scopes of one field is reported only after every entry resolves.
- If a frame entry names no declaration of the package, then intake SHALL
  refuse `missing_declaration`/`missing-name` at the entry, retaining the
  operation's IR node identity, the entry, the artifact id and the span.
- Intake SHALL read a `modifies` entry that names a navigation relationship as
  a grant over that relationship's instances: an observation carries them
  (FR-364), and the frame check compares them (FR-106 check 11.5). A
  `creates` or `deletes` entry that names a relationship is the
  `malformed-declaration` refusal below.
- If a frame entry names a declaration of any other meaning, then intake SHALL
  refuse `invalid_model_binding`/`malformed-declaration` at the entry, with
  the same retained data.
- Intake SHALL read an absent frame, or one whose three members are all
  empty, as the empty effect, as it does today.
- The assembler SHALL type each parameter and the result by FR-056's field
  rule: a native `Boolean` or `Integer`, a scalar type as its `Int[lower,
  upper]`, an object type as `Reference<M::T>`, or a record value type as
  `M::R`, with presence and multiplicity applied the same way. A parameter or result type the type
  environment cannot hold SHALL refuse
  `unknown_required_feature`/`unsupported-feature` at the `model`
  declaration, as a field of that type does.
- A `pre` or `post` clause and a protocol attempt name an operation of a
  process as they name one of an object type (FR-104, FR-114): an operation
  declared by a process is admitted, with its frame, into the process's
  declaration, and the frame a clause or attempt takes of it is this
  `OperationEffect`, anchored at the process (FR-105).
- The assembler SHALL declare an operation on the object type or process that
  owns it. The operation is visible on a subtype through FR-081's effective
  view, as a field is, and keeps its declaring type as its owner (FR-105
  anchors it there).
- The S3 assembler SHALL preserve each resolved unit `operation-body`
  expression and its source provenance, and each unit `pre` and `post`
  `StateClauseForm` as a contract clause. It SHALL associate the body and
  clauses with the resolved operation's `DeclarationKey` and keep them
  available to checking and dispatch linking. It SHALL bind the body's
  receiver-less parameter names positionally to the operation's parameters in
  signature order, as required by the FSpec Complete-V1 grammar, and type its
  body against the operation's declared result. The parameter count and
  types and the body type are checked for every body, whether or not a
  dispatched call reaches it (FR-302, FR-576), before any consumer uses it, and a mismatch refuses
  `ill_typed`/`type-mismatch` at the body, as is a body on an operation that
  declares no result (FR-576); resolving the body to its
  `DeclarationKey` and setting `has_body` do not depend on that check. At most one unit
  `operation-body` SHALL resolve to a given `DeclarationKey`; FR-302 defines
  the duplicate refusal. This multiplicity rule applies to executable bodies,
  not to the distinct unit `pre`/`post` `StateClauseForm`s.
- The assembler SHALL declare each admitted record value type beside object
  types and operations, with its effective fields, invariant clauses and
  supertypes, and SHALL allow object and record fields to use that type by
  value. It SHALL carry a record-typed field through checking and checked
  package emission as FSpec FR-322's self-typed `model`/
  `record_value_type` node, including a record field named by a frame's
  `modifies` entry under FSpec FR-340. The record node SHALL keep its
  `ModelOwner`; it is never an object-reference target.
- The assembler SHALL admit each systems part, port and allocation record of
  the selected package. These records are model structure, not value types:
  each is retained in the selected model view under its own declaration key
  and its FR-086 kind, and none adds a type-environment declaration. A Part
  keeps its owner, declared type and multiplicity; a Port keeps its owning
  part, direction, interface type and multiplicity (FR-056 "Meaning
  binding"); an Allocation keeps its source and target elements. FR-086
  classifies each record by its meaning id and end kinds and admits an
  Allocation only when its target is a Part. A protocol role names a Port as
  its model member (FR-218, FR-383-AC-62), resolved through the declaring
  unit's own `model` alias (FR-480), and a channel between two Port roles
  travels over a Connection (FR-897). A model that declares parts, ports or
  allocations is therefore usable by a unit like any other admitted model.
### A domain package operation's own requires and ensures

Target design (FSpec TC-235 M06 run 7 and M15 run 6 are the reference rows;
[FSpec TC-235](ix://agent-ix/filament-specification/TC-235) owns them). An
operation declared in a domain package carries its own contract, authored as
the operation's `pre` (its `requires`) and `post` (its `ensures`) clause
lists. That contract is part of the model. Intake keeps it and the checker
evaluates it; it is not discarded and it is not shape-checked only.

- Each `pre` and `post` entry is a clause id. Intake SHALL keep each `pre`
  entry as a `requires` clause and each `post`
  entry as an `ensures` clause of the operation's `OperationMemberRecord`,
  in each list's declared order. Intake SHALL resolve each id against the
  owning type's `clauses[]` and keep
  the declared clause's `language` and exact `text`, its kind (`requires` or
  `ensures`), its position in the operation's list, and its source identity:
  the operation's `DeclarationKey`, the artifact id and the span of the
  clause's `origin`. The resolved operation clause's language and text come
  from the declaration named by the id; the `ClauseRef` language is copied
  from that declaration. If no clause in that same type's `clauses[]` has the
  referenced id, intake SHALL refuse `missing_declaration`/`missing-name` at
  that exact `pre[i]` or `post[i]` entry, retaining its source locus. This
  includes an id declared only by an ancestor or another type; operation
  contract clause ids resolve only in the type that declares the operation.
  Intake SHALL NOT guess a language or synthesize a clause. Intake SHALL NOT
  parse the text. A package whose operation declares no `pre` or `post` entry
  keeps an empty list for it, as it does today.
- The spine `compile` driver SHALL parse each kept `filament`-language clause
  text at S1/S2 with the FR-146 expression parser that the unit `pre`/`post`
  clause path uses (FR-102), and SHALL hand the parsed `Expression`s to the S3
  assembler with each clause's kept source identity. The assembler consumes
  parsed expressions and does not parse text, so the semantics layer takes no
  dependency on the S1 parser (ADR-011 §6.1, TC-390). The `ProtocolClause`
  family SHALL check each as a Boolean under the clause kind FR-104 gives that
  position: a `requires` clause as a precondition and an `ensures` clause as a
  postcondition. The operation's receiver (`self`), its parameters by name
  and, for `ensures`, `result` bind as FR-104's state contract states. A
  clause in a language other than `filament` is kept verbatim and is not
  parsed or checked.
- A qualified name in a kept Filament clause SHALL resolve through the
  namespace of the type that declares the operation (FSpec FR-470). The
  importing unit's model aliases SHALL NOT bind such names.
- A kept clause names no `using` profile, so none is selected for it. A
  domain-package invariant written `language: filament` (TC-235 M13 and M14) has
  no profile concept either; FR-366 classifies, checks and evaluates it.
  A kept operation clause is therefore checked under the typer's
  profile-independent defaults, with the unit's profile selections playing no
  part. In particular `complete_value` is off, so integer `div`, `rem`, `mod`
  and Integer `/` in a kept clause refuse `profile_prohibited_operator`.
  Checking a kept clause yields a refusal or a retained checked operation
  clause. It adds no unit-declared state clause, requestable claim or
  requirement record. S4 emits the imported clause through
  [FR-105](FR-105-emit-state-nodes.md), preserving the original model-operation
  association and authored position.
- A `requires` clause is a precondition: it reads only the state before the
  invocation. If its text uses `pre(e)`, then the checker SHALL refuse
  `wrong_snapshot`/`forbidden-pre-read`, the cause FR-104 gives a unit `pre`
  clause that reads `pre(e)`. The refusal SHALL name the operation's
  `DeclarationKey`, and SHALL be located at `Operation.pre[k]`, k being the
  clause's position in that list. A kept clause's location is the typed
  origin `ModelOperationClause` (operation, kind, position), which is not a
  unit state clause's origin. The clause's artifact id and span are the kept
  clause's own, found from that operation, kind and position. No checked
  package is produced.
- An `ensures` clause is the operation's postcondition and may use `pre(e)`.
  It is retained on the operation as its postcondition clause, bound to that
  operation's `DeclarationKey`, and it adds no declaration. A checking
  refusal of an `ensures` clause is located at `Operation.post[k]` in the same
  form.
- A text that fails FR-146 parsing or Boolean checking refuses with the
  refusal that parse or check gives, located at `Operation.pre[k]` for a
  `requires` clause and `Operation.post[k]` for an `ensures` clause.
- These kept clauses are distinct from the two unit-level forms. A unit `pre`
  or `post` `StateClauseForm` (FR-102) is a clause the unit authors about an
  operation, and a unit `operation-body` is the candidate body the unit
  authors. The domain package's `requires` and `ensures` are the operation's
  own contract and are never unit clauses and never an operation body. They
  do not supply, replace or stand in for a unit `StateClauseForm` or
  `OperationBodyForm`, and they do not set `has_body` or select a dispatch
  candidate. The unit `pre`/`post` `StateClauseForm`s supply additional
  operation contract clauses. S2 retains their expression trees and source
  provenance under FR-102, and the S3 assembler associates them with the
  resolved operation identity. An operation with no matching unit body has
  `has_body = false` and is not a dispatch candidate.
- The kept `ensures` text is separate from `OperationMemberRecord`'s
  `own_postcondition_clauses`, which are FR-151's refinement guard facts
  (`present(self.f)` or one ordering against an integer literal).
- The `run` command evaluates the kept `requires` and `ensures` in the run of
  the operation over one invocation and reports a false clause as a
  violation (FR-702).

## Acceptance Criteria

For AC-12, equal checked facts do not imply equal authored byte ranges. Source
regions in `source_map`, declaration regions and the `region` member of each
`checked_term_data.use_locations` row SHALL select the actual expression in
each input. All other checked-term members, including each consuming-use
root, slot, application, visit and relative location, remain equal.

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-103-AC-1 | The ConfigVersion domain package (TC-458 fixture: object type `ConfigVersion` with `versionNumber: VersionNumber` bound to `Int[0, 1000]` and optional `parent: ConfigVersion`, population `config_history` over `ConfigVersion` with extent `closed`, and operation `attemptUpdate` with no parameters, result `Boolean` and frame `modifies [ConfigVersion/versionNumber]`) admits. The assembled `Config::ConfigVersion` has fields `versionNumber: Int[0, 1000]` and `parent: Option<Reference<Config::ConfigVersion>>`, and operation `attemptUpdate` with no parameters, result `Boolean` and an effect whose `modifies` is exactly the `versionNumber` field key. FR-056's `value-type/v1` scalar reader is verified end to end through `admit_unit`/`PackageDeclarations::assemble` by a dedicated bound-scalar fixture (`fsl-semantics/tests/it/model_operations.rs::bound_integer_value_type_admits_and_assembles`), and the shared `ConfigVersion` fixture this row's own tests use declares `versionNumber` as that same bound `VersionNumber` scalar. | Test |
| FR-103-AC-2 | The same package with `modifies [ConfigVersion/missing]` refuses `missing_declaration`/`missing-name` at that entry; with `modifies [ConfigVersion]` (an object type) or `creates [ConfigVersion/versionNumber]` (a field) it refuses `invalid_model_binding`/`malformed-declaration` at that entry; with a relationship `Supersedes` declared, `modifies [Supersedes]` admits and the operation's effect modifies `Supersedes`, while `creates [Supersedes]` refuses `invalid_model_binding`/`malformed-declaration` at that entry; with both `modifies [ConfigVersion/missing]` and `creates [ConfigVersion/versionNumber]` it reports only the `modifies` refusal. No declaration is admitted in a refusing case. | Test |
| FR-103-AC-3 | An operation with a parameter `note: Decimal` refuses `unsupported_construct`/`declaration-form` at the parameter, at I1 (intake) -- the same stage and cause a field of that type refuses at, per this FR's own Behavior ("as a field of that type does"); an operation with parameter `delta: VersionNumber` admits it typed `Int[0, 1000]`. FR-056's `value-type/v1` scalar reader is verified against both halves over the shared `ConfigVersion` fixture. The parameter type is `Decimal`, not this row's earlier `Text`: the FCD schema validator's native-scalar vocabulary has no `Text` entry (it spells the concept `String`), so `Text` cannot reach even I1 through the real pipeline, and FSL's own `NativeValueType` has no `String` variant either -- that cross-repo vocabulary gap is QSL-290, not fixed here. | Test |
| FR-103-AC-4 | A package holding `Address { street: Text[0, 64; nfc] }` and object `Account { address: Address }` assembles both declarations beside an object operation. A clause that reads `deref(a).address.street` checks against the record's effective fields, and checked-package emission types `Account.address` by the self-typed `model`/`record_value_type` node with its `ModelOwner`. No `UnsupportedModelMember` names `Address`, and no `Reference<Address>` is emitted. | Test |
| FR-103-AC-5 | Admission is deterministic: admitting the ConfigVersion package twice, and admitting it with its operation and population records reordered in the document, gives equal `PackageDeclarations` and equal effect key lists. | Test |
| FR-103-AC-6 | A frame modifying `Account.address` and a frame entry naming `Address.street` bind distinct declaration-and-field pairs; a record subtype's inherited field resolves through its effective fields. An operation parameter and result typed `Address` retain record value typing through check and emission; a record node supplied as an object-reference target refuses the FSpec FR-322 derived-shape check. | Test |
| FR-103-AC-7 | K2's `OrderLifecycle` with operation `place` given `ensures` `self.placed` admits after the same 21 charges as K2 and adds no declaration. The `OperationMemberRecord` of `place` holds one `ensures` clause with language `filament`, text `self.placed`, position 0, and the source identity of its `origin` (operation key, artifact id, span), and no `requires` clause; `self.placed` is bound as the postcondition of `place`. A domain package whose operation declares no `pre` and `post` keeps empty lists. | Test (TC-993) |
| FR-103-AC-8 | K2 with `OrderLifecycle` given field `cancelled`, and `place` given `requires` `pre(self.placed) = false`, refuses `wrong_snapshot`/`forbidden-pre-read` naming `ix://test/orders/OrderLifecycle/place` at `Operation.pre[0]`, with no checked package. A kept clause is checked under no profile: integer `div` in it refuses `profile_prohibited_operator`. The same package with `requires` `not self.placed` and `ensures` `self.placed and not self.cancelled` checks, and an `ensures` that reads `pre(self.placed)` checks. | Test (TC-993) |
| FR-103-AC-9 | A domain operation's `requires` and `ensures` texts do not become unit clauses or bodies: with domain texts `false` on `A.size` and `B.size` and unit `pre`/`post` clauses `true`, the retained unit clauses are `true`, and `has_body` is set only by the unit `operation-body` declarations. | Test (TC-986) |
| FR-103-AC-10 | Intake reads an operation's inline `redefines` property as the key of the operation it redefines: in a package where `Sub.size` declares `redefines` `ConfigVersion/size`, the admitted record of `Sub.size` names `ConfigVersion/size`, and `ConfigVersion.size`, which declares none, redefines nothing. | Test |
| FR-103-AC-11 | A package declaring interface `Flow`, object types `Sys` and `Pump`, part `SysPump` (owner `Sys`, declared type `Pump`, multiplicity `[1, 1]`), port `PumpOut` (owner `SysPump`, interface type `Flow`, direction `out`, multiplicity `[1, 1]`) and allocation `PumpAlloc` (source `PumpOut`, target `SysPump`) admits and assembles with no `UnsupportedModelMember` refusal and no type-environment declaration for the three records. Intake reads `SysPump` as a Part record with that owner, type and multiplicity, `PumpOut` as a Port record with that owning part, interface type, direction and multiplicity, and `PumpAlloc` as an Allocation record with that source and target. A unit `model N` over it whose protocol declares `role r on N::PumpOut` checks, and the role's model member is `PumpOut`'s declaration key with `N`'s package selection. | Test (TC-3013) |
| FR-103-AC-12 | Over FSpec TC-2054's `test/refunds` unit, `pre NoteBy using v on R::Order::note { present(secondApprover) }` checks; `present(secondApprover) implies deref(value(secondApprover)).badge > 0` checks; an unguarded `value(secondApprover) = firstApprover` refuses `undefined_expression`/`unproved-presence`; `deref(secondApprover).badge > 0` refuses `ill_typed`/`type-mismatch` at `deref(secondApprover)`. A `Desk` invariant calling `deref(self.order).note(self.staff)` checks and lowers to the same `semantic_graph` nodes and `checked_term_data` as `deref(self.order).note(self.staff, absent)`, its `dispatch_call` carrying the `none` literal as the third operand; `deref(self.order).note(self.staff, Some(self.staff))` checks; `deref(self.order).note()` refuses `ill_typed`/`type-mismatch` at the call naming `note` and position 0; the bare argument in `deref(self.order).note(self.staff, self.staff)` refuses `ill_typed`/`type-mismatch` at the second argument; and `deref(self.order).note(self.staff, absent, self.staff)` refuses `ill_typed`/`type-mismatch` at the call naming `note` and position 2 (FSpec FR-151-AC-20, FR-322-AC-476). | Test (TC-3040) |
| FR-103-AC-13 | For K2's `OrderLifecycle/place`, intake resolves each `pre` and `post` id in `OrderLifecycle.clauses[]`, retaining the referenced clause's `language`, exact `text` and source origin in the corresponding `requires` or `ensures` record and preserving list order and position. The resolved language is copied from the declaration named by the id. A `pre` or `post` id absent from that same `clauses[]` refuses `missing_declaration`/`missing-name` at the exact indexed operation entry (`Operation.pre[i]` or `Operation.post[i]`) and admits no operation record, even when an ancestor or another type declares the same id. An operation with no references keeps empty lists. | Test (TC-993) |
| FR-103-AC-14 | Public normalization of caller-constructed operation `pre` and `post` lists refuses every invalid language in FR-366-AC-12, both alone and beside a valid `filament` clause, as `invalid_model_binding`/`malformed-declaration` at `Operation.pre[k].language` or `Operation.post[k].language`, retaining the operation identity and the clause's available artifact/span. The admitted foreign languages remain unchanged and are not parsed as Filament. Existing operation checks retain their order and declaration-record charges precede refusal. | Test |
| FR-103-AC-15 | A kept `requires` or `ensures` clause naming a case through the declaring type's namespace binds the same case under importing aliases `Shop` and `External`. A case named through either import alias refuses `missing_declaration`/`missing-name`, identifying the operation and the clause's position. | Test |

## Dependencies

- FR-056 (intake and assembler), FR-081 (effective view), FR-084
  (population records).
- FR-086 (systems classification and allocation admission), FR-218 and
  FR-897 (Port roles and Connection channels), FR-480 (per-unit alias
  resolution of a Port role).
- FSpec FR-154, FR-340 and `model-complete.md`'s Frames row.
- filament-core-data's Semantic IR reader already validates an operation's
  `frame` shape
  (`crates/semantic-ir/src/schema.rs:1656-1663`).
