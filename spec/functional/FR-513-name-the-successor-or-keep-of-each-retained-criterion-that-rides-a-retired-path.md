---
id: FR-513
title: "Name the successor or keep of each retained criterion that rides a retired path"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-004
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-493
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-015
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-046
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-048
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-049
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-050
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-054
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-056
    type: depends_on
---
# FR-513: Name the successor or keep of each retained criterion that rides a retired path

## Description

FR-493-AC-5 requires `quire matrix` to list no criterion of a retained
requirement without a tagged test because its test went with a retired path.
The retired deletion table (QSL-858 comment, section C.5 S:E-7) listed the retained
criteria whose only tests ride on the native, composed or protocol-artifact
paths. This requirement gives each of the criteria below one disposition:
**Successor** (new criteria here or an existing spine criterion, with its test)
or **Keep until green** (the legacy code and test stay until the named
successor is green, as FR-499's rows state; there is no permanent keep). No criterion is dropped.

## Behavior

| Legacy criterion | Disposition | Successor or condition |
| --- | --- | --- |
| FR-015-AC-1 | Successor | Bounded scalars: FR-103-AC-1 (`Int[0, 1000]` ConfigVersion); units and quantities: FR-497-AC-1; bounded Rational: FR-505; duplicate-preserving sequence items: FR-046-AC-3 (TC-127); the step operation: FR-103-AC-1. The runtime-object-ID-free rule: the package holds no object identities (FR-084). |
| FR-015-AC-2 | Successor | Rational and Text site refusals: FR-505, FR-056-AC-38; sequence maximum: FR-506; unsigned, saturating and rational declarations refusing: unrepresentable on the spine (a model scalar is an `Int[lower, upper]` or a constrained value type; the document has no unsigned or saturating vocabulary), recorded here as satisfied by construction. |
| FR-015-AC-3 | Successor | FR-513-AC-1 (below). |
| FR-015-AC-4 | Successor | False source loci: positions come from the document the reader read, with no separately supplied coordinate input (FR-056 retained position, FR-154), so a false coordinate cannot be offered, by construction; two documents of one package identity, and conflicting native bindings for one formal source identity (two `model` declarations that bind one identity to different packages or versions): FR-513-AC-2. |
| FR-015-AC-5 | Successor (CHANGED CODE) | Dereference-field and operation-role resolution (TC-044): a `deref(value(r)).f` read resolves `f` on the reference carrier's target type, and a `pre`/`post` clause on `M::T::op` resolves the declared operation (the S3 check of FR-104-AC-1 and AC-3; `dereference_fields_and_operation_roles_resolve_on_the_checked_route`). CHANGED CODE (L4 spec owner ruling): an absent declared field after `deref` refuses `ill_typed`/`type-mismatch`, not `missing_declaration`, because the spine types the field read, so an absent declared field is a typing failure and not a declaration lookup. The refusal still exists (FR-015 "refuse the entire unit" holds); this is not a sunset. The AC's second clause (the legacy `link` keeps its formal identity and its `unsupported_construct` behaviour for reference and operation mappings) retires with its carrier. The legacy check that an operation parameter used outside its operation refuses is `an_operation_parameter_is_not_visible_outside_its_operation` (TC-044, FR-015-AC-5). `link_native` retires with its carrier. |
| FR-015-AC-6 | Successor | FR-506. |
| MAX_SEQUENCE_ITEMS 10,000 | Successor | FR-506-AC-2, AC-3 (as the raisable `model.sequence_maximum` setting, bounded by `u32::MAX`; see FR-506 Dependencies). |
| FR-046-AC-1 | Successor | FR-513-AC-3. |
| FR-046-AC-2 | Successor | FR-513-AC-4. |
| FR-046-AC-4 | Successor | FR-513-AC-5. |
| FR-046-AC-7 | Successor | FR-513-AC-6. |
| FR-046-AC-8 | Successor | FR-513-AC-7. |
| FR-056-AC-8 | Successor | FR-513-AC-8. |
| FR-050-AC-2, AC-3 | Successor | Emission: FR-513-AC-9. The legacy reader, its `Refusal::code` (QSL-1808; filament-protocol stopped matching on the strings in QSL-1501) and the unused `v2.header.*` and `v2.binding.*` code table (FR-513-AC-17, retired in QSL-4441) are deleted. |
| FR-050-AC-5 | Successor | FR-513-AC-10. |
| FR-054-AC-1 to AC-4 | Successor (derived relation) and Keep until green (`/3` reader) | Derived relation: FR-513-AC-11. `protocol_artifact::v3` and TC-143 are deleted (QSL-1808) behind the green derived-relation tests; the checked-package reader refuses a `filament.checked-package` version other than `v2`. |
| FR-048-AC-4 | Successor | FR-513-AC-12. |
| FR-048-AC-9 | Successor | FR-513-AC-13. |
| FR-049-AC-2, AC-5 | Successor | Admission: FR-513-AC-14. The legacy wire API is deleted (QSL-1808), and so is the unused kind vocabulary of `fsl_package::protocol_artifact_v1` (FR-513-AC-16, retired in QSL-4441). |

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-513-AC-1 | For the ConfigVersion package selected by identity, changing the bound of the `VersionNumber` field or an operation frame entry changes the checked package's bytes; changing only the source package's `version` metadata does not change those bytes or add a selection pin. Reordering set-like records (operations, populations, types) leaves the bytes equal (FR-103-AC-5). A `model` selection whose identity has no supplied package refuses `missing_import`; `ModelSelection` carries no version, digest, or content pin (FR-056, FSpec FR-321, QSL-1260). | Test (TC-1308) |
| FR-513-AC-2 | Two supplied documents with one package identity refuse `invalid_package`/`conflicting-definition` naming both, whether their contents are equal or differ, and a unit selecting that identity receives no partial binding. Multiple unit-local aliases for one package identity resolve against the same single supplied document and admit; `ModelSelection` carries no per-alias version or content that could be compared. The alias behavior remains separately covered by the existing QSL-1530/QSL-1578 cases. | Test (TC-1308) |
| FR-513-AC-3 | `predicate Positive using v(x: Int[0, 9]): Boolean { x > 0 }` called from a function, a state `invariant`, a protocol `check` and a `temporal` clause yields one callee node in the checked package, referenced by four call terms that each keep their argument order, source span and receiver; a second predicate named `Positive` in an admitted domain package is a different node and a call that could mean either refuses `ambiguous_declaration`/`ambiguous-name`. | Test (TC-1308) |
| FR-513-AC-4 | A self-calling predicate and a two-predicate cycle with no measure each refuse at check with the FR-146 `missing-measure` obligation (FR-091-AC-30); the same cycles with a measure FSpec FR-146 accepts (`predicate P using v(x: Int[0, 9]): Boolean decreases(x) { ... }`, FR-091 "Predicate form") admit, and a measure that does not decrease refuses with the `decrease` obligation (a widening of the legacy always-refuse rule, which FR-046-AC-2 is amended to state; the planner ruled for it); a call with the wrong argument count or type or unit refuses `ill_typed` at the call; a predicate whose result is not `Boolean` refuses at the assembler; an unguarded `rational(10, 1) / x` over `x: Rational[..]` refuses `undefined_expression`/`unproved-nonzero` and its counterpart guarded by FSpec FR-146's rational nonzero fact `x != rational(0, 1)` admits; the integer divisor keeps its case in a rational-typed context, where FSpec FR-147-AC-11 promotes an `Int[..]` operand of `/` exactly (the legacy literal `10 / x > 1` has no expected rational type and is ill-typed, so it is restated): `function F using v(x: Int[-10, 10]): Rational[-10, 10; 1, 10] pure { if x != 0 then 10 / x else rational(0, 1) }`, guarded by FSpec FR-146's integer nonzero fact `x != 0`, admits with a predicate calling it, and the unguarded `10 / x` refuses `undefined_expression`/`unproved-nonzero` and its calling predicate refuses too; each refusal is at the original span and the dependent calls refuse too. | Test (TC-1308) |
| FR-513-AC-5 | Query evaluation over `Sequence<Int[0, 9]>`: an invalid request or value refuses before any result whatever its position; the empty sequence gives `size` 0, `contains` false, `forall` true, `exists` false, empty `filter`, empty `map`, `count` 0 and `sum` 0; `contains`, `forall` and `exists` stop at the decisive occurrence and ignore later unavailable data but report unavailable data met before it; `filter`, `map`, `count` and `sum` met-unavailable return the incomplete outcome with no partial output; the maximum-admitted and a nested input keep occurrence order and duplicates. | Test (TC-1308) |
| FR-513-AC-6 | For one predicate-expanding, nested-traversing query returning a retained sequence, the setting `accounting.work_units` at its measured usage completes, usage less one gives `Incomplete` at `accounting.work_units`, and 0 gives `Incomplete`; the same for `accounting.result_units` against the retained output; a retry with a fresh meter returns the first result, and the earlier immutable inputs are unchanged. | Test (TC-1308) |
| FR-513-AC-7 | The emitted call and query records of AC-3 and AC-5's package keep the original handles, binder scopes, type and unit selections and captures (FR-093); the run report names the stage that produced each result (`check` evidence versus `replay` evaluation evidence: FR-267's `native-run-result/2` `disposition.stage` is `compile` for a spine check result and `evaluate` for an executed replay) and a `check` pass never stands for an unexecuted replay (the strict reader refuses a `compile`-stage document carrying an outcome or truth, and an `evaluate` result relabelled `compile`). | Test (TC-1308) |
| FR-513-AC-8 | The filament-core-data#173 architecture fixture, read by the spine's I2 intake, resolves its ports with owning part, direction, interface type and multiplicity, admits a connection between them under FR-152, and a `1-draft` unit whose `model` declaration selects the package binds references to its field, port and connection declarations (FR-036-AC-9); this is the FR-056-AC-8 test on the spine, with the fixture, not the composed linker. | Test (TC-148, TC-1308) |
| FR-513-AC-9 | A `temporal_bindings` selection with a surplus entry, a duplicate for one node, entries out of `NodeRef` order, an entry for a node of another package, an out-of-range node, a profile and definition mismatch, or a clock alternative the profile does not take each refuses at emission with the cause FR-050-AC-14 gives (`invalid_package`/`timed-node-reference` for node defects, `missing_declaration`/`missing-selection` for omissions) and no package; an empty or over-long `clock_name`, a zero, negative, unreduced or overflowing period, a substituted epoch, unit or sequence authority, and a substituted definition identity each refuse `invalid_package`/`invalid-value` naming the field; none is defaulted. A selection carries the temporal definition identity it selects (`TemporalClockSelection::definition`, an authority and identity pair, built by `TemporalClockSelection::new` from the clock alternative's definition), and that identity is substituted when it is not the declaration's `temporal_profile` law, the definition the lock's `profile_selections` row names for the clause (FSpec FR-322 "Temporal clock bindings"). The wire row stays `{declaration, occurrence, clock, clock_name}`: no definition revision, artifact reference, digest, pin or seal exists to substitute, and the identity is not recorded a second time. | Test (TC-1308) |
| FR-513-AC-10 | For a package with N temporal bindings, fresh S4 emissions reproduce the same exact byte sequence; S3's checked declaration preimages and I2's read are each bounded by their stage's `input_bytes`: the measured size admits, one byte short refuses naming `s3.input_bytes` or `i2.input_bytes`, respectively, and a retry with sufficient limits reproduces the same bytes. | Test (TC-1308) |
| FR-513-AC-11 | For each checked protocol clause, the spine derives its activation relation only from that clause's validated structural node identity, activation trigger and required temporal node identities; it returns one row per unique requirement, in structural clause and temporal-key order. The relation round-tripped through emission and the I2 reader is unchanged. The package carries no independent activation-mapping input, so rows cannot be supplied, reordered or replaced by profile, clock, display name, source position, timestamp or observation; the reader refuses a missing dependency, a foreign, absent or otherwise invalid trigger/temporal node, a duplicate requirement, an activation kind other than `origin` or `each`, and an `each` without its trigger before a view is admitted. The checked-package reader refuses the incompatible `filament.compiled-protocol/1`, `/2` and `/3` envelopes rather than upgrading them. The legacy `/3` reader and TC-143 remain until QSL-1501 repoints filament-protocol. | Test (TC-1194, TC-1308, TC-143) |
| FR-513-AC-12 | In a choice or repeat guard, a `visible` atom that the owner cannot causally see (a binder of another branch, a success-only effect binder, a value owned by another role) refuses at S3 with the FR-218 visible-entry typed cause, also when it appears only in an operand a short-circuit would skip. A same-spelled name of another owner is not a visible-entry case: if its binder is simultaneously active, the later binder refuses `ambiguous_declaration`/`ambiguous-name` at that binder, naming the earlier active binder (FR-113); disjoint or ended binder scopes may reuse a name. A guard that reads a name bound only in another protocol refuses `missing_declaration`/`missing-name` at the read as an out-of-scope read (FR-218-AC-17, AC-18), except that such a name in an operand a literal `true or` or `false and` skips refuses `ill_typed` (FR-013-AC-3). | Test (TC-1308) |
| FR-513-AC-13 | The emitted package of a protocol unit is read by Contract IR's reader independently of FSL and admitted; changing the source identity, the domain-package identity or the result identity, or re-serialising the bytes non-canonically, is refused by the reader. | Test (TC-1308) |
| FR-513-AC-14 | FR-106 admission refuses a duplicate, surplus, foreign or wrong-type member of a snapshot or population, keeps population, window and clock inputs distinct, refuses a duplicate storage key, and admits distinct observation occurrences of one observation under their complete observation, model, universe, object-type and object identity; evaluation of a dereference to a target absent from a complete population is `undefined` with reason `absent-key`, and to a target of an unavailable membership or closure is the incomplete unavailable outcome (FR-049-AC-5). | Test (TC-1308) |
| FR-513-AC-15 | `quire matrix` lists FR-050-AC-2, AC-3, FR-054-AC-1 to AC-4, FR-049-AC-2 and AC-5 each with a tagged test in a checked-package, evaluation or replay crate (`fsl-package`, `fsl-eval`, `fsl-replay`); the compiled-protocol readers and their tests are deleted (QSL-1808), so no retained criterion rides a deleted path and none is untagged. | Test (TC-1308) |
| FR-513-AC-16 | **RETIRED in QSL-4441; historical only.** The versioned `fsl_package::protocol_artifact_v1` API serializes and deserializes exactly `ArtifactKind::{Population, Window}` as `population` and `window`, and `BindingKind::{Population, Window, Clock}` as `population`, `window` and `clock`; each kind round-trips to the same variant, every other string is refused, and the legacy root wire enums serialize the overlapping values from this API. Ruling (ADR-043): no producer, reader or consumer used the `protocol_artifact_v1` and `_v2` modules, which are deleted with their tests. | Test (TC-136), retired |
| FR-513-AC-17 | **RETIRED in QSL-4441; historical only.** The versioned `fsl_package::protocol_artifact_v2::RefusalCode` table owns every exact `v2.header.*` and `v2.binding.*` spelling. The legacy v2 reader, its `Refusal::code` and the other `v2.*` code families are deleted (QSL-1808; QSL-1501 repointed filament-protocol). Ruling (ADR-043): no producer, reader or consumer used the `protocol_artifact_v1` and `_v2` modules, which are deleted with their tests. | Test (TC-1308), retired |

## Dependencies

- **Upstream:** FR-493-AC-5, planner rulings 5,
  8 and 9 on QSL-858. The FR-015-AC-5 row is covered by the spine port delivered under QSL-1682.
- **Same-spelled foreign owner (FR-513-AC-12):** the criterion as first written listed a
  same-spelled name of another owner among the guard atoms refused with the
  FR-218 visible-entry cause. Under FR-113's active-local rule, simultaneous
  binders with that spelling refuse as ambiguous; disjoint scopes may reuse the
  spelling. The criterion distinguishes these cases and retains the FR-218
  visible-entry outcome for values that are otherwise in scope but not
  causally visible.
- **FSpec contract questions:** FR-513-AC-11 and AC-13 assume the FSpec FR-322
  reader refuses the mutations they list; FR-513-AC-9's `invalid-value` is the
  FR-480-AC-4 cause reused. Where FSpec names another cause the criterion is
  reworded, not dropped.
