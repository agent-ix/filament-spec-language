---
id: TC-465
title: "Admission refuses or reports incomplete for each input defect, in check order"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-106
    type: verifies
---
# TC-465: Admission refuses or reports incomplete for each input defect, in check order

## Description

Verify that each FR-106 admission condition fails alone with its code, cause
and input path, that completeness precedes closure, that the frame compares
scalar as well as reference fields, and that a document with several defects
reports the first by FR-106's order.

Scope: FR-106-AC-3, FR-106-AC-4, FR-106-AC-5, FR-106-AC-7, FR-106-AC-11, FR-106-AC-12, FR-106-AC-13, FR-106-AC-85, FR-106-AC-88, FR-106-AC-89.

## Test Procedure

Start from TC-464's healthy-parent snapshot and selection (for the `Current`
rows) or its changed-version invocation (for the `Invocation` rows). Apply one
mutation per row and admit.

| # | Check | Mutation | Expected |
| --- | --- | --- | --- |
| 1 | 1.1 | selected snapshot missing from the provision | `Incomplete`, `unavailable_observation`/`missing-required-artifact` |
| 2 | 1.2 | snapshot of 1 MiB + 1 byte | `stage_limit_exceeded`, `input-bytes-exceeded` |
| 3 | 1.2 | a field value nested 10,000 `present` levels deep, within the byte limit | the same code and cause as that field value nested 2 levels deep (FR-261); no outcome names a depth |
| 4 | 1.3 | **Retired (no provision digest; FR-106-AC-3 check 1.3 removed).** | n/a |
| 5 | 1.4 | `format` `native-state-input/1` | `unknown_wire`/`unsupported-wire` |
| 6 | 1.5 | `populations` removed | `invalid_runtime_input`/`missing-member` |
| 7 | 1.6 | an extra top-level member `note` | `invalid_runtime_input`/`unknown-member` |
| 8 | 1.7 | blank `authority` in document and selection | `invalid_source_identity`/`blank-label`, `label` `authority` |
| 10 | 2 | `Current` selecting `VersionAdvances` | `wrong_snapshot`/`wrong-observation` |
| 11 | 3 | the current snapshot's `observation` set to `pre` (and `anchor` removed) | `wrong_snapshot`/`wrong-observation` |
| 12 | 3 | the selection's anchor `{handler, other}` | `wrong_snapshot`/`wrong-anchor`, naming both |
| 13 | 4 | `model` identity of another package | `invalid_model_binding`/`wrong-model-selection` |
| 14 | 5 | invocation `operation` `other` | `wrong_snapshot`/`wrong-invocation` |
| 15 | 6.1 | population `ix://example/config-version/other` | `invalid_runtime_input`/`wrong-role-mapping` |
| 16 | 6.3 | an exact second object keyed `root` | `duplicate_object`/`duplicate-identity` at the second; when the repeated key has a different type identity or field value, `invalid_runtime_input`/`conflicting-identity` at the second |
| 17 | 6.2 | a package variant whose `ConfigVersion` has field `tags` typed a set of a population | `unknown_required_feature`/`unsupported-feature` at `tags` |
| 18 | 6.5 | `versionNumber` `{"boolean": true}` | `invalid_runtime_input`/`wrong-value-kind` |
| 19 | 6.5 | `root.versionNumber` `"01"` | `invalid_runtime_input`/`invalid-value` at `root`, `versionNumber` |
| 20 | 6.5 | `root.versionNumber` `"-1"`; then `child.versionNumber` `"1001"` | `invalid_runtime_input`/`invalid-value`, naming `root` then `child` and `versionNumber` |
| 21 | 9 | `self` `{config_history, ghost}` | `invalid_runtime_input`/`wrong-role-mapping` |
| 22 | 10 | invocation `result` `null` | `invalid_runtime_input`/`missing-member` |
| 23 | 7 | `complete: false` and `child.parent` naming `missing` | `Incomplete`, `incomplete_population`/`incomplete-scope`, no dangling record |
| 24 | 8 | row 23 with `complete: true` | `dangling_reference`/`absent-target-in-complete-population`, naming `missing` and `config_history` |
| 25 | 7 | healthy-parent plus a second population `ix://example/config-version/archive` over `ConfigVersion`, `complete: false`, that no reference names | admitted |
| 26 | 11.3 | post `child.parent` absent | `frame_violation`/`unauthorized-change`, naming `child` and `parent` |
| 27 | 11.3 | a package whose `attemptUpdate` frame modifies only `parent`, with the changed-version invocation (post `child.versionNumber` 4) | `frame_violation`/`unauthorized-change`, naming `child` and `versionNumber` |
| 28 | 11.4 | invocation `created: [{config_history, child}]` | `population_delta_mismatch`/`delta-disagreement` |
| 29 | 1.3 over 1.6 | **Retired (no provision digest; row 4 retired).** | n/a |
| 30 | 6.5 walk order | `root.versionNumber` `"-1"` and `child.versionNumber` `"1001"` together | `invalid_runtime_input`/`invalid-value` at `root` |
| 31 | 11.2 over 11.3 | post deletes `root` and sets `child.parent` absent | `frame_violation`/`unauthorized-change` naming the deletion of `root` |
| 32 | 6.1 | a package variant that adds object type `Note`, a member type of no population, and an object `n1` of type `Note` in `config_history` | `invalid_runtime_input`/`wrong-role-mapping` at `n1` |
| 33 | 6.4 | `root` without its `parent` field | `invalid_runtime_input`/`missing-member` at `root`, `parent` |
| 34 | 6.4 | `root` with an extra field `label` `{"boolean": true}` | `invalid_runtime_input`/`unknown-member` at `root`, `label` |
| 35 | 10 | probe invocation with `parameters` `{}` | `invalid_runtime_input`/`missing-member` at `target` |
| 36 | 10 | probe invocation with an extra parameter `other` naming `{config_history, root}` | `invalid_runtime_input`/`unknown-member` at `other` |
| 37 | 10 | probe invocation with `target` `{"integer": "1"}` | `invalid_runtime_input`/`wrong-value-kind` at `target` |
| 38 | 10 | probe invocation with `result` `{"boolean": true}`, selected for the postcondition `ProbeHolds` | `invalid_runtime_input`/`unknown-member` at `result` |
| 39 | 11.1 over 11.2 | a package variant where `Sub` specializes `ConfigVersion` and is a member type of `config_history`; post changes `child`'s type to `Sub`, sets `child.parent` absent and deletes `root` | `frame_violation`/`unauthorized-change` naming `child`'s type change |
| 40 | 11, population order | pre and post list `archive` (complete, object `a1` with `parent` absent) before `config_history`; post sets `a1.parent` to a present reference and `child.parent` absent | `frame_violation`/`unauthorized-change` naming `a1` and `parent` in `archive` |
| 41 | 11, one-sided population | post adds a population `archive` absent from pre, holding object `a1` (`parent` absent), with `created` unchanged | `frame_violation`/`unauthorized-change` naming the creation of `a1` in `archive` (pre side admitted as empty) |
| 42 | 1.7 label order | blank `authority` and blank `identity` in document and selection | `invalid_source_identity`/`blank-label`, `label` `authority` |
| 43 | 8 over a parameter | probe invocation with `target` `{config_history, missing}` | `dangling_reference`/`absent-target-in-complete-population`, naming `missing` and `config_history` |
| 44 | 6.5 | a package variant that adds object type `Other`, unrelated to `ConfigVersion`, and a population `others` over it; `child.parent` naming `o`, an `Other` object of a complete `others` | `invalid_runtime_input`/`wrong-value-kind` at `child`, `parent` |
| 45 | 1.3 over an unread member | the authorized-change invocation (pre `root` at 1, post `root` at 2) selected for the precondition `AttemptUpdatePre`, with `post` `9007199254740993`, `result` `0.1000000000000000000001`, `created` `[0,1e-400]` or `deleted` `[{"a/b":18446744073709551616}]`, one at a time; then each member holding `2`, `0.1`, `[0,1e-300]` or `[{"a/b":9007199254740992}]` | `noncanonical_wire`/`inexact-integer` at `/post`, `inexact-number` at `/result` and `/created/1`, `inexact-integer` at `/deleted/0/a~1b`, each in the record's `document_pointer`; each exact replacement admits |

Rows 25, 40 and 41 need the fixture package to declare a second population
`archive`. Every population declaration is an unbounded `Population(None)`
(FR-104-check-state-clauses.md:194-195, as amended): no wire
field expresses a maximum, and none is needed. `archive`'s own declared
member type is `Sub` (see row 39), not `ConfigVersion` itself: population
coverage is by conformance downward only, so a population whose member is
`Sub` never covers a clause on `ConfigVersion` (`config_history` stays the
sole population `ConfigVersion`'s own clauses resolve against), and two
unbounded populations both declaring `ConfigVersion` directly would still
refuse ambiguous_declaration/ambiguous-name at S3 regardless of any maximum
(FR-104-AC-5, TC-461 step 5). Rows 40 and 41 set `a1.parent` to a present
reference to `config_history`'s `child`. A `Reference<ConfigVersion>` field
also admits a `Sub` object, since `Sub` conforms to `ConfigVersion`
(FR-106 check 6.5); row 44's `Other` conforms to no type of the package but
itself, so its reference refuses. Rows 35 to 38 and 43 use
TC-466 step 3's `probe` package variant: `probe(target: ConfigVersion)` on
`ConfigVersion`, no result, empty frame. Rows 35 to 37 and 43 select the
precondition `ReachesTarget`. Row 38 selects a postcondition on `probe`,
`post ProbeHolds using v on Config::ConfigVersion::probe { true }`, because
the result check is a postcondition's: a precondition selected by
`Invocation` never reads `result` (FR-106-AC-9). Their
base invocation has `operation` `probe`, `self` `{config_history, child}`,
`parameters` `{"target": {"reference": {"population":
config_history, "key": "root"}}}`, `result` `null`, and the healthy-parent
snapshot as both pre and post. Tag the tests
`#[trace("TC-465", "FR-106-AC-n")]`.

FR-106-AC-12: admit an `Int[0, 1000]` scalar `-1`, `1000` and `1001` with no
witness sink, then `-1`, `1001` and `7` with one; admit a sequence field of
`Int[0, 1000]` elements `5`, `1001` with a sink; admit a `PreCall` over a
package whose operation declares an `Int[0, 1000]` parameter with `-1`, under
default and `Witness` limits; admit the wrapping-debit invocation under
`Witness`, and with `-1` in its pre snapshot.
FR-106-AC-13: admit the wrapping debit under default limits, run it through
`run_clause`'s `Clause` selection of `VersionAdvances` and its `Frame`
selection of `attemptUpdate`.
FR-106-AC-85: over a package variant in which `Item` carries `max` `3` on
`ms` and declares `meter(q: ms): ms`, admit `q` `3 ms` and then `4 ms` as a
`PreCall` argument, and as the argument of an `Invocation` selected for a
precondition and for a postcondition, in a `Frame` run, and in a
value-invariant selection.
FR-106-AC-88: over the unit-member fixture, carry `max` `3` on `ms` on a record
value type that declares no field, then carry it there with `appliesTo` an alias
`D` of `ms`, with object fields typed `ms` and `D`.
FR-106-AC-89: over a record `Span` specializing `Base { d: ms }` and a field
typed `Map<Text, ms>`, read the bounds and check a map holding `1 ms` and
`4 ms`, then `1 ms` and `3 ms`.

## Expected Results

Each row gives exactly its expected record and nothing else. Rows 1 and 23
are `Incomplete`, row 25 admits, and every other row is `Refused`. No failing
row yields an `AdmittedObservations`. FR-106-AC-12: with no sink `-1` refuses
`invalid_runtime_input`/`invalid-value`, `1000` admits; with a sink `-1` and
`1001` admit exactly and are reported with `[0, 1000]`, `7` reports nothing,
and the sequence element is reported at index 1; the argument refuses under
both limits naming the parameter; the wrapping debit reports `child`,
`versionNumber`, `[0, 1000]` and -1; the out-of-range pre snapshot refuses.
FR-106-AC-13: each of the three refuses `invalid_runtime_input`/
`invalid-value` naming `child` and `versionNumber`.
FR-106-AC-85: each `3 ms` admits; each `4 ms` refuses `invalid_runtime_input`/
`invalid-value` naming `q`, the constraint, `max` and `3`, at `/parameters/q`.
FR-106-AC-88: the record value type's bound is on the `ms` field; naming `D`, it
is on the `D` field only.
FR-106-AC-89: the bound is on `Span` at `d` and on the map; the map holding
`4 ms` violates it at its second entry and the other satisfies it.
