---
id: FR-506
title: "Bound model admission by named spine limits"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-004
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-015
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-041
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-255
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-056
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-030
    type: references
---
# FR-506: Bound model admission by named spine limits

## Description

`src/native_model` bounded a model by `ModelLimits` (roles, entries, nodes,
depth, artifact bytes, IR canonicalization) and by the fixed
`MAX_SEQUENCE_ITEMS` of 10,000 (FR-015-AC-2, FR-015-AC-6, FR-041-AC-7). The
ruling on QSL-858 is to delete a legacy limit only where the spine already
bounds the same resource, and to port the rest. This requirement records, for
each legacy limit, the spine limit that bounds the same resource (so the
legacy limit is deleted with its carrier), and it ports the one limit with no
spine equivalent, the declared collection maximum.

## Inputs

- A domain package admitted under FR-056 and the stage limits of FR-255.
- A declared collection maximum: the upper bound of a field's, parameter's or
  result's multiplicity, or of a sequence value type, in the model document.

## Outputs

- For each legacy dimension, the FR-255 setting that bounds it (table below).
- A new FR-255 setting `model.sequence_maximum`.

## Behavior

| Legacy limit (code) | Spine limit for the same resource | Disposition |
| --- | --- | --- |
| roles (`model roles limit exceeded`) | `model.declaration_records` | deleted with the carrier |
| entries (scalar sites, parameters, frame fields, created, deleted) | `model.declaration_records` | deleted with the carrier, provided the declaration-record count below holds |
| formal nodes (types, values, fields, variants) | `s3.nodes` and `model.declaration_records` | deleted with the carrier |
| artifact bytes: input document | `intake.input_bytes` | deleted with the carrier |
| artifact bytes: string content bound | `s3.input_bytes` and `identity.input_bytes` | deleted with the carrier |
| artifact JSON writer cap | `identity.input_bytes` | deleted with the carrier |
| IR canonicalization limit | `identity.input_bytes` | deleted with the carrier |
| nested value-type depth (hard maximum 64) | none: ADR-030 D-1 removes depth as a limit | deleted, recorded decision |
| `MAX_SEQUENCE_ITEMS` 10,000 | none | ported: `model.sequence_maximum` |

References to `identity.input_bytes` in this table and in the loosened hard
caps note below apply only at actual identity-producing boundaries, as FR-259
specifies. They do not make a model structural node or package key a byte
preimage: FR-259-AC-2 and AC-4 retire those preimages, so model admission does
not use those keys to exercise `identity.input_bytes`.

- Model normalization SHALL increment the discrete `model.declaration_records`
  count once for each declaration record intake builds from a domain-package IR node: object type,
  field, relationship, operation, clause, population, part, port, interface,
  connection or allocation. Operation parameters, operation results, frame
  entries (`modifies`, `creates`, `deletes`) and nested variant cases do not
  each add a declaration-record count.
- `model.sequence_maximum` is a member of FSL's model intake limits, an FSL-owned
  member beside the intake limits type of FR-260 (not a field of FSpec's
  `ModelNormalizationLimitsV1`, which FSL cannot extend), set through the library
  limits builder method of that name, the replay request's `stage_limits`
  entry `model.sequence_maximum` and the settings operation operand
  `model.sequence_maximum=<value>` (FR-255-AC-4).
- Intake SHALL stop before admitting a declared collection maximum above
  `model.sequence_maximum` (default 10,000; a `u32` that the caller raises or
  lowers and that is used as given, so its bound is `u32::MAX`, the width of
  a declared collection maximum; never disabled by zero) with
  the common `StopRecord` with cause `intake-limit-exceeded`, setting
  `model.sequence_maximum`, the configured bound and the declared maximum as
  the needed amount, as FR-255 Behavior 1 states for an intake size
  ceiling, before any declaration is published. The limit applies to every
  collection wrapper in used or unused declarations, including nested options
  and sequences, and is independent of any runtime length (FR-015's wording,
  kept). The refusal exits 22 (FR-285).
- Intake SHALL refuse a Text value type whose `maxLength` exceeds 1,048,576
  scalars (the Contract IR text ceiling) with
  `unsupported_construct`/`declaration-form` naming the bound; the ceiling is
  not a caller setting.
- A refusal by any limit above SHALL publish no declaration and no partial
  package (FR-015-AC-6).

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-506-AC-1 | A package with three top-level declaration records (two types and one population), two fields and one operation uses exactly 6 `model.declaration_records`; its one parameter, one result and three frame entries do not add to that count. With the limit set to 6 the package admits; with 5 it returns a `StopRecord` at `model.declaration_records` naming the bound and needed count and publishes nothing; with 0 it also stops (zero never disables). | Test (TC-1301) |
| FR-506-AC-2 | A field with multiplicity upper bound 10,000, a nested option of a sequence of maximum 10,000, and an unused declaration with maximum 10,000 all admit at the default; the same shapes with maximum 10,001 each stop with a `StopRecord` naming `model.sequence_maximum`, bound 10,000 and needed maximum 10,001, including the unused declaration; setting `model.sequence_maximum` to 10,001 admits all three. The stop exits 22. | Test (TC-1301) |
| FR-506-AC-3 | `model.sequence_maximum` 0 stops every package that declares any collection; a limit of 3 admits a maximum 3 and stops a maximum 4 at the exact boundary with the common stop record. | Test (TC-1301) |
| FR-506-AC-4 | A Text value type with `maxLength` 1,048,576 admits and with 1,048,577 refuses `unsupported_construct`/`declaration-form` naming the bound, whatever the limits. | Test (TC-1301) |
| FR-506-AC-5 | For model admission, at each of `intake.input_bytes` (document bytes) and `s3.nodes` (formal nodes), usage equal to the setting admits, usage one over and zero return a common `StopRecord` naming the setting, bound and needed count; none of the legacy messages (`model roles limit exceeded`, `model entries limit exceeded`, `model nodes limit exceeded`) is produced. The structural model keys have no `identity.input_bytes` preimage; identity-byte boundaries are tested by requirements that produce actual identity inputs, as FR-259 specifies. | Test (TC-1301) |
| FR-506-AC-6 | A model nested 200 levels deep in option and sequence value types admits under default limits (ADR-030 D-1: depth is not a limit). | Test (TC-1301) |
| FR-506-AC-7 | `model.sequence_maximum` set to 3 through the library limits builder, a replay request's `stage_limits` entry and the settings operand `model.sequence_maximum=3` each stop a declared maximum 4 with the common `StopRecord` naming bound 3 and needed maximum 4, and each admits maximum 3. | Test (TC-1301) |
| FR-506-AC-8 | `model.sequence_maximum` set to 4294967295 (`u32::MAX`) admits a declared maximum 4294967295; the settings operand `model.sequence_maximum=4294967296` is refused with the settings operation's usage refusal naming the operand and the cause `not an integer that fits a bound` (FR-255 Behavior 6), and no limit changes. | Test (TC-1301) |

## Dependencies

- **Upstream:** FR-255 (setting table; this requirement adds the row
  `model.sequence_maximum`), FR-056, ADR-030 D-1, ADR-014 B-6 (the fixed
  native-v1 ceiling that this requirement ports as a setting).
- **Loosened hard caps (planner ruling):** the deleted code clamped
  roles, entries and nodes at 10,000 and nesting depth at 64, and bounded the
  artifact at 1 MiB, each as a hard maximum a caller could only lower. On the
  spine the equivalent limits are `model.declaration_records` (100,000),
  `s3.nodes` (100,000), `intake.input_bytes` (64 MiB) and
  `identity.input_bytes`, all raisable without ceiling (FR-255), and depth is
  no limit (ADR-030 D-1). This requirement therefore loosens those legacy hard
  caps, as the planner ruled.
- **Spec/code note:** FR-015's earlier text described the sequence limit as
  `resource_exhausted` and raisable; the deleted code refused with `unrepresentable_constraint` at
  exit 20, not raisable. This requirement keeps FR-015's text and amends FR-015 to the setting name
  `model.sequence_maximum`. The planner ruled to keep FR-015's text.
