---
id: TC-1301
title: "Bound model admission by named spine limits"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-506
    type: verifies
---
# TC-1301: Bound model admission by named spine limits

## Description

Verify that each legacy native-model limit is bounded on the spine by the
setting FR-506 names, that the collection maximum is a raisable setting, and
that nesting depth is no limit. Scope: FR-506-AC-1 to FR-506-AC-8.

## Test Procedure

Fixture `L0`: domain package with types `VersionNumber` and `ConfigVersion`,
the `config_history` population, and `ConfigVersion` fields `versionNumber`
and `parent`. Its `attemptUpdate` operation has parameter `p`, a result, and
`modifies`, `creates` and `deletes` frame entries. The three top-level
declaration records (two types and one population), two fields and one
operation total 6 declaration records; the parameter, result and frame entries
are nested and do not add to that discrete count.

| Row | Setting and input | Expected |
| --- | --- | --- |
| 1 | `model.declaration_records` 6, L0 | admitted |
| 2 | `model.declaration_records` 5, L0 | common `StopRecord` at `model.declaration_records`, needed count 6, no declaration published |
| 3 | `model.declaration_records` 0, L0 | common `StopRecord`; zero does not disable the bound |
| 4 | defaults; field maximum 10000; option of sequence maximum 10000; unused declaration maximum 10000 | all admitted |
| 5 | defaults; the three of row 4 at 10001, one package each | each common `StopRecord` names `model.sequence_maximum`, bound 10000 and needed maximum 10001 (unused one included), cause `intake-limit-exceeded`, exit 22 |
| 6 | `model.sequence_maximum` 10001, the three of row 5 | all admitted |
| 7 | `model.sequence_maximum` 0, a package with any collection | common `StopRecord`; zero does not disable the bound |
| 8 | `model.sequence_maximum` 3 with maximum 3, then 4 | 3 admitted; 4 stops with common `StopRecord` |
| 9 | Text `maxLength` 1048576, then 1048577 | admitted, then `unsupported_construct`/`declaration-form` naming the bound |
| 10 | `intake.input_bytes` equal to L0's document bytes, one byte over, 0 | admitted; the over-bound and zero cases return a common `StopRecord` naming the setting, bound and needed byte count |
| 11 | `s3.nodes` at exact usage, one node over, and 0 | admitted; over-bound and zero return a common `StopRecord` naming `s3.nodes`, bound and needed node count; identity-byte boundaries are covered at actual identity-producing inputs under FR-259, not model structural keys |
| 12 | row 2, 5, 10, 11 refusals | none contains `model roles limit exceeded`, `model entries limit exceeded` or `model nodes limit exceeded` |
| 14 | `model.sequence_maximum` 3 through the builder, `stage_limits` and the settings operand; maximum 4, then 3 | common `StopRecord` with cause `intake-limit-exceeded`, setting, bound 3 and needed maximum 4; then admitted |
| 15 | `model.sequence_maximum` 4294967295 with a declared maximum 4294967295; operand `model.sequence_maximum=4294967296` | admitted; usage refusal naming the operand, cause `not an integer that fits a bound`; no limit changes |
| 13 | defaults; model 200 levels deep of option and sequence value types | admitted |

Tag the test `#[trace("FR-506-AC-1", "FR-506-AC-2", "FR-506-AC-3", "FR-506-AC-4", "FR-506-AC-5", "FR-506-AC-6", "FR-506-AC-7", "FR-506-AC-8", "TC-1301")]`.

## Expected Results

Each row's Expected column; a refusal publishes nothing.
