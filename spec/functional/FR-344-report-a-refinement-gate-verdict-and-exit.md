---
id: FR-344
title: "Report every refinement case result with one verdict and its FSpec FR-301 exit code"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-034
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-017
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-343
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-345
    type: traces_to
  - target: ix://agent-ix/filament-specification/FR-301
    type: depends_on
---
# FR-344: Report every refinement case result with one verdict and its FSpec FR-301 exit code

## Description

When a refinement gate (FR-340, FR-345) has a result for every case and
every malformed pair, it SHALL write one report listing every result, give
one verdict for the run, and exit with the FSpec FR-301 exit code for that
verdict.

## Inputs

The case results of FR-343 or FR-345, FR-345's layer and edge results, and
FR-340's pair-level tool-failure results.

## Outputs

- A JSON report on stdout with, in this member order: `cases`, a list of
  every result, each holding the case's name (for a versioning case, the
  prior and superseding `RawSourceRef`s and the selection; for a layering
  case, FR-345's name), each side's class, stage and codes (none for a case
  that could not be formed, which names its defect instead), any limit
  reached, and the result; then `verdict`; then `exit`; then `scope`, the
  closed string `listed-cases`: the report is evidence over the listed cases
  of one corpus in one build only, `success` means that no listed case
  regressed, and it is never a requirement record, a claim settlement or a
  `proved`.
- The process exit code.

## Invocation and exit

The comparison cores, the corpus generator and the report types are the
library `fsl_qualification::refinement` (`compare`, `layering`, `report`,
`versioning`), the one home of both gates. The refinement gates are also
xtask repository gates, in the family of `seam-probe`, `string-edge` and
`route-lint`, a thin developer CLI over that library: a contributor or
`make ci` runs them, and no FSL frontend (`command`, the driver's `quire`
binary) exposes them as a verb, so FR-285's frontend exit function governs
none of their exits.

- The gates SHALL be invoked as `cargo run --package xtask -- refinement
  versioning <corpus>` and `cargo run --package xtask -- refinement
  layering <corpus>`, and through the make targets `refinement-versioning`
  and `refinement-layering`, each over its real corpus, both listed in
  `make ci`. The versioning gate's real corpus is generated at run time
  from the model file (FR-340 "Where it
  runs"); nothing is committed with it.
- The gate process SHALL write the report to stdout and exit with the
  verdict's code from the table below, and with no other code.
- The `refinement-versioning` make target SHALL fail exactly when its CLI
  exits with a code other than 0 over the corpus it generated. The
  `refinement-layering` target SHALL apply FR-345-AC-9's expected-exit rule: its CLI exits 21 for the expected
  unresolved report, and the target succeeds only for that exit code and
  report; it fails for any other code or report.

## Behavior

- The report SHALL list every result in groups, in this order: a
  corpus-level tool-failure result (FR-340, FR-345), pair-level
  tool-failure results (FR-340), entry-level tool-failure results (FR-345),
  missing-item tool-failure results (FR-345), case results, layer results
  (FR-345), edge results (FR-345).
- Within a group the report SHALL order results by name, comparing the name
  members in this order, each as the bytes of its UTF-8 encoding:
  - a case: its two `RawSourceRef`s, each by its two labels in FR-001
    order, then its selection (versioning) or its edge's parent and child
    layer identities (layering);
  - a pair-level tool failure: its `pair.json` path relative to the corpus;
  - an entry-level tool failure: its `entry.json` path relative to the
    corpus;
  - a missing-item tool failure: the layer identity, or the edge's parent
    then child layer identity, then the missing kind (`case`,
    `distinguishing`, `witness`);
  - a layer: its layer identity;
  - an edge: its parent layer identity, then its child layer identity.
- The gate SHALL write byte-equal reports for two runs over one corpus.
- If either side's class of a case is `incomplete`, then the report SHALL
  name, in that case's entry, the limit reached, its value and the case member that raises
  it (`limits`, `observation_limits`, `model_limits` or `accounting`).
- The verdict SHALL be the highest-severity result present under FSpec
  FR-301's order, and the exit code FSpec FR-301's code for it:

| Results present | Verdict | Exit |
| --- | --- | --- |
| any `tool failure` | tool failure | 30 |
| any `unresolved (unsupported)` | unsupported | 21 |
| any `unresolved (incomplete)` | incomplete | 22 |
| any `regression` | violation | 10 |
| otherwise | success | 0 |

- The report SHALL list every `regression` whatever the verdict, so an
  unsupported, incomplete or tool-failure result never hides a regression.
- The report SHALL keep `holds` and `not applicable` as distinct results.
- The report SHALL never list an unresolved result as `holds`.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-344-AC-1 | For result sets containing, respectively, only `holds`; `holds` and a `regression`; a `regression` and an `unresolved (incomplete)`; that plus an `unresolved (unsupported)`; and that plus a `tool failure`, the verdicts are success, violation, incomplete, unsupported and tool failure, with exits 0, 10, 22, 21 and 30. | Test (TC-866) |
| FR-344-AC-2 | In the result set whose verdict is unsupported and which holds one `regression`, the report lists that `regression` with its name, both classes and the superseding codes. | Test (TC-866) |
| FR-344-AC-3 | A corpus of three pairs, created on disk in an order other than their names' order, yields a report ordered by case name; two runs give byte-equal reports. | Test (TC-866) |
| FR-344-AC-4 | A case whose superseding run reaches an owner-specific finite discrete search bound names, in its entry, the common `search-limit` stop cause, setting, bound and needed count, and the case member that supplies the bound. | Test (TC-865) |
| FR-344-AC-5 | The seeded-regression test corpus of TC-864 reports verdict violation, exit 10, and exactly one `regression`, naming the seeded case. | Test (TC-864) |
| FR-344-AC-6 | A layering result set holding one case, the six layer results and the six edge results, built in an order other than the report's, is reported as the case, then the layers by identity bytes, then the edges by parent then child identity bytes; a set adding two entry-level and two missing-item tool failures, built out of order, reports them before the case, entry-level first, each group by its name bytes. | Test (TC-866) |
| FR-344-AC-7 | A gate run over a corpus whose verdict is violation exits 10 from `cargo run --package xtask -- refinement …` and fails its make target, and a success run exits 0 and passes it. | Test (TC-866) |
| FR-344-AC-8 | Every report, whatever its verdict, ends with the member `"scope": "listed-cases"` after `exit` and contains no `proved`. | Test (TC-866) |

## Dependencies

- FR-343 and FR-345 (case, layer and edge results), FR-340 (pair-level
  results).
- FSpec FR-301 (exit codes and severity order).

## References

- ADR-017 §2 RF-4 (amended 2026-10-01: the reached limit of an incomplete
  case), RF-5.
- Specification tickets QSL-386, QSL-387; implementation tickets QSL-40,
  QSL-39.
