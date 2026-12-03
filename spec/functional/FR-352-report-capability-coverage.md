---
id: FR-352
title: "Report capability coverage for a conformance run"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-035
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-351
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-311
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-350
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-336
    type: references
---
# FR-352: Report capability coverage for a conformance run

## Description

When a conformance run completes, the runner SHALL write a report that
gives the capability coverage of the run, the outcome of each capability in
scope, and each non-passing vector with its expected and actual result.

Capability coverage is measured the way test coverage is: the share of
in-scope capabilities whose vectors all passed.

## Inputs

The capability outcomes of FR-351 and the vector outcomes of FR-350.

## Outputs

A report, written to standard output as JSON, or as text when the caller
asks for text. It holds:

- the FSL version that ran: the `filament-spec-language` package's
  `CARGO_PKG_VERSION` from the same build, including when Driver hosts the
  qualification assembly ([FR-567](FR-567-qualify-fsl-on-the-final-path-the-driver-calls.md));
- the scope;
- the count of capabilities with each outcome, and the coverage, which is
  the `passed` count divided by the in-scope count;
- each capability's outcome and its deciding vector ids, and, for each
  non-passing capability, every non-passing vector with its own outcome,
  expected result and actual result. A vector with a lower settlement
  precedence remains visible even when it did not decide the capability;
- each capability's `vector_counts`, grouped by the vector's authored
  FSpec FR-336 `class`.

### Vector counts

`vector_counts` SHALL contain the seven keys `positive`, `lower-boundary`,
`upper-boundary`, `just-outside`, `refusal`, `incomplete` and `metamorphic`,
including classes with zero selected vectors. A key names the authored vector
class, not its expected disposition or actual outcome. Each class entry SHALL
contain these nonnegative integer members:

| Member | Meaning |
| --- | --- |
| `selected` | Vectors of this class selected for execution by FR-350 in this capability and scope. |
| `executed` | Selected vectors settled `passed`, `failed` or `unsupported` by FR-350. |
| `unexecuted` | Selected vectors settled `incomplete` or `tool-failure` by FR-350. |
| `outcomes` | Counts for each FR-350 outcome, under the keys `passed`, `failed`, `unsupported`, `incomplete` and `tool-failure`, including zeros. |

`executed` and `unexecuted` describe qualification-vector settlement, not
whether the subject completed evaluation or proved a property. FR-350 assigns
an exact expected limit refusal `passed`; it therefore counts as executed even
though evaluating the refused operation did not complete. An unexpected limit
settles `incomplete` and counts as unexecuted. A file-read failure counts as
unexecuted, even if earlier inputs of that vector were read successfully.

For each class, `selected` SHALL equal the sum of `executed` and `unexecuted`
and the sum of its five outcome counts. Counts SHALL come from this run's
per-vector settlements, never from recorded corpus `results`. The text report
SHALL expose the same per-capability, per-class counts as JSON.

## Behavior

- The report SHALL list capabilities in ascending capability-id order and,
  inside each capability, vectors in ascending vector-id order.
- The report SHALL be equal across two runs over the same corpus with the
  same build, limits and scope.
- An `uncovered` capability SHALL count in the in-scope total and not in
  the `passed` count.
- Counts SHALL include only vectors that FR-350 selects for an in-scope
  capability and an FSL-applicable subject. An out-of-scope or inapplicable
  vector SHALL contribute no count. Repeating a capability selector SHALL
  count no vector twice.
- If a selected capability has no applicable vectors, then the runner SHALL
  report its `uncovered` outcome and zero counts for every class.
- Vector counts SHALL NOT expand the resolved scope, change FR-351 settlement
  precedence, alter the capability coverage denominator or turn an expected
  refusal into an unsupported result. They do not infer missing primary rows
  or a Required marker from an inventory outside the selected corpus.
- If the resolved scope is empty, then the runner SHALL emit only the
  [FR-353 preflight refusal](FR-353-settle-the-complete-v1-qualification-verdict.md)
  without a coverage report or percentage, in either output mode. The
  coverage division applies only to completed runs with a nonempty scope;
  an empty scope has neither zero-percent nor hundred-percent coverage.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-352-AC-1 | Over a fixture corpus with four in-scope capabilities, two `passed`, one `failed` and one `uncovered`, the report gives counts 2, 1, 0, 0, 0, 1 for `passed`, `failed`, `tool-failure`, `unsupported`, `incomplete` and `uncovered`, and coverage 50 per cent. When a valid corpus resolves to an empty default scope, both JSON and text modes emit the empty-scope refusal with no coverage report or percentage. | Test |
| FR-352-AC-2 | The `failed` capability's entry holds its failing vector's id with the expected and the actual result; the `passed` capabilities' entries hold no vector detail. Adding a `tool-failure`, `unsupported` and `incomplete` vector to the failed capability leaves it `failed` with the same deciding vector id, while the report retains all four non-passing vectors with their own outcomes and expected and actual results. | Test |
| FR-352-AC-3 | The JSON report of two runs over the fixture corpus is byte-equal, capabilities and vectors are in ascending id order, and the report names the FSL version that ran, including through the Driver-hosted assembly. That version satisfies FR-567-AC-5's same-build equality and scratch-version control. The text report holds the same counts and coverage. | Test |
| FR-352-AC-4 | A capability with three authored `positive` vectors settled `passed`, `failed` and `incomplete` reports that class as selected 3, executed 2, unexecuted 1 and outcome counts 1, 1, 0, 1, 0 for passed, failed, unsupported, incomplete and tool-failure. Three authored `refusal` vectors settled passed, unsupported and tool-failure report selected 3, executed 2, unexecuted 1 and counts 1, 0, 1, 0, 1. All five other class entries are present with zero counts. JSON and text expose these same values without changing the capability's failed outcome or coverage. | Test |
| FR-352-AC-5 | A selected capability without applicable vectors reports all seven class entries as zero and remains uncovered. An out-of-scope vector and a monitor-only vector contribute no count; repeating a selected capability id leaves its counts unchanged. A planted recorded passed result changes none of these counts. Empty-scope and other preflight refusals still emit no report or vector counts. | Test |
| FR-352-AC-6 | An authored `lower-boundary` vector whose exact expected zero-budget refusal matches is counted once as passed and executed in lower-boundary, not in refusal or unexecuted. The same runtime input expecting a value instead settles incomplete and counts once as unexecuted. An unreadable selected input settles tool-failure and counts once as unexecuted in its authored class. Each class satisfies selected = executed + unexecuted = the sum of its five outcome counts. | Test |

## Dependencies

- [FR-351](FR-351-settle-each-capability-from-its-executed-vectors.md)
  (capability outcomes).
- FSpec FR-311 (per-capability results and coverage report).
