---
id: FR-351
title: "Settle each capability from its executed vectors"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-035
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-350
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-311
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-336
    type: depends_on
---
# FR-351: Settle each capability from its executed vectors

## Description

When a conformance run completes, the runner SHALL settle one outcome for
each capability in scope from the outcomes of that capability's vectors
executed in the same run (FR-350).

## Inputs

- The per-vector outcomes of FR-350.
- The scope: the capability ids the caller selects, or, when the caller
  selects none, FSL's default scope of corpus capabilities applicable to a
  FSL consumer and a profile in FSL's definition catalog. FSpec FR-336 owns
  the capability inventory and applicability representation;
  [FR-350](FR-350-run-the-conformance-corpus-against-fsl.md) defines FSL's
  consumer selection.

## Outputs

One outcome for each capability in scope: `passed`, `failed`,
`tool-failure`, `unsupported`, `incomplete` or `uncovered`, holding the ids
of the vectors that decided it.

## Behavior

- If scope resolution selects no capabilities, then the runner SHALL
  return the empty-scope preflight refusal of
  [FR-353](FR-353-settle-the-complete-v1-qualification-verdict.md), without
  settling a capability. A nonempty scope with no applicable vectors
  still settles its selected capabilities as `uncovered`.
- If a capability in scope has no vector whose applicability names an FSL
  consumer type,
  then its outcome SHALL be `uncovered`.
- Otherwise its outcome SHALL be the first of these that holds:
  1. `failed`, when any of its vectors is `failed`;
  2. `tool-failure`, when any is `tool-failure`;
  3. `unsupported`, when any is `unsupported` or a Required coverage gap below remains;
  4. `incomplete`, when any is `incomplete`;
  5. `passed`, when every one is `passed`.
- A non-`passed` capability SHALL hold the ids of every vector with that
  outcome.
- Each capability outcome is computed from vectors executed in this run.
  The corpus's recorded `results` member (FSpec FR-336) is not an input to
  any outcome.
- A caller-selected scope SHALL be the set of the named capability ids:
  repeating an id cannot execute its vectors twice or count the capability
  twice. Selection does not grant a new consumer type to its vectors. An
  explicitly selected capability with no FSL-applicable vectors is
  `uncovered`, even when its monitor-only vectors have recorded passes.
- If the caller selects a capability id not declared by the FSpec FR-336
  corpus, then the runner SHALL refuse the run with
  `unknown_required_feature`/`unknown-feature`, naming the id, before it
  executes any vector.

### Required coverage gaps

For a capability identified as Required by the pinned standard, the runner
SHALL retain the qualification gaps determined under
[FSpec FR-336](ix://agent-ix/filament-specification/FR-336) and
[FR-350](FR-350-run-the-conformance-corpus-against-fsl.md), separately from an
exact per-vector oracle match. A matched unsupported oracle is not proof that
the Required product behavior is served. A required-exception remains a
ticketed gap. An intentional negative establishes only its adverse behavior;
it cannot by itself establish positive Required coverage.
If such permission is the only matched coverage and no non-adverse positive
vector establishes served product behavior, then the runner SHALL retain an
adverse-only gap. Relabeling the same unsupported oracle as a positive vector
does not establish that evidence.

Every known unserved native item SHALL remain a Required gap regardless of
root category, item order, null result or either policy arm. A mixed native
outcome receives no whole-vector exemption. Unknown actual classification is
a per-vector tool failure, retaining all known Required gaps. Unknown expected
classification for a policy-bound vector refuses preflight under FR-350;
assessment of known expected facts makes no claim that execution occurred.

The runner SHALL preserve failed and tool-failure precedence. A capability
with a Required gap that has neither of those outcomes SHALL settle unsupported,
holding its gapped vector IDs, even when their oracle settlements are passed.
It SHALL retain those oracle settlements for FR-352 class counts and retain
the corresponding full expected/actual vector details. Neither recorded
results nor a permission-bearing adverse test can replace missing execution
or positive product coverage.

The authoritative inventory's class SHALL NOT expand this requirement's
declared/profile scope. Missing primary rows or invalid applicability remain
visible in the independent full-inventory assessment of
[FR-352](FR-352-report-capability-coverage.md) and
[FSpec FR-311](ix://agent-ix/filament-specification/FR-311); neither is assumed out-of-scope
or assigned invented FSL applicability. Explicit selection of an ID absent
from the corpus retains the existing unknown-feature refusal.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-351-AC-1 | A capability whose three vectors are `passed` is `passed`. A capability with one `passed` and one `failed` vector is `failed`, holding the failed vector's id. A capability with one `unsupported` and one `incomplete` vector is `unsupported`. A capability with one `tool-failure` and one `failed` vector is `failed`. | Test |
| FR-351-AC-2 | A capability that FSpec FR-336 marks applicable to the `language` consumer and a catalog-held profile, with no vector, is `uncovered`. A capability applicable only to the `monitor` consumer, and a language capability applicable only to a profile absent from FSL's catalog, are outside the default scope and appear in no outcome. | Test |
| FR-351-AC-3 | A corpus that records `passed` for a vector FSL fails does not change the result: FSL settles that capability as `failed` from the vector executed in this run. | Test |
| FR-351-AC-4 | A run scoped to two capability ids settles exactly those two and executes no vector from another capability. Repeating one selected id gives the same vector executions and capability outcomes as naming it once. Explicitly selecting a monitor-only capability settles it `uncovered` without running its vectors. A run scoped to an id the corpus does not declare refuses `unknown_required_feature`/`unknown-feature` naming the id and executes no vector. | Test |
| FR-351-AC-5 | An exactly matched unsupported Required vector without applicable whole-vector permission remains a gap; a required-exception retains its ticket and gap. An intentional negative alone cannot qualify positive Required behavior; relabeling its unsupported oracle as positive does not remove the adverse-only gap. A known unsupported native item remains a gap with either arm, under a refusal root, or in a non-first position. Failed and tool-failure precedence remain unchanged; otherwise the gapped capability settles unsupported and names its gapped vectors, while class counts retain their oracle settlements. | Test |
| FR-351-AC-6 | Adding an authoritative inventory ID without a primary row adds a full-inventory metadata gap but changes neither resolved FSL scope nor vector executions. Declared monitor-only and out-of-catalog-profile rows retain AC-2/AC-4 behavior; explicit selection of an absent primary ID retains its existing preflight refusal. No Required class supplies missing consumer/profile applicability. | Test |
| FR-351-AC-7 | The profiles used to resolve default FSL qualification scope contain no identity in the `filament.value.accounting/` namespace. | Test |

## Dependencies

- [FR-350](FR-350-run-the-conformance-corpus-against-fsl.md) (per-vector
  outcomes).
- FSpec FR-311 (a missing, unsupported, failed or unexecuted vector is a
  gap) and FR-336 (the corpus capability inventory and applicability, including
  its `results` member).
