---
id: FR-353
title: "Settle the complete-V1 qualification verdict"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-035
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-351
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-352
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-255
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-311
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-567
    type: references
---
# FR-353: Settle the complete-V1 qualification verdict

## Description

When the `qualify` repository gate finishes a conformance run, the gate SHALL
report FSL qualified for the run's scope if and only if every capability in
that scope is `passed` (FR-351), the scope is nonempty, no Required gap prevents
that scope from qualifying, and the `lifecycle-matrix` and `parity` parts
FR-567 adds pass. A default-scope complete-V1 claim additionally requires
metadata-complete full-inventory assessment under FR-352.

The label `complete-v1: qualified` denotes a `qualified` verdict over the
default scope defined by
[FR-350](FR-350-run-the-conformance-corpus-against-fsl.md). A caller-selected
scope is reported as `qualified` without that label. Its passing result does
not remove full-inventory gaps or establish inventory qualification for
consumers outside its resolved scope.

## Inputs

The capability outcomes of FR-351, resolved scope, pinned standard metadata and
the FR-352 full-inventory and Required-gap assessments.

The selected operations' production host, when their FR-350 mapping requires
one. Host requirements follow the selected input modes, not the mere
availability or absence of an optional host argument.

## Outputs

A verdict in the FR-352 report: `qualified` or `not-qualified`, with the
scope it covers, and the gate's exit status.

## Behavior

### Invocation

The official `qualify` frontend is the Driver-hosted complete assembly of
[FR-567](FR-567-qualify-fsl-on-the-final-path-the-driver-calls.md). The FSL
library and legacy xtask repository entry remain available:

```text
cargo run --package xtask -- qualify --corpus <dir> [--capability <id>]... [--limit <setting>=<value>]... [--text]
make qualify CORPUS=<dir>
```

`--corpus` names the FSpec conformance corpus, read in place (FR-350).
Each `--capability` adds one capability id to a caller-selected scope;
with none, the scope is the default scope. Each `--limit` raises or lowers
one FR-255 setting. `--text` writes the FR-352 report as text instead of
JSON.

Before any vector executes, the gate SHALL validate all arguments, resolve
the complete `--limit` operand list through the
[FR-255 settings operation](FR-255-name-the-setting-that-raises-a-reached-limit.md),
validate the corpus contract and resolve the selected capability ids.
An unknown setting, a non-integer or negative bound, or a repeated setting
is a usage refusal naming the offending operand. Omitted settings retain
FR-255's defaults. A missing file named by an otherwise valid vector is
the per-vector `tool-failure` of FR-350, not a corpus preflight refusal.

If the resolved scope contains zero capabilities, then the gate SHALL
refuse before executing any vector, naming `empty-scope` as the cause and
the resolved qualification scope as the locus. This includes a valid
corpus whose capabilities all name only non-FSL consumers or profiles
absent from FSL's definition catalog. The refusal emits no verdict,
coverage report or coverage percentage, and exits 2 in both JSON and text
modes. This check concerns the capability count, not the vector count:
one selected capability with no applicable vectors settles `uncovered`
and yields `not-qualified`, coverage zero and exit 1.

If a selected operation's FR-350 mapping requires a production host and that
host is absent, then the gate SHALL return a typed qualification preflight
refusal identifying that required host before any corpus vector, matrix case
or parity preparation executes. This includes native analysis and the
specialized Runtime modes; it does not make the host mandatory for legacy
operations whose mapping requires none. This refusal belongs to the existing
qualification error/cause/locus contract, not a product outcome wire or a new
diagnostic catalog. It emits no verdict, coverage report or percentage and
exits 2 in both JSON and text modes.

### Exit contract

For a default-scope run, a full-inventory metadata gap SHALL make the `corpus`
part failed and the run `not-qualified`, exit 1, even if every executed vector
matched and capability coverage is 100 percent. The report SHALL name each
metadata failure as `inventory/<capability-id>/<reason>`. This does not add a
fourth qualification part, expand scope or execute an ID without applicability.

A successful explicitly selected scope MAY report `qualified` and exit 0 while
the same report's full-inventory assessment is incomplete. It SHALL retain
those gaps and omit the `complete-v1: qualified` label. An in-scope Required gap
still prevents that scope from qualifying. A metadata-complete status alone
does not qualify other consumer scopes.

If policy preflight lacks an operation-owner classifier, cannot classify the
expected carrier, or classifies it as not wholly unsupported, then the runner
SHALL return a typed qualification preflight refusal at the exact binding
identity. The causes are `missing-owner-classifier`,
`unclassified-expected-outcome` and `non-unsupported-policy-target`
respectively. A structural policy defect uses `invalid-policy-binding` with
its standard-owned cause. The refusal SHALL carry FR-352's diagnostic
assessment, give no qualification verdict or coverage, execute no vector,
matrix case or parity preparation, and exit 2. It invents no native diagnostic
code. Schema-invalid applicability has the same no-execution and assessment
contract while retaining its schema instance path.

Under `fsl-qualification`'s existing `test-support` feature, fixture library calls MAY supply
finite inventory and raw policy-binding slices using the pinned standard's
existing `InventoryCapability` and `ConformancePolicyBinding` types. The
`QualifyInputs` fixture fields are `inventory` and `policy_bindings`, each an
optional borrowed slice of its corresponding standard-owned type. Omitted
fields use the actual published constants. This
replaces fixture metadata inputs only: the same owner classification, staged
preflight, full-oracle and Required-gap rules apply. A test cannot supply a
preflighted permission in place of those checks. Normal production calls and
every CLI invocation SHALL use the actual pinned published metadata constants;
the CLI offers no metadata replacement, policy skip or oracle replacement.
Tests that do not assert default/full-inventory completeness should select
their declared fixture scope explicitly.

| Exit | Meaning |
| --- | --- |
| 0 | `qualified` for the run's nonempty scope: every in-scope capability is `passed`, no Required gap prevents that scope from qualifying, all FR-567 parts pass, and a default-scope claim has metadata-complete full-inventory assessment |
| 1 | `not-qualified`: an in-scope capability or Required gap fails qualification, an FR-567 part fails, or default-scope full-inventory metadata is incomplete |
| 2 | refused before any vector executes: no verdict |

- If the scope is nonempty, every in-scope capability is `passed`, no Required
  gap prevents qualification, all FR-567 parts pass and, for default scope,
  full-inventory metadata is complete, then the gate SHALL report `qualified`
  and exit 0.
- If any in-scope capability is not `passed` or any FR-567 qualification
  part fails, then the gate SHALL report `not-qualified`, naming every
  such capability with its outcome and each part failure as FR-567
  specifies, and exit 1, including when all corpus capabilities pass.
- If the corpus location cannot be read, if FSpec FR-336 refuses the corpus,
  if a `--capability` id is absent from the corpus capability inventory
  (FR-351), or if an argument is malformed, then the gate SHALL report the
  FSL preflight refusal, give no verdict and exit 2. For a schema violation,
  the report SHALL include the validator's instance path (for example,
  `/contract_version` for an unsupported corpus version); a strict-JSON or
  canonical-JSON refusal SHALL identify the corresponding parse or encoding
  defect.
- A verdict for a caller-selected scope SHALL name that scope; the
  `complete-v1: qualified` label is reserved for a `qualified` verdict over
  the default scope.
- A non-passing capability outside the scope SHALL change no verdict.
- A completed run containing only `tool-failure` vector outcomes SHALL
  still report `not-qualified` and exit 1. Exit 2 does not replace a
  completed run's verdict because the per-vector failure was an I/O error,
  panic or internal fault.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-353-AC-1 | A metadata-complete fixture corpus whose in-scope vectors all pass without a Required gap, run over the default scope with all FR-567 qualification parts passing, reports `complete-v1: qualified` and exits 0. With the same passing corpus, a lifecycle-matrix mismatch or parity finding instead reports `not-qualified`, names the part failure as FR-567 specifies and exits 1. | Test |
| FR-353-AC-2 | The same corpus with one vector's expected cause changed reports `not-qualified`, naming that vector's capability as `failed`, and exits 1; the same corpus with one capability's vectors removed reports `not-qualified`, naming it `uncovered`. Separate one-capability runs settling `unsupported`, `incomplete` and `tool-failure` each report `not-qualified` and exit 1; a missing vector input is the latter case, while a missing corpus is AC-4's exit 2. | Test |
| FR-353-AC-3 | A run scoped to the capabilities that pass, over the corpus of AC-2 with all FR-567 qualification parts passing, reports `qualified` for that named scope, does not report `complete-v1: qualified`, and exits 0. | Test |
| FR-353-AC-4 | A run over a corpus location that does not exist reports the I/O refusal, gives no verdict and exits 2. A corpus rejected by FSpec FR-336 is refused before vector execution; for a schema violation, the FSL diagnostic includes the validator instance path (for example, `/contract_version` for an unsupported corpus version), gives no verdict and exits 2. A run with `--capability CAP-Z` that the corpus does not declare refuses naming `CAP-Z`. Runs with `--limit s9.nodes=1`, `--limit s3.nodes=ten`, `--limit s3.nodes=-1`, or two `--limit s3.nodes=5` operands each refuse naming the offending operand. No vector executes and no verdict is emitted in any of them. | Test |
| FR-353-AC-5 | Valid corpora containing only monitor capabilities, only language capabilities with profiles absent from FSL's catalog, and a mix of those two kinds each resolve to an empty default scope: the gate refuses with cause `empty-scope` and locus the resolved scope, executes no vector, emits no verdict or coverage report, and exits 2 in JSON and text modes. Explicitly selecting one listed monitor-only capability from the same corpus instead reports that capability `uncovered`, coverage zero, `not-qualified` and exit 1. | Test |
| FR-353-AC-6 | A valid selected run requiring a production host under its FR-350 operation mapping, including native analysis or a specialized Runtime mode, returns the typed qualification preflight refusal identifying that absent host when none is supplied. In JSON and text modes it executes no vector, matrix case or parity preparation, emits no verdict or coverage report and exits 2. A valid legacy run whose selected operations require no such host does not refuse merely because the optional host is absent. | Test |
| FR-353-AC-7 | With passing declared capability A and authoritative inventory ID B missing its primary row, default execution runs only A, retains 100 percent scoped coverage, reports the B missing-primary gap and corpus failure inventory/B/missing-primary, and exits 1 without a qualified label. Explicitly selecting A runs the same vectors, may exit 0 when all parts pass, omits the complete-v1 label and retains the same full-inventory gap. A valid monitor-only or out-of-profile row is not a metadata defect and does not expand default scope. | Test |
| FR-353-AC-8 | A bound expected outcome without its owner callback, with unknown classification, or with ordinary/mixed non-whole-unsupported classification refuses at that binding before any vector, matrix case or backend preparation; its typed cause and diagnostic assessment remain visible, with no verdict or coverage and exit 2. Schema-invalid applicability likewise refuses exit 2 while naming that inventory ID's applicability gap and validator path. Known expected unserved items survive another category's unknown classification as assessment facts, not claimed execution. | Test |
| FR-353-AC-9 | In a metadata-complete fixture scope whose raw vector oracles match, a Required item gap or required-exception still yields not-qualified and exit 1. Intentional-negative policy cannot erase a mixed or known item gap. Under test-support, finite metadata slices use the standard's shared types and all the same checks; the normal build and CLI expose no metadata replacement or skip. All three FR-567 parts remain coupled after successful preflight. | Test |

## Dependencies

- [FR-351](FR-351-settle-each-capability-from-its-executed-vectors.md),
  [FR-352](FR-352-report-capability-coverage.md).
- FSpec FR-311 (a gap prevents only its containing scope from claiming
  complete success, FR-311-AC-2).
- FSpec FR-336 (the corpus contract validated during the qualification
  preflight, including its schema and corpus-level validation criteria).
