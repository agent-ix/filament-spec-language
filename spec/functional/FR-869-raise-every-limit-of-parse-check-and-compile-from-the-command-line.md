---
id: FR-869
title: "Raise every limit of parse, check and compile from the command line"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-002
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/US-027
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-255
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-256
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-026
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-027
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-287
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-866
    type: references
  - target: ix://agent-ix/filament-specification/FR-720
    type: implements
  - target: ix://agent-ix/filament-specification/FR-461
    type: references
---
# FR-869: Raise every limit of parse, check and compile from the command line

## Description

Nesting depth is never a limit (FR-256, ADR-030): a deeper source needs only
larger node and token limits, and FR-255 names the setting that
raises each one. That holds at the command line only when the command that
reached the limit accepts the setting. `fsl parse`, `fsl check` and
`fsl compile` SHALL therefore accept `--limit <name>=<value>`, repeatable,
through FR-255's settings operation, for every setting of every stage the
command runs, and `fsl check` and `fsl compile` the intake byte ceilings, so
a limit any of them reports can be raised on that same command. `fsl run`
keeps its byte options (FR-287-AC-4) and accepts `--limit` for the observation
settings as FR-312 states.

### The settings each command accepts

| Command | `--limit` settings | Intake options |
| --- | --- | --- |
| `parse` | every caller-adjustable `s1.*` row of FR-255's setting table (`fsl_cst::SyntaxLimits`); `s1.work_units` is refused | none: the source is the one file, bounded by `s1.input_bytes` |
| `check` | every caller-adjustable setting `SpineLimits` carries except `emit.output_bytes`: `s1.*`, `intake.*`, `model.*`, `s3.*`, `environment.*`, `identity.input_bytes`, `dependency.*`, `i2.*` and `progress.covered_positions`; `s1.work_units` is refused | `--dependent-bytes` for its model and library files (FR-866) |
| `compile` | every caller-adjustable setting `SpineLimits` carries, `emit.output_bytes` included; `s1.work_units` is refused | `--request-bytes` and `--dependent-bytes`, with FR-026's defaults, as on `run` |

### Decision: a setting for a stage a command never runs is refused

A setting whose stage the command does not run, such as `evaluation.*`,
`admission.*`, `observation.*`, `prepare.*`, `temporal_evidence.*` or an
engine setting on `compile`, bounds nothing that command does. Accepting it
would tell the caller a limit was applied when none was, so the command
refuses it, naming the setting and the settings it accepts. Each such
setting is accepted on the command that runs its stage (`run`, `analyze`,
`monitor`, `prove`), so no limit is unreachable from the command line.
The parser's default S1 visit allowance remains internal; `parse`, `check` and
`compile` refuse any `--limit s1.work_units=<value>` operand naming
`s1.work_units` before reading a file.

### Decision: compile's intake ceilings become options

FR-027 gave `compile` fixed request and dependent-file ceilings.
A program whose models and libraries exceed them could then be compiled
only from the library. `compile` takes the same `--request-bytes` and
`--dependent-bytes` options as `run`, with the same defaults and no ceiling
of their own, and a refusal at either names the option that raises it.
The aggregate `dependent_bytes` ceiling and
[FR-002](FR-002-parse-native-units.md)'s per-source
`s1.input_bytes` ceiling remain independent: raising one does not raise the
other, and every parsed source must fit its S1 ceiling as well as the
dependent files fitting their aggregate ceiling.

### The library entry

FR-640's `RequestOverrides` SHALL gain
`limits: Option<&BTreeMap<Setting, u64>>`, the stage and observation settings
the caller names, each with its value, and the compile entry
SHALL take FR-026's `RunLimits` for its intake ceilings
(`CompileRequest::limits` and `CompileRequest::overrides`).
A compile that is given no limits runs at FR-255's defaults (FR-255-AC-6).
`check_outcome` takes the same two values (FR-866). `parse` takes the S1
limits as its `fsl_cst::SyntaxLimits` argument (FR-275).

## Inputs

`--limit <name>=<value>` operands, repeatable; `--request-bytes` and
`--dependent-bytes` on `compile`, `--dependent-bytes` on `check`.

## Outputs

The command's outcome under the configured limits.

## Behavior

- When `fsl parse`, `fsl check` or `fsl compile` is given `--limit`
  operands, the driver SHALL pass them to FR-255's settings operation and
  run the command's stages under the limits it returns.
- If an operand names a setting the command does not accept, then the
  driver SHALL refuse `invalid-request`, exit 20, naming the setting and
  listing the settings the command accepts, before any file is read.
- If an operand is malformed, names an unknown setting, has a value that is
  not a non-negative decimal integer or repeats a name, then the `fsl`
  command driver SHALL return FR-255 Behavior 6's usage refusal naming the
  operand, exit 20, before any file is read.
- When `fsl compile` is given `--request-bytes` or `--dependent-bytes`, the
  compile SHALL read the request and its dependent files under those
  ceilings, and a refusal at either SHALL name the limit, its value and the
  option that raises it.
- When no limit is configured, each command SHALL run at FR-255's and
  FR-026's defaults.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-869-AC-1 | A compile request whose request file is one byte over 1 MiB stops at intake and settles `incomplete` with `resource_exhausted` (FR-026 Outputs) naming `request_bytes`, its maximum and the option `--request-bytes`; through `compile` with `RunLimits::request_bytes` at the file's size it compiles. With `RequestOverrides::limits` carrying `s1.input_bytes` large enough for every parsed source, FR-027-AC-13's request one byte over `dependent_bytes` settles `incomplete` naming `--dependent-bytes` and compiles with `dependent_bytes` raised to fit. Keeping that raised aggregate ceiling but setting `s1.input_bytes` below one parsed source's size still stops at S1 naming `s1.input_bytes`; raising S1 to fit restores compilation. Both independently binding ceilings are retained. | Test (TC-2461) |
| FR-869-AC-2 | `compile` over a program holding a 6,000-deep parenthesis nest refuses `stage_limit_exceeded` naming `s1.nodes` under the default limits and compiles with `RequestOverrides::limits` carrying `s1.nodes` 1000000 and the `s1.tokens` limit it needs while the parser visit allowance remains at its internal default; `emit.output_bytes` set to one below the package's byte length refuses naming `emit.output_bytes`. | Test (TC-2461) |
| FR-869-AC-3 | `fsl parse a b deep.fsl --limit s1.nodes=1000000` over the 6,000-deep nest exits 0, and without `--limit` exits 22 naming `s1.nodes`; `fsl check deep.fsl --limit s1.nodes=1000000` exits 0; `fsl compile req.json --limit s1.nodes=1000000` over a request selecting it exits 0. | Driver test (TC-2462): the `fsl` binary parses the options, so the code ticket adds the test in the filament-driver repository. |
| FR-869-AC-4 | `fsl parse a b x.fsl --limit s3.nodes=5`, `fsl check x.fsl --limit evaluation.live_occurrences=5`, `fsl check x.fsl --limit emit.output_bytes=5`, `fsl compile req.json --limit admission.input_bytes=5` and each of parse/check/compile with `--limit s1.work_units=1` exit 20 `invalid-request` naming the setting and the command's accepted settings, before reading a file; `--limit s9.nodes=1`, `--limit s1.nodes=ten` and `--limit s1.nodes=5 --limit s1.nodes=6` each refuse with FR-255 Behavior 6's usage refusal naming the operand. | Driver test (TC-2462) |
| FR-869-AC-5 | `compile` over a source expression with exactly 1,000 nested Boolean `not` nodes emits a checked package when `s1.nodes` is set to the counted source nodes; with that setting one below the count, it returns the compile stage-limit refusal `stage_limit_exceeded` naming `s1.nodes`. The request's `request_bytes`, source aggregate `dependent_bytes` and emitted `emit.output_bytes` bounds remain independent (FR-869-AC-1/2). | Test (TC-3242) |
| FR-869-AC-6 | `compile` over the left-associated sum of exactly 10,000 integer terms emits a checked package when `s3.nodes` is set to the counted checked nodes; with `s3.nodes` one below that count, it returns `stage_limit_exceeded` naming `s3.nodes`. A bound one byte below the resulting package length returns the separate `emit.output_bytes` refusal and no partial package. | Test (TC-3242) |
| FR-869-AC-7 | Compilation of the TC-3242 fixture with exactly 1,000 real enum type declarations, each with two variants, admits `model.declaration_records=1000` and emits a checked package. The 1,000 type rows each add one model declaration record; nested variant cases do not increase the count, as FR-506 specifies. At bound 999 model intake returns a typed stage-limit stop naming `model.declaration_records`, bound 999 and needed count 1000. `s1.tokens`, `s1.nodes` and `emit.output_bytes` retain their separate stage-limit outcomes. | Test (TC-3242) |
| FR-869-AC-8 | Compilation of TC-3242's 1,000-edge inheritance chain admits `model.ancestor_steps=1000` and returns a checked package; at 999, model normalization returns a typed stage-limit stop naming `model.ancestor_steps`, bound 999 and needed count 1000. For the separate 1,000-edge operation-redefinition chain, `model.derivation_facts=1504502` completes normalization and linking as FR-083-AC-5 specifies, but compile returns `stage_limit_exceeded` when the caller explicitly sets `emit.output_bytes=16777216`, with actual output count 16777217. This route does not emit a checked package for this variant. At `model.derivation_facts=1504501`, model normalization returns a typed stage-limit stop, as FR-083-AC-5 states. | Test (TC-3242) |
| FR-869-AC-9 | Compilation of TC-3242's package declaring `Sequence<Integer>[0, 100000]` and carrying 100,000 ordered integer values returns `resource_exhausted`/`intake-limit-exceeded` before publishing declarations at its default `model.sequence_maximum=10000`, with `kind=node-count-exceeded`, `bound=10000`, `actual=100000` and `setting=model.sequence_maximum` (FR-506-AC-2/7; FR-255 Behavior 1). With `model.sequence_maximum=100000` and the S1, S3 and emit settings raised to fit the fixture, it emits the checked package. Each setting keeps its own counter and outcome. | Test (TC-3242) |
| FR-869-AC-10 | Compilation of the accepted 10,000-value ordered sequence visits at most 6 node-ID slots per value during operand-slot emission. Compilation of the accepted 12,000-value ordered sequence completes inverse read-index rewriting with at most 48 ID-slot visits, path inspections or structural-key lookups per value. The count includes source-map entries and node-held IDs. These are implementation-complexity observations, not caller-visible stage limits, and do not change independently counted S1, model, S3 or emit limits. | Test (TC-3242) |
| FR-869-AC-11 | Compilation of the accepted 12,000-value ordered sequence performs the emitter's structural-to-index rewrite and operand-slot-to-index restoration with at most 213 ID-slot visits, path inspections, structural-key lookups or operand-row lookups per value combined. The structural-to-index count includes source-map, refinement-step, and schedulability sidecar IDs; the operand-slot-to-index count includes every node-held ID. The test reports both subcomponent totals and the combined total, verifies that a repeated-replacement reference path exceeds 2,556,000 operations, and asserts byte-identical checked-package output between the reference and one-pass paths. This test-support count is not a caller-visible stage limit and does not change independently counted S1, model, S3 or emit limits. | Test |

## Dependencies

- [FR-255](FR-255-name-the-setting-that-raises-a-reached-limit.md): the
  setting names and the settings operation.
- [FR-256](FR-256-parse-source-at-any-nesting-depth.md): any nesting depth.
- [FR-026](FR-026-run-standalone-native-workflow.md) and
  [FR-027](FR-027-export-compiled-native-package.md): the intake ceilings.
- [FR-287](FR-287-reach-fsl-through-the-driver-cli.md): the driver's verbs.
- [FR-866](FR-866-check-a-unit-against-the-models-and-libraries-it-imports.md):
  `check`'s model and library files.
- FSpec FR-720: the CLI's half; FSpec FR-461: the naming rule. The wording
  of limit messages beyond the setting and option they name is FR-255's and
  FSpec FR-461's.
