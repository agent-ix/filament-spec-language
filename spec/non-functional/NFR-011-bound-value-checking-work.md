---
id: NFR-011
title: "Bound value checking resources"
type: NFR
quality_attribute: performance_efficiency
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-062
    type: constrains
  - target: ix://agent-ix/filament-spec-language/FR-093
    type: constrains
  - target: ix://agent-ix/filament-spec-language/NFR-001
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-030
    type: depends_on
---
# NFR-011: Bound value checking resources

## Statement

Value checking and lowering SHALL be bounded by the applicable syntax-node,
preimage-byte, numeric-size, per-operation workspace and deadline limits.
Each limit is admitted before the corresponding growth or operation. A
reached caller limit returns the common stop record with its cause, setting,
bound, needed amount, location and available call-stack and route position
(FR-255, FR-277). A deadline stop is `stopped`, never a value verdict.

## Scope

One `PackageDeclarations::check` call under one `CheckingLimits`, and one
standalone expression or clause check. Syntax nodes bound typed expression
records; preimage bytes bound the encoded declaration being checked; rational
bits and decimal literal scales bound exact numeric inputs and intermediates.
Each operation also has its own workspace-byte ceiling. The finite default
deadline bounds total effort. No shared work meter, per-charge record or
charge-point contract is part of checking or lowering.

The caller may set each published bound independently above or below its
default. `s3.work_units` is the S3 checker's discrete visit count and is not
shared evaluator fuel. A completed checked graph records the effective
limits that governed it. Implementation ceilings do not change a domain
bound (NFR-001).

## Resource bounds

| Resource | Default | Owner |
| --- | ---: | --- |
| Checking syntax nodes | 100000 | One checked package |
| S3 checker visits | 16777216 | One check operation |
| Declaration preimage bytes | 16777216 | One declaration |
| Rational bits | 65536 | One exact numeric value |
| Decimal literal scale | 65535 | One literal |
| Total decimal literal scale | 1048576 | One checked package |
| Checker workspace bytes | `TBD(measurement)` | One check operation |

The 8 size-setting defaults marked `TBD(measurement)` in FR-255 remain finite
measurement placeholders until the measurement ticket publishes values.
The count and numeric defaults above are finite and independent of those
size settings.

## Admission and completion

The checker admits a declaration's preimage before constructing it, admits
typed-node growth before retaining each node, and bounds exact-number
intermediates by the rational-bit and decimal-scale limits. Lowering admits
its retained output and temporary workspace under their owning byte limits.
No operation may continue allocating after a denial. The completed result
contains the full checked value; a stopped result contains no partial
authoritative checked value.

All potentially deep walks use explicit heap frames and are bounded by the
live-frame limit (FR-277). The operation deadline bounds total effort across
those walks. Any fixed-point pass SHALL either demonstrate strict progress
over a finite state space or use an explicit iteration cap (QSL-4936 R7).

## Verification

Documented examples SHALL cover exact-fit and one-byte, one-node and one-bit
short limits for the resource kinds they exercise. They SHALL show that a
denial occurs before the corresponding allocation or arithmetic growth, and
that a deadline stop remains a stop rather than a verdict. Performance
characterization may report measurements, but no shared work-unit schedule
or charge sequence is an acceptance condition.
