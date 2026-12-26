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
standalone expression or clause check; NFR-011-AC-4 and
NFR-011-AC-5 also cover reading a checked package and its identities back.
Syntax nodes bound typed expression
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

## Measurement and Evaluation

| Metric | Target | Threshold | Method |
| --- | --- | --- | --- |
| Checking syntax nodes | Bound syntax nodes checked in one package | 100000 nodes | One checked package |
| S3 checker visits | Bound discrete checker visits | 16777216 visits | One check operation |
| Declaration preimage bytes | Bound each declaration preimage before construction | 16777216 bytes | One declaration |
| Rational bits | Bound each exact numeric value | 65536 bits | One exact numeric value |
| Decimal literal scale | Bound each decimal literal scale | 65535 scale units | One literal |
| Total decimal literal scale | Bound aggregate decimal literal scale | 1048576 scale units | One checked package |
| Checker workspace bytes | Bound retained and temporary checker workspace | `TBD(measurement)` finite byte bound | One check operation |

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

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| NFR-011-AC-1 | Checking and lowering find each of the following through an index built once, not by a scan per item, so the items read grow linearly with the number of controls and declarations: a protocol's attempt, await, channel, check, choice case, compensation, fence, parallel, relationship, repeat and role forms, by declaration or name; the record binder a declaration introduces; the anchor an effect or event owns; the controls that decide whether a commit dominates an effect; the region a scope-lifetime role covers; and an operation clause, by its operation, kind and position. | Test |
| NFR-011-AC-2 | A recursion group member's debug text does not grow with the number of the group's members. | Test |
| NFR-011-AC-3 | The debug text of the occurrences of a chain of nested nodes, each differing from the next only in its nested operand, orders them in node-key order in a number of steps that grows in proportion to the chain's length, up to a logarithmic factor. | Test |
| NFR-011-AC-4 | Rebuilding an effective declaration identity from its whole owner chain, read from text, a package or a held identity, allocates bytes in proportion to the chain's length. | Test |
| NFR-011-AC-5 | Projecting a function from a checked package finds a body row, or a graph node, by its identity through an order built once; reads a table directly for an identity that nests no other; gives each nested `let` one slot; and shares the binders of nested scopes. Growth is in proportion, up to a logarithmic factor, for the comparisons that order the rows and find each one, the steps to project a body that opens no nested binder, the entries copied to fill one of its lists, and the bytes that nested scopes hold together. | Test |

## Verification

Documented examples SHALL cover exact-fit and one-byte, one-node and one-bit
short limits for the resource kinds they exercise. They SHALL show that a
denial occurs before the corresponding allocation or arithmetic growth, and
that a deadline stop remains a stop rather than a verdict. Performance
characterization may report measurements, but no shared work-unit schedule
or charge sequence is an acceptance condition.
