---
id: FR-291
title: "Settle plugin-run failures as typed terminal records per item"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-030
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/ADR-029
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-014
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-290
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-285
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-276
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-286
    type: references
  - target: "ix://agent-ix/filament-specification/FR-305"
    type: depends_on
  - target: "ix://agent-ix/filament-specification/FR-331"
    type: depends_on
  - target: "ix://agent-ix/filament-specification/FR-462"
    type: depends_on
---
# FR-291: Settle plugin-run failures as typed terminal records per item

## Description

FSpec FR-462 owns a plugin run: its lifecycle (start at the path the caller
names, `hello`, registration, request and result exchanges, `shutdown`,
exit), its budgets, its cancel and grace period, and the settlement of every
failure event. FSpec FR-305 owns the plugin forms and the run budgets. The
driver's plugin host implements them (ADR-029 PL-2, PL-3, PL-6, PL-7).

FSL's part is the terminal record each FR-462 settlement becomes, and its
category:

| FR-462 settlement | FSL terminal record | O-16 category | Exit (FR-285) |
| --- | --- | --- | --- |
| `failed` with cause `tool-failure{defect}`, one of the fourteen `defect` values of FR-462's failure table | `failed`, with the typed `ToolFailure` cause whose variant is that `defect`, and for a frame-length or total-byte limit the limit and the byte count that crossed it | internal failure | 30 |
| `incomplete` with cause `timed-out` | `incomplete`, cause `TimedOut` (ADR-014 B-5) | incomplete | 22 |
| `incomplete` with cause cancelled | `incomplete`, cause cancelled (FR-276) | incomplete | 22 |

`ToolFailure` has exactly one variant per row of FSpec FR-462's failure
table. Only the two byte-limit variants carry a payload:

| `ToolFailure` | FR-462 `defect` |
| --- | --- |
| `Crash` | `crash` |
| `NonzeroExit` | `nonzero-exit` |
| `MalformedFrame` | `malformed-frame` |
| `NoncanonicalFrame` | `noncanonical-frame` |
| `FrameLength { limit: u64, value: u64 }` | `frame-length`, with `limit` and `value` |
| `TotalBytes { limit: u64, value: u64 }` | `total-bytes`, with `limit` and `value` |
| `UnknownProtocol` | `unknown-protocol` |
| `UnknownFrameKind` | `unknown-frame-kind` |
| `EnvelopeMember` | `envelope-member` |
| `UnknownRequestId` | `unknown-request-id` |
| `MalformedBody` | `malformed-body` |
| `UnroutedItem` | `unrouted-item` |
| `UnadvertisedKind` | `unadvertised-kind` |
| `MissingTerminalRecord` | `missing-terminal-record` |

A `failed` record with a `ToolFailure` cause serializes as FSpec FR-331's
cause `tool-failure{defect}`, `defect` the row's spelling. `FrameLength` and
`TotalBytes` also write FSpec FR-462's `limit`, the caller's configured
maximum in bytes, and `value`, the byte count that crossed it (the frame's
length, or the run's running total); no other variant writes either.

## Inputs

The driver's settlement of each item routed to a plugin, as FSpec FR-462
states it.

## Outputs

One FSL terminal record per item routed to the plugin, in the outcome that
also holds the records of items routed to other providers.

## Behavior

- FSL shall represent each FR-462 tool-failure settlement as a `failed`
  terminal record whose typed `ToolFailure` cause is the variant of its
  `defect`.
- FSL shall serialize a `ToolFailure` cause as FR-331's
  `tool-failure{defect}` with the `defect` spelling of its variant, with
  `limit` and `value` for `FrameLength` and `TotalBytes`, and with no other
  member.
- A `failed` record with a `ToolFailure` cause shall have the O-16 category
  internal failure.
- An `incomplete` record with cause `TimedOut` or cancelled shall have the
  O-16 category incomplete.
- When an outcome holds a plugin item's `failed` or `incomplete` record
  beside other providers' records, FSL shall leave each other record
  unchanged.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-291-AC-1 | For each of the fourteen `ToolFailure` variants, a `failed` record built with it serializes (FR-286) with category internal failure and the cause `{"kind": "tool-failure", "defect": D}`, FR-331's `tool-failure{defect}` in the outcome document's spelling (FR-286), `D` the variant's FR-462 `defect`, and FR-285 maps it to exit 30. `FrameLength { limit: 1048576, value: 1048577 }` serializes with `"limit": 1048576, "value": 1048577` and `TotalBytes { limit: 4194304, value: 4194305 }` with `"limit": 4194304, "value": 4194305`; every other variant's cause has no member beside `kind` and `defect`. Reading each serialized record back gives the variant, with its payload, it was built with. | Test (TC-775) |
| FR-291-AC-2 | An `incomplete` record with cause `TimedOut` and one with cause cancelled each serialize with category incomplete, and FR-285 maps each to exit 22. | Test (TC-775) |
| FR-291-AC-3 | An outcome of two items, one a plugin item's `failed` record and one a compile-time provider's `proved` record, holds the second record with bytes equal to that record in a one-item outcome, and FR-285 maps the outcome to exit 30. | Test (TC-775) |
| FR-291-AC-4 | A failed tool run settles as the provider limit it hit only when the failure is evidence of that limit. `max_memory_bytes` accepts `Crash` or `NonzeroExit`, `max_cpu_ms` accepts `Crash`, `max_frame_bytes` accepts `FrameLength`, and `max_total_bytes` accepts `TotalBytes`; any other failure for a limit is refused as `limit-cause-mismatch`. A process failure accepts only `Crash` or `NonzeroExit` and refuses any other as `process-cause-mismatch`. | Test (TC-775) |

## Dependencies

- ADR-029 PL-2, PL-3, PL-6, PL-7: transport, budgets, lifecycle and failures.
- ADR-014 B-5: `TimedOut`.
- [FR-276](FR-276-cancel-a-lifecycle-operation.md): cancellation.
- [FR-285](FR-285-map-every-outcome-category-to-one-exit-code.md): exit codes.
- [FR-290](FR-290-settle-plugin-results-as-typed-terminal-records.md): plugin results.
- FSpec FR-462: the plugin run, its failure events and their settlements;
  FSpec FR-305: the plugin forms and run budgets; FSpec FR-331: `failed`
  and `incomplete`.

## Overlap

The driver repository specifies and tests `filament-plugin-host` against FSpec
FR-462 and FR-305: starting the plugin at the named path, stderr capture up
to the caller's byte limit, deadline and kill, `cancel` and the grace
period, and the detection of each failure event.

## References

- QSL-393 (V1-A06a): the plugin wire.
- QSL-390 (ARCH-50).
- FSpec FR-305, FR-462 (STD-141): the FSpec half.
