---
id: FR-523
title: "Count temporal evidence stages on thirteen named counters and keep a stopped instance apart from a stopped declaration"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-033
    type: implements
  - target: ix://agent-ix/filament-spec-language/NFR-008
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-043
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-255
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-326
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-327
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-501
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-516
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-522
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-499
    type: references
---
# FR-523: Count temporal evidence stages on thirteen named counters and keep a stopped instance apart from a stopped declaration

## Description

The spine temporal evaluator SHALL report discrete usage for one temporal
evidence stage across thirteen named counters, each with an explicit stage-local
bound. When a bound would be exceeded, the evaluator stops with a typed
`Incomplete` that names the counter, setting, configured bound, required amount
and diagnostic location. Results from other calls keep their truth, basis and
support.

This is the spine successor of NFR-008-AC-1 to AC-5 and of FR-052-AC-11. FR-516
names the counters and exact usage; this requirement defines what each counter
counts, its setting and the stop scope. The mapping from NFR-008's seven
counters and the retired native temporal request limits is in "Counter mapping".

## Use case

A caller assesses three instances of one clause over a long recording, one call
each. A bound that is too small for the third call stops that stage with its
typed limit diagnostic, while the first two keep their verdicts and no call
reports a guess.

## Semantic authority and boundary

NFR-008 owns the reliability target (no truth after a stop; siblings keep
theirs). FR-255 owns setting names and defaults. FR-327 and FR-501 own the
temporal stage visit definition. This requirement owns the counters' definitions
and the stop scope. The entry that applies them is `evaluate_temporal_evidence` (FR-516).
One call assesses one instance, which activates once (FR-516), so the siblings of a
stopped call are the results of other calls, which are values and do not change.

## Inputs

The thirteen explicit bounds, set through the settings of FR-255
(`temporal_evidence.*`) or the library builder `TemporalEvidenceLimits`.

## Outputs

`usage`: the thirteen counters' discrete values for this stage (FR-516).

On a stop, an `Incomplete(LimitReached{limit, value, setting})` result (FR-516: `Ok`
with `activation = Unavailable` and `incomplete` set, never an error) with `limit`
the limit kind of FR-255, `value` the configured bound, `setting` the counter's
setting name, the required amount and diagnostic location, the assessed instance
(when the stop is at the instance), and no truth value.

## Behavior

### Counters

Each counter is cumulative over the stage, or a peak, as the table says. The
table fixes the unit counted; `evaluation_steps` uses FR-501-AC-12's visit
definition (one per operator node at its activation, one per `holds` atom at
each eligible position and one scan per position).

| Counter | Kind | What one unit is | Replaces |
| --- | --- | --- | --- |
| `formula_nodes` | peak | a distinct node of the clause's formula reachable from its root; a node shared by two parents counts once | `formula_nodes` |
| `positions` | cumulative | one position read by one temporal operator node at one activation, at an observed position, its false extension or a silent sample | `positions` |
| `valuations` | cumulative | one atomic `holds` lookup, including one that finds no valuation, and one window position read for a window aggregate atom (FR-516 "Window aggregate atoms"), including one that finds no sample or an `Excluded` one | `valuations` |
| `instances` | peak | one instance created from a delivery or an origin in this call, the greatest number created by the call (FR-524); a retained instance, a delivery with a false guard and an instance whose activation faulted are not created | NFR-008 `instances` |
| `captures` | cumulative | one capture record retained, across all instances | `captures` |
| `support` | peak | the greatest number of `(position, atom)` pairs an unsettled activation retains, and the number of pairs in a settled decision support | `support`; NFR-008 `retention` |
| `history_span` | peak | the greatest interval upper bound of the clause, in ticks (FR-326 horizon) | `history_span`; NFR-008 `horizon` |
| `evaluation_steps` | cumulative | one temporal node visit at its activation, one atom lookup, one scan of a candidate position, one delivery or origin resolution, one capture establishment and one evicted record consultation (FR-524); includes visits at silent samples | `evaluation_steps`; NFR-008 `visits` |
| `lineage` | peak | the length of the result's chain of predecessors (FR-526) | `lineage` |
| `visited` | cumulative | one unit of the usage of `formula_nodes`, `positions`, `valuations` and `captures`, and one evicted record consulted | `visited` |
| `request_bytes` | peak | one byte of the request's opaque byte members, in total (FR-516) | `input_bytes` |
| `result_bytes` | peak | one byte of the result's opaque byte members, in total | `output_bytes` |
| `member_bytes` | peak | one byte of the longest single opaque member | `string_bytes` |

- **Window aggregate visit.** An aggregate atom's lookup at a position counts as a
  `holds` lookup does (one `evaluation_steps` unit and one `valuations` unit), and
  each window position it then reads, oldest first, an `Excluded` one included and
  up to and including the first undefined one, counts as one `evaluation_steps`
  unit and one `valuations` unit
  (FSpec FR-414-AC-8's one unit per window position visited). `visited` counts those
  `valuations` units by its own definition and takes no further unit; `positions` and
  `formula_nodes` are unchanged by a window read, and a window position that is no
  request position is not visited. A silent sample holds no window position. The
  atom lookups count in addition to the window units of FSpec FR-414-AC-8: a
  clause that looks an aggregate atom up at four positions and reads windows of
  1, 2, 3 and 3 positions counts 4 + 9 = 13 `valuations` units.
- **Silent samples.** A silent sample is a fixed-sample watermark sample with no
  observation (FR-504). Each temporal node activation, atom lookup and candidate
  position scan at a silent sample contributes to the same stage-local counter
  as the corresponding visit at an observed position. A silent-sample `holds`
  lookup also contributes to `valuations` and `visited`. Materializing samples
  within a clause's reach is bounded by the applicable storage limit; materialized
  samples do not create artificial evaluator visits. Samples beyond the reach are
  neither materialized nor visited.
- Each counter SHALL increase only when its defined stage event occurs. A denied
  operation SHALL NOT produce a truth value or increase the denied counter.
- At the exact configured bound the stage completes. When the required amount
  would exceed the bound, the evaluator SHALL return typed `Incomplete` naming
  the counter, setting, configured bound, required amount and diagnostic
  location, without performing the denied operation.
- The evaluator SHALL use each bound as configured, including zero, and SHALL
  NOT clamp it (FR-255). After `Incomplete`, retrying the same inputs with
  sufficient bounds SHALL give the completed result.
- An `Incomplete` result SHALL carry the request's `ledger` and
  `progress_ledger` unchanged, for a counter, evicted-valuation, clause or
  lineage stop alike (FR-516).
- Counter meanings and values are local to the stage. Calls do not accumulate
  usage through a shared scalar resource.
- The evaluator SHALL walk the formula over an explicit heap stack (ADR-030 D-1),
  so that no limit bounds nesting depth and the thread's stack does not.

### Tick arithmetic

- Before it visits any position, the evaluator SHALL compute, for every
  activation anchor `t0`, the sum `t0 + Hf + m` of FR-501 with checked `u64`
  arithmetic.
- When a sum does not fit in `u64`, the evaluator SHALL return `Incomplete` naming
  `history_span` before it visits any position.
- The evaluator SHALL NOT wrap, saturate or narrow a tick sum.
- The tick domain is `u64`, which is the domain of FR-326's horizon and of
  FR-501's non-negative stamps.

### Stop scope

- The counters `formula_nodes` and `history_span` and the tick arithmetic are
  properties of the clause and its anchor. When one stops the call, the evaluator
  SHALL assess no instance and SHALL return the `Incomplete` result, not an error.
- When another counter reaches its ceiling while the evaluator assesses the
  instance, the evaluator SHALL stop that instance with the `Incomplete`.
- The `Incomplete` SHALL name the assessed instance.
- The evaluator SHALL NOT change the result of any other call.
- Temporal counters are stage-local. A call does not inherit or accumulate
  usage from another call.

### Counter mapping

- NFR-008's `positions`, `valuations`, `captures` and `visits` (`evaluation_steps`)
  keep their meaning. `retention` is `support`, and `horizon` is `history_span`.
- NFR-008's `depth` and the retired `formula_depth` have no counter: ADR-030 D-1
  and NFR-008 Scope state that formula nesting is not a limit.
- NFR-008's `instances` is the counter `instances`. The legacy native request fixed
  it at 1 because it carried one trigger; the ordered `deliveries` list of FR-516
  makes it a real ceiling.
- The retired `json_depth` has no counter (FR-516).

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-523-AC-1 | For each of the thirteen counters, the setting `temporal_evidence.<counter>` is accepted by FR-255's settings operation and sets that counter's ceiling and no other. | Test (TC-1318) |
| FR-523-AC-2 | The settings `temporal_evidence.formula_depth`, `temporal_evidence.depth`, the bare counter name and a value that is not a non-negative integer are each refused as unknown or non-numeric settings. | Test (TC-1318) |
| FR-523-AC-3 | Over **R**'s timestamped-event `on origin` clause `eventually[0,5] holds(p)` with one origin and three eligible positions (no silent sample), `usage` reports `formula_nodes` 2, `instances` 1, `positions` 3, `valuations` 3, `captures` 0, `evaluation_steps` 8 (one origin and seven temporal visits) and `visited` 8. | Test (TC-1318) |
| FR-523-AC-4 | Each of the thirteen counters, with its ceiling at exactly the usage the call measures, completes. | Test (TC-1318) |
| FR-523-AC-5 | Each of the thirteen counters, with its ceiling one below the usage the call measures, returns `Incomplete` naming that counter and its setting, with no truth. | Test (TC-1318) |
| FR-523-AC-6 | A formula that shares one subformula between two parents counts the shared node once in `formula_nodes`. | Test (TC-1318) |
| FR-523-AC-7 | A ceiling of zero is used as zero: a call with `positions` 0 returns `Incomplete` naming `positions` at the first scan. | Test (TC-1318) |
| FR-523-AC-8 | A ceiling raised above its default is used as given, and the setting is not clamped. | Test (TC-1318) |
| FR-523-AC-9 | A stop does not count the denied operation in the counter's usage, and its diagnostic names the denied operation's stage location. | Test (TC-1318) |
| FR-523-AC-11 | A retry of the AC-3 call after an AC-5 stop, with sufficient ceilings from the same inputs, returns the result of a call that never stopped, byte for byte. | Test (TC-1318) |
| FR-523-AC-12 | A clause whose `history_span` exceeds its ceiling stops the call before the instance is assessed, and the call returns an `Incomplete` result naming `history_span` with `activation = Unavailable` and no truth. | Test (TC-1318) |
| FR-523-AC-13 | A clause whose `formula_nodes` exceeds its ceiling stops the call before the instance is assessed, and the call returns an `Incomplete` result naming `formula_nodes` with `activation = Unavailable` and no truth. | Test (TC-1318) |
| FR-523-AC-14 | Two calls for instances `t1` and `t2` of **R**'s `on each` clause have independent stage-local counters: stopping the second call at a configured bound does not change the first call's result, truth, basis or support. | Test (TC-1318) |
| FR-523-AC-15 | When `evaluation_steps` is bound one below the required count, the call returns typed `Incomplete` naming `evaluation_steps`, its setting, bound, required amount and denied visit location. | Test (TC-1318) |
| FR-523-AC-16 | A stamp for which `t0 + Hf + m` exceeds `u64::MAX` returns `Incomplete` naming `history_span` before any position is visited, and a stamp whose sum is `u64::MAX` evaluates. | Test (TC-1318) |
| FR-523-AC-17 | A formula nested 100,000 deep evaluates with `formula_nodes` and `evaluation_steps` raised to fit it, on a thread with a 512 KiB stack. | Test (TC-1318) |
| FR-523-AC-18 | The `usage` of a call reports all thirteen counters, and two requests that differ only in one ceiling give distinct `result_identity` values (FR-522-AC-17). | Test (TC-1318) |
| FR-523-AC-19 | Repeating the first call of AC-14 with the same request and limits returns the same result. | Test (TC-1318) |
| FR-523-AC-20 | A call with a ledger holding `t1`, a redelivery of `t1`, one new healthy delivery and one new faulted delivery reports `instances` usage 1. | Test (TC-1318) |
| FR-523-AC-21 | Over **R**'s fixed-sample `on origin` clause `eventually[0,3] holds(p)` with one observed position at index 0 where `p` is false, watermark 3, `Complete { through: 3 }` and `Closed` scope (samples 1 to 3 are silent, within the reach, and the verdict is not settled before sample 3), `usage` reports `formula_nodes` 2, `positions` 4, `valuations` 4, `evaluation_steps` 10 (the origin, the `eventually` activation, and the scan and lookup at positions 0 to 3) and `visited` 10. Silent samples count as candidate positions and visits; sample materialization contributes no evaluator visit. | Test (TC-1318) |
| FR-523-AC-23 | For each stop of AC-5, AC-12, AC-13 and AC-16 after a call has created an instance, the result's `ledger` and `progress_ledger` equal the request's byte for byte. | Test (TC-1318) |
| FR-523-AC-22 | Every stop of AC-5, AC-12, AC-13 and AC-16 is an `Ok` result with `activation = Unavailable`, `incomplete` naming the counter and no truth, and none is an `Err`. | Test (TC-1318) |
| FR-523-AC-24 | Over **R**'s fixed-sample `on origin` clause `eventually[0,1] holds(p)` with one observed position at index 0 where `p` is false, watermark 3, `Complete { through: 3 }` and `Closed` scope, the reach (1) is less than the watermark span (3): `usage` reports `formula_nodes` 2, `positions` 2, `valuations` 2, `evaluation_steps` 6 and `visited` 6. The scan and lookup at silent position 1 count as visits; materialized samples beyond the reach contribute no evaluator visit. | Test (TC-1318) |

## Dependencies

- NFR-008-AC-1 to AC-5 and FR-052-AC-11 (the legacy criteria this requirement
  succeeds), FR-255 (setting names and defaults, extended with the thirteen rows of
  this requirement), FR-327 and FR-501 (the stage-local visit count), FR-522 (the identity
  that carries the ceilings).
- FR-516 carries the counter names and the entry. FR-524 (the activation counts)
  and FR-526 (`lineage`) use these counters and depend on this requirement; this
  requirement refers to them and does not depend on them.

## References

- Linear QSL-1502; the retired native temporal
  request limits (QSL-303).
