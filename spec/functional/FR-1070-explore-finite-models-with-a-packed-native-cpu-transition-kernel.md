---
id: FR-1070
org: agent-ix
title: "Explore admitted finite models with a packed native CPU transition kernel"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-101
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-120
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-126
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-390
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-255
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-018
    type: depends_on
---
# FR-1070: Explore admitted finite models with a packed native CPU transition kernel

## Description

This requirement specifies an optional EN-1 implementation for finite checked
state models. It adds no semantic rule to [FR-101](./FR-101-explore-finite-models-with-canonical-order-and-the-fspec-sampler.md),
[FR-120](./FR-120-simulate-a-checked-package-s-state-family.md), or
[ADR-018](../decisions/ADR-018-temporal-properties-over-every-behaviour.md).
The implementation compiles an explicitly admitted finite model shape into a
packed CPU transition kernel. The EN-1 router selects the existing reference
engine for requests outside the native profile; the native provider also
returns a typed refusal if it is invoked for an unsupported model.

## Inputs

FR-1070 extends FR-126's `ModelCheckRequest` for the native EN-1 provider
with request members for preparation and resident execution:

```rust
pub native_prepare_limits: NativePreparationLimits,
pub native_execution_limits: NativeExecutionLimitsV1,
```

The extensions are defined here; FR-126's base request remains unchanged.
Both members are read only after the EN-1 router selects the native provider.
They do not affect reference-engine requests or protocol subjects.

- A checked model subject and EN-1 request.
- The declared finite-layout support profile and caller limits.
- The request's `native_prepare_limits` value, with independent
  `compile_work_units` and `code_bytes` bounds. `compile_work_units` counts
  each checked model node visit made while deriving the finite layout and
  transition kernel; `code_bytes` counts bytes emitted for executable code
  and immutable generated tables, charging before each output chunk is
  retained. These are distinct from FR-294's entry-translation
  `PrepareLimits`. The fields are caller limits mapped by FR-255 to
  `model_check.native_prepare_work_units` and
  `model_check.native_prepare_code_bytes`; their independent defaults are
  16777216 visits and 67108864 bytes.
- The request cancellation handle for native-kernel preparation.
- The request's `native_execution_limits` value, which independently bounds
  resident candidate-tile rows and bytes, staged-output slots and bytes, merge
  workspace bytes, and outstanding parent/task descriptors. These limits are
  owned by the EN-1 consumer and are local to that route.
- An optional independent reference checker, disabled by default.
- A published admission profile enumerating supported constructs, value
  domains, and typed refusal cases.

## Outputs

- The same EN-1 values, errors, verdicts, findings, and canonical result order as FR-101
  for a request admitted by the native profile.
- The existing exact reference-engine result for a request outside that
  profile.
- A typed, source-located refusal if native preparation is invoked for a
  construct outside the qualified finite-layout profile.
- A typed pre-search limit or cancellation outcome with the common FR-286
  stop record when native-kernel preparation stops. Route-local preparation
  limits do not require the reference route to stop at the same point.

The preparation limit contract is owned by this requirement:

```rust
pub struct NativePreparationLimits {
    pub compile_work_units: u64,
    pub code_bytes: u64,
}

pub enum NativePreparationLimit {
    CompileWorkUnits,
    CodeBytes,
}

pub enum NativePreparationNeeded {
    Exact(u64),
    AtLeast(u64),
    Unrepresentable,
}

pub enum NativePreparationFailure {
    Limit {
        limit: NativePreparationLimit,
        bound: u64,
        needed: NativePreparationNeeded,
    },
    Cancelled(CancelCause),
}
```

The resident consumer limit fields are:

```rust
pub struct NativeExecutionLimitsV1 {
    pub candidate_tile_rows: u64,
    pub candidate_tile_bytes: u64,
    pub staged_output_slots: u64,
    pub staged_output_bytes: u64,
    pub merge_workspace_bytes: u64,
    pub parent_task_descriptors: u64,
}
```

The six fields independently bound the maximum simultaneously resident
resources named by their fields. `candidate_tile_bytes` includes pinned
immutable parent bytes, candidate rows, variable keys, diagnostic payloads,
and candidate records owned by candidate tiles. `staged_output_bytes` includes
staged successors, keys, findings, and diagnostics. `merge_workspace_bytes`
includes merge records, variable edge keys, and continuation state. Every
retained byte is accounted to exactly one live owner while
resident; parent bytes pinned by a suspended continuation remain charged until
that parent closes or its staged expansion is discarded. The descriptor limit
counts outstanding parent and task descriptors. Empty parents retire without
retaining one descriptor per parent.

These bounds SHALL be finite and independent of a parent's total fanout and
the breadth-first level width. The consumer SHALL NOT require all successors
of one parent or an entire level to be resident at once. Candidate preparation
and ordered admission SHALL progress without candidate spill files while
resident resources are sufficient; this does not replace FSL FR-126-AC-34's
caller-selected frontier and seen-set spill route. Bounded backpressure may
suspend a producer while the consumer drains or merges retained output;
suspension is not a semantic stop. FR-390 owns the canonical full-parent
barrier and observable edge prefix. This consumer contract does not add or
change a provider method or candidate enumerator.

After empty-parent and horizon checks establish the next required resource,
the consumer SHALL reserve every tile, merge, output, and descriptor resource
needed by the earliest unfinished canonical parent before later parents use
the remaining capacity. Later physical completion SHALL NOT occupy that
reservation or prevent canonical-head progress. Zero capacity SHALL NOT stop
a request that needs no resource; the first actual use that cannot fit within
its own bound SHALL stop before retention. A capacity stop uses FR-286's
common `StopRecord`; it cannot become a proof, refutation, fallback, or
permission to omit a suffix.

Capacity and cancellation arbitration follows this canonical order at the
consumer boundary:

1. Complete empty-parent and horizon handling, then poll cancellation at the
   existing FR-101 checkpoint. If no bounded resource is needed, no capacity
   stop is possible.
2. Before candidate evaluation, check only fixed resources required to start
   that work, in `NativeExecutionLimitsV1` field order:
  `candidate_tile_rows`, `candidate_tile_bytes`, `staged_output_slots`,
  `staged_output_bytes`, `merge_workspace_bytes`,
  `parent_task_descriptors`. Do not reserve output for a candidate until its
  result establishes that output is required.
3. Evaluate the candidate under the native route's local resource limits.
4. When a value establishes a retained size, check that size at the existing
   resource owner's point and before retention. When a candidate first
   requires staged output, check `staged_output_slots` before
   `staged_output_bytes`; this order also decides when both are insufficient.
   A value-dependent denial emits no post-state/finding, output slot, edge, or
   discovery.

The first selected stop is authoritative. Publishing it enters quiescing: no
new candidate evaluation may begin, and in-flight work may finish only
privately; it publishes no later finding, edge, or discovery. Physical
completion order cannot change the selected semantic result. A preparation
stop before the full parent expansion is validated
discards staged edges and parent-local findings while preserving any state
finding already settled at that parent's canonical state position. An
admission stop after preparation retains exactly the canonical edge prefix
already admitted and leaves the parent open. FR-390 defines the state-graph
observation boundaries for these two cases.

The default values for these six caller limits remain
`TBD(measurement; draft-only)` until pre-shipping calibration establishes
finite values and caller configuration. No draft default admits a route.

## Prepared plan isolation

A prepared plan SHALL bind the admitted package digest, subject identity,
ordered selected clause identities, semantic version, state-layout version,
source-map identity and requested capabilities. Preparation SHALL reject a
plan whose binding differs from the admitted request. A cached prepared value
SHALL revalidate the current request binding, limits and cancellation handle
before reuse. Cached values SHALL contain no request frontier, remaining
budget, origin accumulator, cancellation state or mutable settlement policy;
request-local scratch, frontier, cancellation and optional evidence state
remain isolated. A compiler's cache key SHALL include the complete binding,
and a plan's own fields cannot act as the trust root for that binding.

## Behavior

- When a checked model falls within the qualified finite-layout profile, the
  native transition kernel SHALL encode every admitted state injectively and
  emit successors in FR-101 canonical order.
- When the EN-1 router selects the native kernel, it SHALL apply a
  published admission profile that enumerates supported constructs, finite
  value domains and excluded constructs with their typed refusal causes.
- When the EN-1 router receives a safety or reachability request, it SHALL
  select the native kernel only if the complete model and requested capability
  fall within the published profile; otherwise it SHALL route the request to
  the current exact reference engine.
- When a request requires liveness, fairness, symmetry or product exploration,
  the EN-1 router SHALL route it to the current exact reference engine.
- While native-kernel preparation is active, the EN-1 router SHALL charge
  `compile_work_units` for every checked model node visit used to derive the
  finite layout and transition kernel, and SHALL charge `code_bytes` for the
  exact output bytes before retaining generated executable code or immutable
  tables. These bounds are supplied through `NativePreparationLimits`, are
  configured by `model_check.native_prepare_work_units` and
  `model_check.native_prepare_code_bytes`, and are independent of
  `prepare.compile_steps` and `prepare.code_bytes`.
- When native-kernel preparation reaches either configured bound, it SHALL
  return the typed `NativePreparationFailure::Limit` with the limit kind,
  configured bound and a `NativePreparationNeeded` value. EN-1 SHALL surface
  it as an incomplete result with FR-286's common stop record: `search-limit`
  for work units and `storage-limit` for generated bytes, with the matching
  setting name, bound and needed amount. Cancellation SHALL surface as the
  corresponding typed cancellation stop. In either case, search SHALL not
  start and the router SHALL not fall back to the reference engine.
- When a state value cannot be represented without loss, the native
  transition kernel SHALL stop with the existing typed resource outcome or
  refuse the model before search; it SHALL NOT truncate values or merge keys.
- When the model contains a construct outside the qualified profile, the
  native provider SHALL return a stable typed refusal naming that construct
  and its source locus before search begins if it is invoked.
- When the native engine completes an EN-1 request, it SHALL preserve FR-101's
  values, errors, verdicts, findings, canonical result order, value-size
  refusals and search-bound stops, and
  ADR-018's verdict-strength rules.
- Independent checking and evidence writing SHALL be opt-in and disabled by
  default. When enabled, they may check semantic results; they SHALL NOT
  require matching route-local charges, dispatch counts, poll positions, or
  time, cancellation, memory, or capacity stop points.
- If the native engine cannot preserve an exact FR-101 result, then the engine SHALL return a typed refusal or failure.
- The native explorer SHALL verify exact state equality before using a
  fingerprint match to suppress a state.
- When a request requires liveness, fairness, symmetry or product exploration,
  the EN-1 router SHALL dispatch it to its current exact implementation until
  that capability is separately admitted.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-1070-AC-1 | For every supported finite-layout fixture, packed state encoding is injective over the declared domain and native results preserve FR-101 values, errors, verdicts, findings, canonical result order and semantic search-bound stops. Native resident-capacity stops are route-local controls and need not match another route's capacity outcome. | Test |
| FR-1070-AC-2 | For each construct outside the native profile, the router selects the exact reference engine; direct native preparation returns a stable typed refusal with source locus and starts no search. | Test |
| FR-1070-AC-3 | Independent replay checking is opt-in and disabled by default. When explicitly enabled, native counterexample fixtures replay through the existing runtime and check semantic verdict and ordered trace; ordinary execution does not invoke the checker or write replay evidence. | Test, Inspection |
| FR-1070-AC-4 | Requests that require liveness, fairness, symmetry, or product exploration reach their current exact EN-1 implementations until that capability is separately admitted. | Inspection |
| FR-1070-AC-5 | The published admission profile lists each supported construct and finite value domain, and each excluded construct's typed refusal cause and source-locus rule. | Inspection |
| FR-1070-AC-6 | A native preparation whose checked-model node visits exceed `model_check.native_prepare_work_units` returns an incomplete result with a common stop record naming that setting and its configured bound. `needed` is `Exact(n)` when the full visit count is known, `AtLeast(n)` when only a visit lower bound is known, or `Unrepresentable` on checked counter overflow; each numeric value is a visit count. A request at the exact needed bound prepares successfully, and one below it stops before the denied visit. | Test |
| FR-1070-AC-7 | A native preparation whose generated executable and immutable-table bytes exceed `model_check.native_prepare_code_bytes` returns an incomplete result with a common stop record naming that setting and its configured bound. `needed` is `Exact(n)` when the full byte count is known, `AtLeast(n)` when only a byte lower bound is known, or `Unrepresentable` on checked counter overflow; each numeric value is a byte count. A request at the exact needed bound prepares successfully, and one below it stops before retaining the denied output bytes. | Test |
| FR-1070-AC-8 | Cancellation during native preparation returns the typed cancellation outcome before search begins; neither a preparation limit nor cancellation starts a search or falls back to the reference engine. | Test |
| FR-1070-AC-9 | A finite plan is rejected when any package, subject, selected-clause, semantics, layout, source-map, or capability binding differs from the admitted request; a compatible cache hit revalidates current limits and owns no per-request mutable state. | Test |
| FR-1070-AC-13 | The native route preserves FR-101 typed values, canonical keys and result order, state identity, transition identity, and provenance/origin references. Optional independent checking is disabled by default and is not an admission gate. | Test, Inspection |
| FR-1070-AC-14 | Vary one parent's candidate fanout and the number of empty parents independently, including a single heavy parent and a reversed diamond. Candidate-tile rows/bytes, staged-output slots/bytes, merge workspace, and outstanding parent/task descriptors stay within their independent limits, including pinned parents, variable keys, diagnostics, and continuation bytes. A bounded producer may suspend while output drains and resumes without a duplicate result. Record physical execution work only when explicitly requested. With candidate spill unavailable and each resource's minimum tile/page/merge/descriptor capacity available, a fanout larger than both one tile and total staged-output capacity completes without exceeding any resident limit; no case requires all successors resident at once. | Test (TC-1169) |
| FR-1070-AC-15 | Force later parents to complete physically before the canonical head while all later output slots are occupied; the earliest unfinished parent still progresses with each resource its next tile/merge/output/descriptor needs reserved. A zero bound with no demand after empty/horizon handling produces no stop; at first actual use it stops before retention. Each route reports its own typed capacity, cancellation or deadline stop. After a local stop, no new candidate begins and in-flight work publishes no effects. | Test (TC-1169) |
| FR-1070-AC-16 | The optional phase verifier is enabled only by an explicit caller request and is disabled by default. When requested, allocation and device failures remain operational `Provider(E)` errors; they do not become CPU semantic stops. Normal route execution does not require independent checking or evidence writing. | Test, Inspection |

## Dependencies

- **Upstream**: [FR-101](./FR-101-explore-finite-models-with-canonical-order-and-the-fspec-sampler.md), [FR-120](./FR-120-simulate-a-checked-package-s-state-family.md), [FR-126](./FR-126-check-a-finite-model.md), [FR-255](./FR-255-name-the-setting-that-raises-a-reached-limit.md), [FSpec FR-390](https://github.com/agent-ix/filament-specification/blob/main/spec/functional/analysis/FR-390-analyze-state-graph-claims.md), [ADR-018](../decisions/ADR-018-temporal-properties-over-every-behaviour.md).
- **Downstream**: [NFR-147](../non-functional/NFR-147-measure-the-packed-native-model-explorer.md).
