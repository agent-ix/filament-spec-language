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
  owned by the EN-1 consumer; they do not alter the candidate expansion API or
  its event encoding.
- The existing exact reference implementation for parity and replay checks.
- A published admission profile enumerating supported constructs, value
  domains, and typed refusal cases.

## Outputs

- The same EN-1 outcome and canonical state/transition accounting as FR-101
  for a request admitted by the native profile.
- The existing exact reference-engine result for a request outside that
  profile.
- A typed, source-located refusal if native preparation is invoked for a
  construct outside the qualified finite-layout profile.
- A typed pre-search limit or cancellation outcome with the common FR-286
  stop record when native-kernel preparation stops.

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
and candidate events owned by candidate tiles. `staged_output_bytes` includes
staged successors, keys, findings, and diagnostics. `merge_workspace_bytes`
includes merge records, variable edge keys, continuation state, and replay
bookkeeping. Every retained byte is charged to exactly one live owner while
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
change a provider method, candidate enumerator, event field, or replay
mechanism.

After empty-parent and horizon checks establish the next required resource,
the consumer SHALL reserve every tile, merge, output, and descriptor resource
needed by the earliest unfinished canonical parent before later parents use
the remaining capacity. Later physical completion SHALL NOT occupy that
reservation or prevent canonical-head progress. Zero capacity SHALL NOT stop
a request that needs no resource; the first actual use that cannot fit within
its own bound SHALL stop before retention. A capacity stop uses FR-286's
common `StopRecord`; it is not a logical candidate charge and cannot become a
proof, refutation, fallback, or permission to omit a suffix.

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
   result establishes that output is required. A fixed-resource denial is a
   coordinator stop at that canonical boundary and emits no candidate event
   or logical candidate charge.
3. Evaluate the candidate and preserve the existing EN-1 semantic charge and
   failure order. A logical charge denial at its owner point wins over a
   value-dependent capacity denial at the same candidate sub-event.
4. When a value establishes a retained size, check that size at the existing
   resource owner's point and before retention. When a candidate first
   requires staged output, check `staged_output_slots` before
   `staged_output_bytes`; this order also decides when both are insufficient.
   A value-dependent denial preserves only the semantic charge deltas reached
   before that check and emits no post-state/finding, output slot, edge, or
   discovery.

The first selected stop is authoritative. Publishing it enters quiescing: no
new candidate evaluation may begin, and in-flight work may finish only
privately; it publishes no later event, charge, finding, edge, or discovery.
Physical completion order cannot change the selected stop or canonical
position. A preparation stop before the full parent expansion is validated
discards staged edges and parent-local findings while preserving any state
finding already settled at that parent's canonical state position. An
admission stop after preparation retains exactly the canonical edge prefix
already admitted and leaves the parent open. FR-390 defines the state-graph
observation boundaries for these two cases.

The default values for these six caller limits remain
`TBD(measurement; draft-only)` until pre-shipping calibration establishes
finite values and caller configuration. No draft default admits a route.

## Permanent finite execution boundary

This section freezes the request and segment contract shared by the serial
reference runner and future resident CPU/PTX implementations. It does not
admit a new model shape or change FR-101 ordering, charges, diagnostics,
stops, or settlement.

`FinitePlanV1` SHALL bind one admitted package digest, subject identity,
ordered selected clause identities, semantic version, state-layout
version, source-map identity, and requested capability set. Preparation SHALL
reject a plan whose binding differs from the admitted request. A cached
prepared value SHALL revalidate all request limits and bindings before reuse;
it SHALL contain no request frontier, remaining budget, origin accumulator,
cancel state, or mutable settlement policy. Per-request scratch,
frontier, cancellation, and evidence state SHALL be isolated.

The compiler instance SHALL be bound to one immutable, admitted package and
subject selection when it is created. `prepare(plan, limits, cancel)` SHALL
compare every `FinitePlanV1` field against that compiler-owned admitted
binding; the plan cannot serve as its own trust root. A compiler may cache the
prepared code, but a cache key SHALL include the full binding and a cache hit
SHALL still validate the current limits and cancellation handle before reuse.

The shared API owned by `fsl-eval::execution` is:

```rust
trait FiniteCompiler {
    type Prepared: PreparedFinite;
    fn prepare(
        &self,
        plan: &FinitePlanV1,
        limits: NativePreparationLimits,
        cancel: &Cancel,
    ) -> Result<Self::Prepared, FinitePrepareError>;
}

trait PreparedFinite {
    fn expand(
        &self,
        parents: ParentRange,
        candidates: CandidateRange,
        scratch: &mut Scratch,
        events: &mut dyn EventSink,
    ) -> Result<ExpansionReceipt, FiniteExecutionError>;
}

trait ResidentRun {
    fn advance(&mut self, budget: SegmentBudget)
        -> Result<SegmentReceiptV1, FiniteExecutionError>;
}
```

The exact Rust visibility and concrete range storage are implementation
details; the method roles, ownership, and observable fields below are
normative. `ParentRange` identifies an ordered half-open range of already
admitted parent states. `CandidateRange` identifies an ordered half-open
range in each parent's candidate stream, before guard, clause, or relation
evaluation. `expand` SHALL continue inside one high-fanout parent when a
candidate range ends; it SHALL not treat a chunk boundary as a parent or
semantic boundary. `Scratch` is caller-owned and request-local. `EventSink`
receives events in reference order and can stop its serial `expand` call; that
call evaluates no later candidate after a sink stop or an admitted candidate
stop. The coordinator may already have other tiles in flight. When it selects a global stop, those
in-flight tiles may finish privately, but the coordinator publishes no later
event or semantic effect.

Every `StepEventV1` SHALL carry a `CandidatePosV1` (parent ordinal and
operation, receiver, argument, membership, field, and result positions as
applicable), the checked source occurrence, exact per-counter charge deltas,
and exactly one tagged outcome: rejected with a typed diagnostic and no
post-state; a typed stop; a finding; or a packed post-state with its
transition descriptor, effects, and origin references. The `StepEventV1` wire
record is: version `u16`, outcome discriminant `u8`, parent ordinal `u64`,
candidate ordinal `u64`, then operation, receiver, argument, membership,
field, and result positions as six `u64` values (`u64::MAX` means not
applicable), checked source-occurrence index `u64`, charge-delta count `u16`,
then that many `(counter-name, delta)` pairs. A counter name is UTF-8 prefixed
by a little-endian `u32` byte length; pairs are sorted by counter-name bytes
and names are unique. All integer fields are little-endian; strings in
outcome payloads use the same length prefix. Rejected payloads contain
diagnostic code, cause, source-occurrence index, and a `u16` count followed by
field-name/value string pairs sorted by field-name bytes. Stopped payloads
contain setting name, cause, bound (`u64`), a needed discriminant (`Exact =
0`, `AtLeast = 1`, `Unrepresentable = 2`, `Unavailable = 3`), a `u64` amount
for discriminants 0 and 1, and a `u16` loss count followed by sorted
loss-name/amount pairs. The common checked source-occurrence index is the
stop's locus. Finding payloads contain
finding-kind string, output-state index (`u64`), and source-occurrence index
(`u64`). Post-state payloads contain output-slot index (`u64`),
transition-descriptor string, a `u32` effect count and effect strings in
semantic order, then a `u32` origin count and origin indices (`u64`) in
provenance order. The wire discriminants are fixed:
`Rejected = 0`, `Stopped = 1`, `Finding = 2`, and `PostState = 3`. Unknown
discriminants are malformed output. A rejected candidate still emits
its ordered charge/diagnostic event at the same point as the reference
relation. A segment split SHALL neither omit nor duplicate an event. EN-1's
`SearchPolicy` owns edge admission and settlement; kernel expansion SHALL not
commit edges or choose a verdict.

The runner SHALL keep each parent's output staged until its complete candidate
expansion is validated. A chunk ending inside a parent is continuation data,
not a committed prefix. The runner SHALL discard staged successors and
findings if that parent stops before completion, and SHALL settle the
incomplete result only when the parent reaches its canonical commit position.
It SHALL arbitrate findings, stops, and operational failures in canonical
parent/successor order; an earlier settled outcome takes precedence over a
later parent-local stop or failure. A state-invariant finding already settled
at the parent's canonical state position remains independent of that parent's
transition expansion.

`ResidentRun::advance` combines resident expansion and local buffering for
the requested segment without a host callback for each event. Its
`SegmentReceiptV1` SHALL include version, committed parent and candidate
ranges, event and post-state counts, ordered first stop/finding disposition,
stop setting/bound/needed/locus/losses where stopped, and checked high-water
marks for resident words and output slots. Its wire fields are emitted in this
order: version (`u16`), disposition (`u8`), parent start/end (`u64` each),
candidate start/end (`u64` each), event count (`u64`), post count (`u64`),
finding count (`u64`), first-stop event index (`u64`, or `u64::MAX` when
absent), first-finding event index (same sentinel rule), resident-word
high-water (`u64`), output-slot high-water (`u64`), transfer-complete (`u8`,
only 0 or 1). All multibyte integers are little-endian; native struct padding
is not part of the wire format. Version 1 is the only accepted version in
this contract. Dispositions are `Completed = 0`, `Stopped = 1`, `Found = 2`,
`Cancelled = 3`, and `Failed = 4`; unknown discriminants are malformed.
`Found` means a finding has settled at an earlier canonical parent position,
including one committed by a prior resident advance. A finding from an
incomplete parent's staged expansion is reported by its event index but does
not set `Found`. An earlier settled finding takes precedence over a later
parent-local stop. `Stopped` may carry both the index of a staged finding and
the stop index; the incomplete parent's staged finding is not settled. After
a stop, the resident run is terminal and every later advance returns a typed
terminal error without evaluating another candidate.

Each `WordSpanV1` descriptor contains version (`u16`), element width in bits
(`u8`, exactly 64 for version 1), alignment in bytes (`u8`, at least 8),
logical length (`u64`), and initialized length (`u64`); its payload is exactly
`logical length` little-endian `u64` words, aligned to the declared boundary.
Initialized length SHALL not exceed logical length.
Version 1 has no native pointer or implicit padding in its wire encoding. A
`CandidatePosV1` index is an unsigned zero-based `u64` into its corresponding
half-open range; a post-state index is an unsigned zero-based `u64` into the
initialized output-slot prefix.

A consumer SHALL validate version, discriminants, range containment, lengths,
indices, initialized extent, count relationships, counter relationships, and
transfer completion before reading any span or using any result. Receipt
event count SHALL equal committed candidate-range length; post and finding
counts SHALL not exceed event count; every present event index SHALL be below
event count and match the declared disposition. A malformed or incomplete
admitted receipt is a typed operational failure and SHALL NOT become a model
verdict, finding, or fallback retry.

An optional phase verifier checks an immutable CPU-prepared batch before
EN-1 admits any of its provider outcomes. The verifier SHALL return either
one ordered decision per input row or an operational provider error.
Exhausted device memory, device loss, host allocation failure, and reply
validation failure SHALL leave the entire batch unadmitted. The caller SHALL
either evaluate the complete original batch on the CPU or propagate the
operational failure. Only CPU evaluation or enumeration may classify an
outcome as an EN-1 semantic stop. A provider error stays operational for
every payload type. This batch check precedes admission and is separate
from the resident receipt boundary above.

The serial contract runner SHALL split at every candidate boundary, including
rejected candidates and high-fanout parents, concatenate `StepEventV1` values
in reference order, and reproduce the unsplit reference's ordered charges,
diagnostics, findings, and stop record exactly. A stop after admission SHALL
never retry on a different provider or cheaper limit contract. CPU and PTX
implementations use the same plan binding, event, word-span, and receipt
versions; a backend-specific capability remains outside the versioned
payload. The CPU and PTX routes SHALL remain independently gated until the
serial contract and exact route parity are demonstrated.

The packed restoration route SHALL preserve FR-101's typed state and key,
canonical bytes, state identity, transition order, and provenance/origin
references. Packing is optional: an unsupported or refused optional packing
workspace may retain native values only where FR-101 permits it, with the same
logical result and charges. The restoration and route matrix SHALL be
published before any route switch.

| Route | State representation and restoration | Settlement owner | Admission status |
|---|---|---|---|
| EN-1 reference | FR-101 native typed state and canonical key are authoritative; preserve state identity, transition order, and all source provenance/origin references. | Existing EN-1 `SearchPolicy`. | Active exact route. |
| Serial finite contract runner | Begins with the reference typed state; each packed post-state must decode to the same typed value and canonical key bytes, retain the same transition identity/order and provenance/origins, or fail operationally. | Existing EN-1 `SearchPolicy`; contract runner does not commit edges. | Contract qualification only; not a provider route. |
| Packed CPU | Decode each versioned word span to FR-101's typed state and key, then verify canonical key bytes, identity, transition order, and provenance/origins against the reference before the route can be admitted. | Existing EN-1 `SearchPolicy`; CPU expansion does not choose verdicts. | Not admitted by this contract change; requires exact serial parity evidence. |
| PTX resident | Validate transfer completion and every receipt/span bound before decoding to the same FR-101 typed state and key; verify canonical bytes, identity, transition order, and provenance/origins against the reference. | Existing EN-1 `SearchPolicy`; resident run reports a receipt and does not choose verdicts. | Not admitted by this contract change; requires exact serial parity evidence and separately qualified PTX evidence. |

For `CompileWorkUnits`, `Exact` and `AtLeast` carry visit counts; for
`CodeBytes`, they carry byte counts. `Exact` gives the complete amount,
`AtLeast` gives the lower bound established before stopping, and
`Unrepresentable` means checked counter arithmetic overflowed.
`NativePreparationFailure::Limit` maps all three forms to FR-255/FR-286's
common stop record and the setting name listed above.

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
  limits, horizon, cancellation, outcome and accounting semantics and
  ADR-018's verdict-strength rules.
- When the native engine returns a counterexample, the existing native replay
  path SHALL reproduce the same verdict and the complete ordered trace.
- If the native engine cannot preserve an exact FR-101 result, then the engine SHALL return a typed refusal or failure.
- The native explorer SHALL verify exact state equality before using a
  fingerprint match to suppress a state.
- When a request requires liveness, fairness, symmetry or product exploration,
  the EN-1 router SHALL dispatch it to its current exact implementation until
  that capability has separate parity evidence and explicit admission.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-1070-AC-1 | For every supported finite-layout fixture, packed state encoding is injective over the declared domain and, with sufficient native resident capacity, native results match EN-1's counts, verdict, canonical order, and semantic limit outcome. Native resident-capacity stops are native-route controls: they preserve the canonical prefix and typed stop, while reference requests do not read `NativeExecutionLimitsV1`. | Test |
| FR-1070-AC-2 | For each construct outside the native profile, the router selects the exact reference engine; direct native preparation returns a stable typed refusal with source locus and starts no search. | Test |
| FR-1070-AC-3 | Every native counterexample fixture replays through the existing runtime to the same verdict and ordered trace. | Test |
| FR-1070-AC-4 | Requests that require liveness, fairness, symmetry, or product exploration reach their current exact EN-1 implementations until that capability has separate parity evidence and explicit admission. | Inspection |
| FR-1070-AC-5 | The published admission profile lists each supported construct and finite value domain, and each excluded construct's typed refusal cause and source-locus rule. | Inspection |
| FR-1070-AC-6 | A native preparation whose checked-model node visits exceed `model_check.native_prepare_work_units` returns an incomplete result with a common stop record naming that setting and its configured bound. `needed` is `Exact(n)` when the full visit count is known, `AtLeast(n)` when only a visit lower bound is known, or `Unrepresentable` on checked counter overflow; each numeric value is a visit count. A request at the exact needed bound prepares successfully, and one below it stops before the denied visit. | Test |
| FR-1070-AC-7 | A native preparation whose generated executable and immutable-table bytes exceed `model_check.native_prepare_code_bytes` returns an incomplete result with a common stop record naming that setting and its configured bound. `needed` is `Exact(n)` when the full byte count is known, `AtLeast(n)` when only a byte lower bound is known, or `Unrepresentable` on checked counter overflow; each numeric value is a byte count. A request at the exact needed bound prepares successfully, and one below it stops before retaining the denied output bytes. | Test |
| FR-1070-AC-8 | Cancellation during native preparation returns the typed cancellation outcome before search begins; neither a preparation limit nor cancellation starts a search or falls back to the reference engine. | Test |
| FR-1070-AC-9 | A finite plan is rejected when any package, subject, selected-clause, semantics, layout, source-map, or capability binding differs from the admitted request; a compatible cache hit revalidates current limits and owns no per-request mutable state. | Test |
| FR-1070-AC-10 | The serial contract runner splits at every candidate boundary, including rejected candidates and a candidate stream continued within one parent, then reproduces the unsplit ordered events, charges, diagnostics, findings, and stop record byte-for-byte. No parent commits until its complete expansion validates; earlier canonical findings/stops/failures retain FR-1071-AC-5 precedence. | Test |
| FR-1070-AC-11 | A segment receipt and every referenced versioned word span are checked for version, range, length, initialized extent, index, discriminant, count, counter, and transfer consistency before use; malformed admitted output is an operational failure and cannot produce a verdict or retry. | Test |
| FR-1070-AC-12 | Resident advancement returns a versioned receipt with committed ranges, event/post counts, disposition, stop details, and high-water marks; split and unsplit resident runs preserve the same ordered reference result. | Test |
| FR-1070-AC-13 | Before a route switch, the published restoration matrix demonstrates FR-101 typed-state/key, canonical-byte, identity, order, and provenance restoration, and names the exact CPU/PTX/reference routes and their admission status. | Inspection |
| FR-1070-AC-14 | Vary one parent's candidate fanout and the number of empty parents independently, including a single heavy parent and a reversed diamond. Candidate-tile rows/bytes, staged-output slots/bytes, merge workspace, and outstanding parent/task descriptors stay within their independent limits, including pinned parents, variable keys, diagnostics, and continuation bytes. A bounded producer may suspend while output drains and resumes without a stop, duplicate event, repeated logical charge, or changed candidate position. Record physical execution work. With candidate spill unavailable and each resource's minimum tile/page/merge/descriptor capacity available, a fanout larger than both one tile and total staged-output capacity completes without exceeding any resident limit; no case requires all successors resident at once. | Test (TC-1169) |
| FR-1070-AC-15 | Force later parents to complete physically before the canonical head while all later output slots are occupied; the earliest unfinished parent still progresses with each resource its next tile/merge/output/descriptor needs reserved. A zero bound with no demand after empty/horizon handling produces no stop; at first actual use it stops before retention. At matched canonical checkpoints, cancellation during preparation, private bounded-page work, and admission preserves the same charge prefix, FR-286 stop record, frontier, open/closed status, and evidence as the one-worker reference. At a fixed preflight where multiple required capacities fail, the first field in `NativeExecutionLimitsV1` order wins. At one candidate sub-event, a fixed-resource denial precedes evaluation and its charge; a value-dependent denial follows reached semantic charges and loses to a logical charge denial at that point. When one candidate simultaneously requires an output slot and bytes and both bounds are insufficient, the slot denial wins. After stop publication, no new candidate begins and in-flight work publishes no effects. | Test (TC-1169) |
| FR-1070-AC-16 | An optional phase verifier reports allocation and device failures as operational `Provider(E)` errors. A verifier implementation that classifies its return as a CPU `SemanticStop` fails to compile. An implementation that carries the same payload, including a CPU stop value, as `Provider(E)` compiles and its error stays operational. | Test |

## Dependencies

- **Upstream**: [FR-101](./FR-101-explore-finite-models-with-canonical-order-and-the-fspec-sampler.md), [FR-120](./FR-120-simulate-a-checked-package-s-state-family.md), [FR-126](./FR-126-check-a-finite-model.md), [FR-255](./FR-255-name-the-setting-that-raises-a-reached-limit.md), [FSpec FR-390](https://github.com/agent-ix/filament-specification/blob/main/spec/functional/analysis/FR-390-analyze-state-graph-claims.md), [ADR-018](../decisions/ADR-018-temporal-properties-over-every-behaviour.md).
- **Downstream**: [NFR-147](../non-functional/NFR-147-measure-the-packed-native-model-explorer.md).
