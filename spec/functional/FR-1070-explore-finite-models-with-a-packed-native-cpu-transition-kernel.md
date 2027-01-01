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
  - target: ix://agent-ix/filament-spec-language/FR-1097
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

This requirement specifies optional packed CPU implementations of checked
EN-1 actions and predicates. It adds no semantic rule to [FR-101](./FR-101-explore-finite-models-with-canonical-order-and-the-fspec-sampler.md),
[FR-120](./FR-120-simulate-a-checked-package-s-state-family.md), or
[ADR-018](../decisions/ADR-018-temporal-properties-over-every-behaviour.md).
The shared prepared kernel selects a direct, compiled or exact evaluated
implementation at each checked action and predicate site. Finite layout
specializations preserve the semantics of the same owner-issued occurrences.
The published native profile describes the support for native sites. It
does not replace the exact coverage of a migrated caller.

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
- The request's `native_prepare_limits` value, with a `code_bytes` bound.
  `code_bytes` counts bytes emitted for executable code
  and immutable generated tables, charging before each output chunk is
  retained. These are distinct from FR-294's entry-translation
  `PrepareLimits`. The fields are caller limits mapped by FR-255 to
  `model_check.native_prepare_code_bytes`; its published default is
  67108864 bytes.
- The request cancellation handle for native-kernel preparation.
- The request's `native_execution_limits` value, which independently bounds
  resident candidate-tile rows and bytes, staged-output slots and bytes, merge
  workspace bytes, and outstanding parent/task descriptors. These limits are
  owned by the EN-1 consumer and are local to that route.
- An optional independent reference checker, disabled by default.
- A published admission profile enumerating supported constructs, value
  domains, and typed refusal cases.

## Outputs

- The same EN-1 values, errors, verdicts, findings and canonical result order as
  FR-101 for checked requests, including mixed native and exact evaluated sites.
- Exact evaluation for any typed decline at a native site. Unmoved callers
  retain their existing exact implementation and result contract.
- A typed, source-located refusal if native preparation is invoked for a
  construct outside the qualified finite-layout profile.
- A typed pre-search limit or cancellation outcome with the common FR-286
  stop record when native-kernel preparation stops. Route-local preparation
  limits do not require the reference route to stop at the same point.

The preparation limit contract is owned by this requirement:

```rust
pub struct NativePreparationLimits {
    pub code_bytes: u64,
}

pub enum NativePreparationLimit {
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
suspension is not a semantic stop. FR-390 owns canonical parent admission.
Resident backpressure uses the occurrence cursor in
[FR-1097](./FR-1097-define-exact-product-row-visitors-and-lifetimes.md).
This consumer contract adds no alternative candidate enumerator.

Each resource limit SHALL bound the actual retained or scratch storage it
names. Zero capacity SHALL NOT stop a request that needs no resource; an
allocation that cannot fit SHALL stop before retention. A capacity stop uses
FR-286's common `StopRecord`; it cannot become a proof, refutation, fallback,
or permission to omit a suffix.

Capacity and cancellation are route-local. The native route applies each
resource bound at its owning allocation or retention point and may observe
cancellation at practical progress checkpoints. It does not reproduce the
reference route's poll position, evaluator-call count, resource charge order,
or stop position. A value-dependent refusal does not publish the value or
finding whose retention it refused.

Once a route-local stop occurs, no result may be reported as complete. The
route discards uncommitted private work and releases its resources. Exact
semantic findings and canonical result order remain governed by FR-101;
local refusal position and any partially admitted prefix are not compared
with another route.

The published defaults are `candidate_tile_rows=4096`,
`candidate_tile_bytes=268435456`, `staged_output_slots=1024`,
`staged_output_bytes=268435456`, `merge_workspace_bytes=67108864`, and
`parent_task_descriptors=512` (FR-255). The row count rounds above the 4,048
warehouse objects, staged slots round above the 864 dispatch transitions, and
parent/task descriptors round above the 433 dispatch states. These are
independent capacity choices; the descriptor count does not imply multiple
descriptors per observed state. The ordinary product's maximum observed RSS
was 251,396,096 bytes, so each 256 MiB byte ceiling rounds above that
observation. The 64 MiB merge-workspace ceiling is a policy choice set to one
quarter of the 256 MiB byte ceiling; there is no native-route workspace
high-water measurement. These are published admission defaults, not a claim
that general-route object, state, transition, trace, or RSS measurements
directly measure native-route allocations. Each native resource remains
independently charged at its owning retention point and can stop at its
configured ceiling.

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

- The prepared kernel SHALL preserve injective identity over all admitted
  concrete states and emit successors in FR-101 canonical order. A finite
  layout specialization SHALL preserve the same identity, key-size limits
  and borrowed occurrence custody as exact evaluated sites.
- Before execution, apply the published capability profile independently to
  each checked action and expression. The profile lists supported
  constructs, finite value domains and excluded constructs with their typed
  refusal causes. Bind the original checked occurrence and relevant
  environment in each selected implementation.
- A typed capability decline at a site SHALL select exact interpretation
  for that site. If a demanded expression may be partial under the actual
  guard, phase, arguments or value limits, retain its guarded exact read
  unless preparation proves equivalence. A preparation stop or failure
  propagates with its existing type. After admission, a stop, failure or
  partial result SHALL NOT start another execution path.
- The scalar plan SHALL report whether it implements the selected invariant
  through `NativeScalarPlan::supports_invariant(&self) -> bool`. The scalar
  plan SHALL answer this capability query without evaluating the invariant.
  The whole-plan scalar consumer SHALL require both this capability and
  complete action coverage during preparation. Complete scalar plans default
  to reporting invariant support.
- While native-kernel preparation is active, the EN-1 router SHALL charge
  `code_bytes` for the
  exact output bytes before retaining generated executable code or immutable
  tables. This bound is supplied through `NativePreparationLimits`, is
  configured by `model_check.native_prepare_code_bytes`, and is independent of
  `prepare.compile_steps` and `prepare.code_bytes`.
- When native-kernel preparation reaches either configured bound, it SHALL
  return the typed `NativePreparationFailure::Limit` with the limit kind,
  configured bound and a `NativePreparationNeeded` value. EN-1 SHALL surface
  it as an incomplete result with FR-286's common `storage-limit` stop record
  for generated bytes, with the matching setting name, bound and needed amount.
  Cancellation SHALL surface as the
  corresponding typed cancellation stop. In either case, search SHALL not
  start and the router SHALL not fall back to the reference engine.
- When a native representation cannot preserve a state value, select an
  exact supported representation before execution or deliver the existing
  typed refusal. A reached resource failure SHALL preserve its original
  typed stop. Representations SHALL preserve distinct values and keys.
- Direct native preparation of a site outside the qualified profile SHALL
  return a stable typed refusal naming its construct and checked source
  locus. The shared relation can bind the declined site to exact evaluation.
- When the native engine completes an EN-1 request, it SHALL preserve FR-101's
  values, errors, verdicts, findings, canonical result order, value-size
  refusals and search-bound stops, and
  ADR-018's verdict-strength rules.
- Independent checking and evidence writing SHALL be opt-in and disabled by
  default. An enabled checker MAY validate semantic results.
  Checks SHALL NOT require matching route-local charges, dispatch counts,
  poll positions, or time, cancellation, memory, or capacity stop points.
- If the native engine cannot preserve an exact FR-101 result, then the engine SHALL return a typed refusal or failure.
- The native explorer SHALL verify exact state equality before using a
  fingerprint match to suppress a state.
- Each caller retains its current exact implementation and contract until its
  complete cutover under FR-1097. Public ordinary invariant checking moves
  first, followed by remaining ordinary safety. Specialist callers retain
  their own policy for product semantics, fairness, reductions and work
  selection.

## Shared runtime

Direct, compiled and evaluated sites SHALL share FR-1097's prepared
`ActionKernel` and C4 observation contracts. The same occurrence cursor
supplies exhaustive expansion, grouped delivery and selected-choice execution.
Keep the parent finding barrier and original semantic charge points across
these projections. Native capability selection SHALL introduce no additional
membership store, frontier, scheduler or settlement map. C2 owns publication
and storage, and engines own their respective search and product policies.

Qualification SHALL compare the ordered semantic outputs of native, mixed
and exact evaluated fixtures against independent exact fixtures. Observe the
route that actually executes, including runs that stop after execution begins.
Preparation alone proves no executed route. Physical work and allocation
diagnostics may be measured in explicit controls. Ordinary production
execution requires no operation meter or operational stop parity.

The evaluator and injected compiler SHALL share the checked stepping
interface defined by [FR-1097](./FR-1097-define-exact-product-row-visitors-and-lifetimes.md).
Prepared and interpreted sites SHALL emit through that interface, and an
ordinary invariant search using this provider SHALL use FR-1097's exact state
store and ordinary breadth-first FIFO. Native admission cannot introduce a
second membership store, frontier, or settlement map. A per-site preparation
decline remains exact evaluation inside the shared interface and SHALL NOT
restart or switch an already-started search. See
[FR-1097-AC-9](./FR-1097-define-exact-product-row-visitors-and-lifetimes.md).

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-1070-AC-1 | For every qualified finite-layout fixture, packed state encoding is injective over the declared domain. Independent exact fixtures agree with direct, compiled and mixed execution on FR-101 values, errors, verdicts, findings, canonical occurrence order and semantic search-bound stops. Native resident-capacity stops remain route-local. | Test |
| FR-1070-AC-2 | Before execution, a typed native capability decline selects exact evaluation for the affected operation or expression, with its checked identity and guarded definedness intact. Direct native preparation returns a stable typed refusal with source locus and starts no search for a declined site. Preparation or runtime failure preserves its typed result without a restart. | Test |
| FR-1070-AC-3 | Independent replay checking is opt-in and disabled by default. When explicitly enabled, native counterexample fixtures replay through the existing runtime and check semantic verdict and ordered trace; ordinary execution does not invoke the checker or write replay evidence. | Test, Inspection |
| FR-1070-AC-4 | Each unmoved caller reaches its existing exact implementation. At cutover, the complete caller uses the shared stepping and admission interfaces and its displaced execution path is removed. | Inspection |
| FR-1070-AC-5 | The published admission profile lists each supported construct and finite value domain, and each excluded construct's typed refusal cause and source-locus rule. | Inspection |
| FR-1070-AC-7 | A native preparation whose generated executable and immutable-table bytes exceed `model_check.native_prepare_code_bytes` returns an incomplete result with a common stop record naming that setting and its configured bound. `needed` is `Exact(n)` when the full byte count is known, `AtLeast(n)` when only a byte lower bound is known, or `Unrepresentable` on checked counter overflow; each numeric value is a byte count. A request at the exact needed bound prepares successfully, and one below it stops before retaining the denied output bytes. | Test |
| FR-1070-AC-8 | Cancellation during native preparation returns the typed cancellation outcome before search begins; neither a preparation limit nor cancellation starts a search or falls back to the reference engine. | Test |
| FR-1070-AC-9 | A finite plan is rejected when any package, subject, selected-clause, semantics, layout, source-map, or capability binding differs from the admitted request; a compatible cache hit revalidates current limits and owns no per-request mutable state. | Test |
| FR-1070-AC-13 | The native route preserves FR-101 typed values, canonical keys and result order, state identity, transition identity, and provenance/origin references. Optional independent checking is disabled by default and is not an admission gate. | Test, Inspection |
| FR-1070-AC-14 | Vary one parent's candidate fanout and the number of empty parents independently, including a single heavy parent and a reversed diamond. Candidate-tile rows/bytes, staged-output slots/bytes, merge workspace, and outstanding parent/task descriptors stay within their independent limits, including pinned parents, variable keys, diagnostics, and continuation bytes. A bounded producer may suspend while output drains and resumes without a duplicate result. Record physical execution work only when explicitly requested. Deny candidate spill and exhaust the aggregate checked descriptor budget while a minimum tile/page/merge/descriptor working set still fits. A fanout larger than one tile and total staged-output capacity completes by exceptional reselection through the same cursor, preserving original ranks, findings and canonical delivery order. Provider calls, semantic charges and draws occur only once. No case requires all successors resident at once. | Test (TC-1169) |
| FR-1070-AC-15 | Keep candidate tiles, staged output, merge workspace and parent/task descriptors within their configured resident bounds. A zero bound with no demand after empty/horizon handling produces no stop; an allocation that cannot fit stops before retention. Capacity, cancellation and deadline stops are route-local. A stop discards uncommitted private work and publishes no partial result as complete. | Test (TC-1169) |
| FR-1070-AC-16 | The optional phase verifier is enabled only by an explicit caller request and is disabled by default. When requested, allocation and device failures remain operational `Provider(E)` errors; they do not become CPU semantic stops. Normal route execution does not require independent checking or evidence writing. | Test, Inspection |
| FR-1070-AC-17 | For a finite model with prepared and interpreted action or predicate sites in one admitted ordinary invariant request, including a reversed diamond with disabled and duplicate occurrences, both site classes execute through the same checked stepping interface, exact state store, and BFS FIFO and preserve the FR-101 verdict, first finding, witness, and semantic limit counts. A typed preparation decline is interpreted within that search. At a depth-k boundary the depth-k parent is not started and no enabledness or predicate read is observed. After admission, an injected provider, resource, or cancellation failure returns its typed outcome without restarting or switching to another route. | Test and Inspection |

## Dependencies

- **Upstream**: [FR-101](./FR-101-explore-finite-models-with-canonical-order-and-the-fspec-sampler.md), [FR-120](./FR-120-simulate-a-checked-package-s-state-family.md), [FR-126](./FR-126-check-a-finite-model.md), [FR-255](./FR-255-name-the-setting-that-raises-a-reached-limit.md), [FSpec FR-390](https://github.com/agent-ix/filament-specification/blob/main/spec/functional/analysis/FR-390-analyze-state-graph-claims.md), [ADR-018](../decisions/ADR-018-temporal-properties-over-every-behaviour.md).
- **Downstream**: [NFR-147](../non-functional/NFR-147-measure-the-packed-native-model-explorer.md).
