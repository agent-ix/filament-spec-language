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

## Native admission profile v1

The first provider accepts an exact safety or reachability request over a
closed checked state model with fixed, finite object identities and no
relationship extents. Population membership and declared object variants may
change for those identities; the identity universe itself may not. Every
field and operation parameter domain is one of:

- Boolean;
- IEEE binary64, encoded by its complete 64-bit representation;
- a bounded integer interval whose cardinality is representable as `u64`;
- a declared finite enumeration;
- a reference into a fixed finite object-identity universe; or
- `Option` recursively containing one of those values, to a maximum nesting
  depth of 16.

Optional field presence, object presence, and the declared variant of each
object are part of the packed state. The native transition profile admits
operations without result values whose receiver and parameters are in the
finite domains above. Their selected preconditions, postconditions and model
invariants may use Boolean literals, finite scalar literals, direct reads of
the current/pre/post scalar fields and operation parameters, equality and
inequality, IEEE numerical equality on Binary64, bounded-integer ordering,
and Boolean `not`, `and`, `or`, and `implies`.
Operation frames and candidate post-states must stay within the fixed identity
universe and the declared field domains. All clauses and operations in the
model must be in profile before the router selects native execution.
The rank-only clause interface accepts field reads through a checked live
receiver or reference parameter. Unwrap operations, field reads through
other expressions and post-clause field reads in an operation that can
delete a bound object are outside the profile. Export refuses the first
such expression at its checked locus before the reference engine runs.

An integer literal denotes its exact singleton interval. This preserves
bound and assignment information even when a literal is outside a writable
field's range. Integer widening preserves the operand's proven finite
interval. A narrowing coercion is admitted only when the operand's full
proven interval fits the target.

The provider's postcondition verification route visits bounded pages over
caller-ordered packed parents. Each page contains rows from one parent.
A phase result identifies its parent and its
ordinal within that parent. The provider delivers each full page before
advancing the candidate walk and keeps the live expansion's invocation and
frame charges. An enumeration failure retains the parent identifier and
the original expansion charge position and failure record. A verifier
does not settle the search or change which candidates the CPU enumerates.

Operation reference parameters, including an option containing a reference,
use the codebook of their declared target type. When the finite universe also
contains a conforming subtype whose identity has no code in that codebook,
native preparation returns `unsupported` for the parameter's value shape
at the checked parameter occurrence in the owning operation.

The provider refuses before search with a stable `requires-explicit-bound`
code and the authored field or population locus when an integer or identity
domain is not proven finite. It refuses with a stable `unsupported` code and
the authored construct locus for binary32, rational, unbounded integer,
text, composite/record/union, sequence, set, map, relationship extent, dynamic
call, operation result, random/probabilistic effect, or an expression or frame
outside the grammar above. A refusal names the construct and its source locus.
Each refusal carries the checked declaration occurrence, its source artifact
identity and coordinates when available, and the smallest checked child
occurrence that makes the construct inadmissible. The locus rules are: a
missing integer bound points to the integer field or parameter declaration;
an unfixed identity domain points to the population declaration; an
unsupported value shape points to its declared type node; an unsupported
expression operator or dynamic call points to that expression node; an
unsupported operation effect or result points to its operation declaration;
an unsupported frame points to the frame clause; a temporal/form feature
points to the checked item occurrence; a reduction feature points to the
reduction selection field; and a request-only mode such as fingerprint or
spill points to its stable request member path (for example
`request.fingerprint`). Generated declarations retain their checked
occurrence identity and omit source coordinates when none exist. Request
member loci carry the request path and no source coordinates. A refusal never
guesses a source offset from rendered text.
Liveness, fairness, symmetry, temporal-product, fingerprint, and spill
requests are routed to the existing exact reference engine before native
preparation. Once native preparation begins, a refusal or stop is returned as
specified below and cannot trigger reference-engine fallback.

## Inputs

FR-1070 extends FR-126's `ModelCheckRequest` for the native EN-1 provider
with one request member:

```rust
pub native_prepare_limits: NativePreparationLimits,
```

The extension is defined here; FR-126's base request remains unchanged. The
member is read only after the EN-1 router selects the native provider. It does
not affect reference-engine requests or protocol subjects. It is operational
request configuration and is excluded from FR-126's
`ModelCheckRequestIdentity`: limits may change a request from complete to
stopped, but cannot change its semantic identity or a completed proof. The
common stop record carries the selected setting, bound and measured need.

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
  `prepare.compile_work_units` and `prepare.code_bytes`.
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
| FR-1070-AC-1 | For every supported finite-layout fixture, packed state encoding is injective over the declared domain and native results match EN-1's counts, verdict, canonical order, and limit outcome. | Test |
| FR-1070-AC-2 | For each construct outside the native profile, the router selects the exact reference engine; direct native preparation returns a stable typed refusal with source locus and starts no search. | Test |
| FR-1070-AC-3 | Every native counterexample fixture replays through the existing runtime to the same verdict and ordered trace. | Test |
| FR-1070-AC-4 | Requests that require liveness, fairness, symmetry, or product exploration reach their current exact EN-1 implementations until that capability has separate parity evidence and explicit admission. | Inspection |
| FR-1070-AC-5 | The published admission profile lists each supported construct and finite value domain, and each excluded construct's typed refusal cause and source-locus rule. For each refusal family, tests assert the checked declaration occurrence and the source artifact/coordinates when available, including missing integer bounds, unfixed identity domains, unsupported value shapes, expression operators/calls, operation effects/results, frames, and request features excluded before preparation. | Test |
| FR-1070-AC-6 | A native preparation whose checked-model node visits exceed `model_check.native_prepare_work_units` returns an incomplete result with a common stop record naming that setting and its configured bound. `needed` is `Exact(n)` when the full visit count is known, `AtLeast(n)` when only a visit lower bound is known, or `Unrepresentable` on checked counter overflow; each numeric value is a visit count. A request at the exact needed bound prepares successfully, and one below it stops before the denied visit. | Test |
| FR-1070-AC-7 | A native preparation whose generated executable and immutable-table bytes exceed `model_check.native_prepare_code_bytes` returns an incomplete result with a common stop record naming that setting and its configured bound. `needed` is `Exact(n)` when the full byte count is known, `AtLeast(n)` when only a byte lower bound is known, or `Unrepresentable` on checked counter overflow; each numeric value is a byte count. A request at the exact needed bound prepares successfully, and one below it stops before retaining the denied output bytes. | Test |
| FR-1070-AC-8 | Cancellation during native preparation returns the typed cancellation outcome before search begins; neither a preparation limit nor cancellation starts a search or falls back to the reference engine. | Test |

## Dependencies

- **Upstream**: [FR-101](./FR-101-explore-finite-models-with-canonical-order-and-the-fspec-sampler.md), [FR-120](./FR-120-simulate-a-checked-package-s-state-family.md), [FR-126](./FR-126-check-a-finite-model.md), [FR-255](./FR-255-name-the-setting-that-raises-a-reached-limit.md), [ADR-018](../decisions/ADR-018-temporal-properties-over-every-behaviour.md).
- **Downstream**: [NFR-147](../non-functional/NFR-147-measure-the-packed-native-model-explorer.md).
