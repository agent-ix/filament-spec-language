---
id: FR-280
title: "Serve the driver's lower, generate and prove operations at the FSL boundary"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-029
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/ADR-029
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-013
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-278
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-281
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-288
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-057
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-075
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-185
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-740
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-189
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-193
    type: references
  - target: "ix://agent-ix/filament-specification/FR-300"
    type: depends_on
  - target: "ix://agent-ix/filament-specification/FR-331"
    type: depends_on
---
# FR-280: Serve the driver's lower, generate and prove operations at the FSL boundary

## Description

The orchestrating driver owns `lower`, `generate` and `prove` (ADR-029 LC-1,
OP-1), because CG depends on FSL and an FSL crate that called CG would close a
package cycle (ADR-011 FB-11). The driver repository specifies those
operations. For `generate`, the driver owns the public operation, request
document I/O and CLI, resolves each routed item's FR-290 candidate set in
request order before considering target support, and invokes the selected
backend's generator with the target's input. Proof harnesses use S5 IR.
AOT crates use the FSL typed plan under ADR-029 EB-6 and FR-1059. Runtime
monitors use the checked clause under FSpec FR-834. FSL supplies a reusable
`fsl-command` native-generate lifecycle adapter. The adapter admits the
native-generate request, owns the ordered per-item settlement loop, request
limits and cancellation, FR-331 artifact and outcome writing, and strict
readback through FR-286. It accepts an executor trait defined by FSL and
implemented by the driver. The driver's ordered selection plan reaches the
adapter unchanged; FSL does not select or retry a different backend. No FSL
crate depends on Codegen or the driver. This requirement also states what FSL
supplies at the `lower` and `prove` boundaries:

- the `EmittedPackage` from the same run's `package` (FR-278), which is the
  input `lower` takes and the input `prove` hands a process provider;
- for each `analyze` engine (FR-281), its FR-331 provider manifest, so the
  registry can route items to it (FR-288);
- an entry, `fsl_analyze::provider::run`, that runs the items of an FR-331
  provider request routed to an FSL engine through `analyze`, and returns
  terminal records equal to those `analyze` settles for the same items, so
  `prove` and `analyze` produce the same record for an item (ADR-029 OP-2).
  The entry reads the run's `CheckedPackage`, the package `analyze` reads,
  and takes no `EmittedPackage`;
- FSL's FR-331 terminal record type (`TerminalRecord`, ADR-013 O-24), the
  one record type both paths write.
- for the entries the driver's `prove`, `replay` and `generate` call, the
  started process providers as their `providers` parameter, by FR-635's
  rule for every provider-routing entry (FR-635 "One rule for every
  provider-routing entry"), so the driver passes the plugins it started from
  `--provider-config` to each verb the same way.

The entry and every type it takes are FSL's, in layer A `fsl-analyze`, so
no FSL crate names a driver type:

```rust
pub fn run(
    package: &CheckedPackage,
    binding: &SubjectBinding,
    provision: &SourceProvision,
    items: &[NegotiatedItem],
    engines: &Engines,
    limits: &AnalyzeLimits,
    cancel: &Cancel,
) -> ProviderResults;

pub struct ProviderResults {
    pub records: Vec<TerminalRecord>,
    pub counterexamples: Vec<ItemCounterexample>,
}
```

`SubjectBinding`, `SourceProvision`, `NegotiatedItem`, `ItemCounterexample`,
`Engines` and `AnalyzeLimits` are `analyze`'s own types (FR-281). The entry
takes the generalised `ClaimItem` with its disposition, in its temporal,
probabilistic and hybrid forms and for the value and contract kinds, not only
EN-4's statistical item, so an EN-1, EN-5 or EN-4 item reaches its engine
through `prove` as it does through `analyze`. An item settled
`Supported(candidate)` is the item `negotiate_*` settled `supported` on that
FSL engine and FR-057's routing routed to it. The driver passes
`Engines::fsl()`. `provision` is the bytes of the sources the run's
`CheckedPackage` was checked from (FR-281 "Byte provision"); the driver read
them for `check` and passes the same ones, and the entry builds each item's
replay and certificate-check request from them.

The driver's PV-3 `Provider::run` for an FSL engine adapts to this entry: it
converts its `ProviderRequest` items and the request's `deadline_ms` to
`NegotiatedItem`s and `AnalyzeLimits` (`deadline_ms` becomes
`AnalyzeLimits.deadline`, and the driver, which owns the timer, cancels the
run's `Cancel` with `CancelCause::Deadline` when it expires; FR-281), passes the run's `CheckedPackage`,
subject binding and sources' `provision`, drops `emitted`, which `prove` passes as `None` when
`package` refuses to emit and as `Some` otherwise, and returns the records
and counterexamples as its `ProviderResults`. The entry runs each item on its
routed engine and returns one record per item in `items` order; a candidate
that `engines` does not hold settles the item `invalid-request` with
`invalid_capability`/`unknown-backend`, as `analyze` settles it (FR-281). A subject binding that FR-120
admission does not admit settles every item `declined` with the
admission failure's catalog code, since the entry returns records only:
cause `invalid-input` for `AdmissionFailure::Refused` and `incomplete-input`
for `AdmissionFailure::Incomplete`, ADR-013 O-16's refusal row. A provision
that lacks a source the package names settles every item `declined` with
cause `incomplete-input` and the code `missing_import`/`missing-selection`
(FR-281). The entry takes the checked
package because an FSL engine runs in process over the checked subject. S4
emits a package with random parameters, workloads, rewards and delays
(FR-185, FR-740), and its reader reproduces the same checked package, so the
entry serves an item over a package read from the wire as over one checked
in the same run. EN-4 decides a probabilistic claim over that checked subject
(FR-189), and a sampled witness replays over the same subject (FR-193).

## Inputs

For the provider entry: the run's `CheckedPackage` from `check` (FR-278),
the `SubjectBinding` (FR-120, FR-281), the `SourceProvision` of the sources
that package was checked from, the `NegotiatedItem`s of the FR-331 provider
request routed to FSL engines, the `AnalyzeLimits` holding the
request's `deadline_ms` as `deadline`, and `&Cancel`. The entry takes no `emitted` and reads no `package`,
`package_id`, `dependencies` or `provision` member of the request: the checked package and
its resolved dependencies are already in process (FSpec FR-331, "In-process
providers"), and the sources' bytes are the entry's own `provision` input.

## Outputs

`ProviderResults`: one terminal record per item, in `items`
order, and exactly one `ItemCounterexample` for each `refuted` record, which the driver's adapter writes as FR-331 results and
`counterexamples` entries.

## Behavior

- FSL shall publish one FR-331 provider manifest for each `analyze` engine,
  listing the (kind, mode) pairs, domains, options and bounds the engine
  accepts.
- Each engine's manifest shall be data of that engine's own module in
  `fsl-analyze`, and `fsl-route` shall hold the registry and FR-288's
  conversion and no engine's manifest.
- An engine that settles `probabilistic-satisfaction` items shall list the
  evidence kinds it settles (FR-057, FR-075).
- EN-4's manifest shall list (`probabilistic-satisfaction`, `unbounded`) with
  the evidence kind `statistical` and no other, and with the `domains`
  `population` and `integer`, the boundable domains its sampler draws over,
  so that negotiation settles a `statistical` probabilistic item whose extent
  is `unbounded` `supported` on EN-4 (FSpec FR-290-AC-6).
- EN-1's manifest shall list exactly two (kind, mode) pairs,
  (`temporal-satisfaction`, `bounded`) for an event-position item and
  (`temporal-satisfaction`, `unbounded`) for an infinite-trace item, the extent
  FSpec FR-368 classifies each as, so that negotiation settles either
  `supported` on EN-1 (FSpec FR-290-AC-6); the reachable-invariant, bounded,
  liveness and deadlock-freedom items its explicit-state search decides over
  a finite subject (FR-126); the `domains` `population` and `integer`, the
  boundable domains the subject's universes and declared ranges bound; the
  fairness kinds `weak` and `strong`, under which it decides (FR-126,
  FR-130); no evidence kinds, since it settles no
  `probabilistic-satisfaction` item; and no `dynamics` member, so it is a
  candidate for a temporal item that carries no hybrid-dynamics requirement
  and never for one that carries it (FSpec FR-193 "Candidates"). Its
  `BackendId` is its own and differs from every other engine's in
  `Engines::fsl()`.
- EN-5's manifest shall list exactly one (kind, mode) pair,
  (`probabilistic-satisfaction`, `unbounded`) with the evidence kind `exact` and
  no other, so that negotiation settles an `exact` probabilistic item
  `supported` on EN-5 (FSpec FR-290-AC-6), and with the `domains` `population` and `integer`, the boundable
  domains its product explores (FR-195, ADR-028 SP-3); no fairness kinds,
  memory models or reductions. `Engines::fsl()` holds it.
- Each engine's `BackendId` is its engine number as one lower-case token with
  no prefix: EN-1 `en-1`, EN-4 `en-4`, EN-5 `en-5`, EN-6 `en-6`, EN-7 `en-7`.
  The manifest's backend identity, the descriptor's `BackendId`, the id a
  terminal record names and the id a replay request's `backend` member
  carries are that one value (FR-288-AC-4).
- When the driver passes routed items of an FR-331 provider request to
  `fsl_analyze::provider::run`, the provider entry shall run each item on its
  routed engine through `analyze` over the `CheckedPackage` it is given and
  return one terminal record per item, in `items` order, with exactly one `ItemCounterexample` for each `refuted` record.
- The provider entry shall read the checked package and take no
  `EmittedPackage`, so it serves an item over a checked package that S4
  refuses to emit for any reason as it serves an item over one that S4 emits.
- If FR-120 admission does not admit the subject binding, then the provider
  entry shall settle every item `declined` with the admission
  failure's catalog code, cause `invalid-input` for a refusal and
  `incomplete-input` for an incomplete admission.
- If the provision holds no entry for a source label the package names, then
  the provider entry shall settle every item `declined` with cause
  `incomplete-input` and the code `missing_import`/`missing-selection`.
- When an EN-4 item settles `measured` through the provider entry, the
  provider entry shall keep in its record the sampled witnesses `analyze`
  keeps for the same item.
- The provider entry shall keep each sampled witness replayable through
  `replay_sampled_witness` over the checked subject it was given (FR-193).
- When FR-120 admission admits the subject binding, the terminal record the
  provider entry returns for an item shall equal the record `analyze`
  returns for the same item settled `Supported` on the same backend, with
  the same engines, checked package, subject binding and limits.
- If FR-120 admission does not admit the subject binding, then the
  equal-record rule shall not apply: the provider entry returns one
  `declined` record per item, while `analyze` returns
  `StageFailure::Refused` and no record.
- No FSL crate shall depend on a CG, RT or driver crate. An IR crate that
  ADR-011 §6.1 sanctions (`filament-contract-model`) is allowed.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-280-AC-1 | Each FSL engine's provider manifest is read by the FR-331 manifest reader and converted by FR-288's conversion into a `BackendDescriptor` whose advertised (kind, mode) pairs equal the claim kinds the engine settles in TC-762. | Test (TC-761) |
| FR-280-AC-2 | For each TC-762 item, that item settled `Supported` on its FSL engine as a `NegotiatedItem`, passed to `fsl_analyze::provider::run` with the `CheckedPackage`, `SubjectBinding`, `SourceProvision` and `AnalyzeLimits` of the same run, returns a terminal record, and the counterexample where there is one, equal to the ones `analyze` returns, over `Engines::fsl()`, for that item settled `Supported` on the same backend. | Test (TC-761) |
| FR-280-AC-3 | The `cargo tree` of every FSL crate lists no CG, RT or driver crate; an IR crate ADR-011 §6.1 sanctions (`filament-contract-model`) is allowed (FR-284's direction check). | Test (TC-767) |
| FR-280-AC-4 | EN-4's manifest is read by the FR-331 manifest reader and converted by FR-288's conversion into a `BackendDescriptor` that `descriptor_from_manifest` accepts, advertising exactly (`probabilistic-satisfaction`, `unbounded`) with the evidence-kind set `{statistical}` and the `domains` `{population, integer}`. A registry holding it and a descriptor advertising the same pair with `{exact}` gives a `statistical` probabilistic item with an `unbounded` extent the EN-4 `BackendId` alone, and an `exact` item the other alone. | Test (TC-761) |
| FR-280-AC-5 | `Service`, supplemented with TC-628 step 4's independent `test/mixed-workload` selection and `Both` workload while its stochastic model, `Steady` workload, claim, initial snapshot and universe remain unchanged, is passed to the provider entry as its `CheckedPackage`, with its subject binding, the `SourceProvision` of the supplemented unit's source and the item settled `Supported(en-4)` for the `2 ms` claim of ADR-024 §7.2 over `Service` (the claim of FR-193-AC-1 and FR-193-AC-5) with evidence kind `statistical`, the Okamoto method (FR-189-AC-1), seed 7 and `max_witnesses` 3. The entry returns one record, `measured` with decision `rejected`, equal to the record `analyze` returns for that item over the same checked package, binding and limits; its three sampled witnesses equal `analyze`'s and each replays `Reproduced` through `replay_sampled_witness` over `Service`'s checked subject. S4 emits the supplemented unit, including `Both` over the selected package's `model_root` and its two operation weights (FR-740-AC-9); the ordinary `Service` unit remains emittable (FR-185-AC-7). | Test (TC-761) |
| FR-280-AC-6 | AC-2's request with its items in reverse order returns their records in that reverse order, each equal to AC-2's record for the same item. The same items with a binding whose `universes` name a population the package does not declare return one `declined` record per item, cause `invalid-input`, code `invalid_runtime_input`/`wrong-role-mapping`; with a binding whose `initial` snapshot identity is absent from `snapshots`, one `declined` record per item, cause `incomplete-input`, code `unavailable_observation`/`missing-required-artifact`; in both, no engine runs. `fsl_analyze::provider::run`'s signature names no type from a driver, CG or RT crate (FR-280-AC-3's `cargo tree` check holds with the entry built). | Test (TC-761) |
| FR-280-AC-7 | EN-1's manifest is read by the FR-331 manifest reader and converted by FR-288's conversion into a `BackendDescriptor` that `descriptor_from_manifest` accepts, advertising exactly (`temporal-satisfaction`, `bounded`) and (`temporal-satisfaction`, `unbounded`) with the `domains` `{population, integer}`, the fairness kinds `{weak, strong}`, no evidence kinds and no `dynamics`, under a `BackendId` that differs from EN-4's. A registry holding it and a descriptor advertising `temporal-satisfaction` with `dynamics` `["hybrid"]` gives a temporal item that carries no `requirements` the EN-1 `BackendId` alone, and an item carrying `"requirements": ["hybrid-dynamics"]` the other alone; neither settles `ambiguous-backend`. | Test (TC-761) |
| FR-280-AC-8 | EN-5's manifest is read by the FR-331 manifest reader and converted by FR-288's conversion into a `BackendDescriptor` that `descriptor_from_manifest` accepts, advertising exactly (`probabilistic-satisfaction`, `unbounded`) with the evidence-kind set `{exact}` and the `domains` `{population, integer}`, under the `BackendId` `en-5`, which differs from `en-1` and `en-4`; `Engines::fsl()` holds an engine under `en-5`, and negotiation over a registry of `Engines::fsl()`'s descriptors settles an `exact` probabilistic item with an `unbounded` extent `Supported(en-5)`. | Test (TC-761) |
| FR-280-AC-9 | Through `fsl_analyze::provider::run` over `Engines::fsl()`, FR-281-AC-1's EN-5 item returns a `proved` record naming `en-5`; FR-281-AC-2's EN-1 item returns a `refuted` record naming `en-1` and its `ItemCounterexample`; FR-281-AC-11's EN-1 item over the model with an `Integer` field returns `unsupported` with `unsupported_projection`/`unbounded-extent`; FR-281-AC-6 (a)'s item returns `incomplete` naming `max_states`; each equals the record `analyze` returns for the same item, and none needs a test-built replay request. | Test (TC-761) |
| FR-280-AC-10 | Through `fsl_analyze::provider::run`, AC-2's items with a `SourceProvision` that omits the source the package names return one `declined` record per item, cause `incomplete-input`, code `missing_import`/`missing-selection`, and no engine runs; the same items with the provision complete return AC-2's records. | Test (TC-761) |
| FR-280-AC-12 | The native-generate lifecycle adapter's executor trait and its request, selection, artifact and settlement types are FSL-owned and name no Codegen or driver type. The driver supplies one ordered selection disposition per request item before target support is considered and polls the supplied cancellation token wherever its own admission, lowering or selection charges work. The adapter processes each selected item-target call in request order, charges one `generate.work_units` unit and polls cancellation immediately before dispatch, polls again after the executor returns and again immediately before the separate `generate.output_bytes` charge, and checks the exact returned artifact-byte total before publishing that item's artifacts. Cancellation or a denied work/output-byte charge settles the current item without artifacts; no target-directory output is committed on a stop. For `output`, the lifecycle refuses any existing file, directory or symlink without touching it, stages exact artifact bytes under their indexed paths, and atomically publishes the complete directory with no-replace semantics only after the result is ready; refusal, incomplete or cancellation removes staging and leaves no target directory. A write failure removes staging and leaves no target directory, and returns a strict `internal-failure` result with exit 30 and an `output-failure` diagnostic. The driver CLI passes the path and writes no artifact files. The lifecycle's production dependency graph has no Codegen or driver edge. | Test |

| FR-280-AC-11 | Each FSL engine's provider manifest definition is owned and located in that engine's module. The `fsl-route` module owns only registry construction and manifest conversion, with no engine manifest definitions. | Test (TC-761) |
## Dependencies

- ADR-029 LC-1, OP-1, OP-2: the operation owners and `analyze` inside
  `prove`.
- ADR-011 FB-11: the package direction.
- ADR-013 O-24: the terminal record.
- [FR-278](FR-278-parse-select-check-and-package-as-library-operations.md): `package`.
- [FR-281](FR-281-analyze-claims-with-in-process-engines.md): `analyze`.
- [FR-288](FR-288-build-the-registry-from-provider-manifests.md): the manifest conversion.
- [FR-057](FR-057-admit-shared-capability-kinds.md): the admitted kinds and the `domains` rule.
- [FR-075](FR-075-compute-candidates-from-registered-backends.md): the descriptor's evidence kinds and the candidate sets.
- [FR-185](FR-185-declare-random-parameters-workloads-and-rewards.md): probabilistic package emission and located S4 refusals of unsupported workloads.
- [FR-189](FR-189-decide-a-probabilistic-claim-by-statistical-model-checking.md): EN-4 over the checked subject.
- [FR-193](FR-193-keep-and-replay-sampled-witnesses.md): sampled-witness replay over the checked subject.
- FSpec FR-300: the `lower` and `generate` operations; FSpec FR-331: the
  provider envelope and its in-process form.

## Overlap

The driver repository owns the public operation requirements for `lower`,
`generate` and `prove`, including request/CLI behavior, FR-290 selection,
lowering and the Codegen invocation. FSL owns the reusable native-generate
lifecycle adapter described above; the driver implements its FSL executor
trait. The driver repository also owns the `Provider` trait (ADR-029 PV-3)
and its adapter over `fsl_analyze::provider::run`, including how `prove`
hands this entry the checked package when `package` refuses to emit.
CG owns the process-provider negotiation arm (ADR-029 PV-4).

## References

- QSL-393 (V1-A06): typed library APIs.
- QSL-390 (ARCH-50).
- FSpec FR-300 (STD-141): the FSpec half.
