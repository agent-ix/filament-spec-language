---
id: FR-950
title: "Build the complete provider request in analyze and transport it unchanged"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-029
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-635
    type: specifies
  - target: ix://agent-ix/filament-spec-language/FR-287
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-940
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-331
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-462
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-711
    type: depends_on
---
# FR-950: Build the complete provider request in analyze and transport it unchanged

## Description

When analyze routes items to an external provider, FSL SHALL build a complete
FSpec FR-331 `fsl_analyze::provider::ProviderRequest`. FSL SHALL pass that
request, caller cancellation and original output-admission owner to
`ExternalProvider::settle` (FR-1065). That call
happens only after every item has been built, routed and negotiated. FSL
owns routing, negotiation and the routed items (FR-635, FSpec FR-711), so it
alone knows which items a backend received and against which manifest
entry. A request built anywhere else would need a second copy of that
knowledge. The driver's `ProcessProvider` therefore only transports the
request: it holds no package and no routed item. FR-635 "How a process
provider runs an item" gives the member sources and the order of work.

`ProviderRequest` is a typed mirror of FSpec FR-331's request stage. It
serializes to exactly that wire and adds no contract of its own:

| Member | Source |
| --- | --- |
| `package` (and `dependencies`) | the `EmittedPackage` bytes of the analysed unit's own S4 emission, read through FR-940's `AdmittedPackageRead` |
| `items` | the FR-331 request items of the `RequirementItem`s that routing sent to the backend, in request order |
| `manifest` | the full registry snapshot the candidates were checked against (FSpec FR-331 request stage `manifest`); each item's `negotiate_item` `Disposition` names its descriptor within it |
| `request.deadline_ms` | the `deadline_ms` member of `ProviderOptions.provider_limits`, the FSpec FR-462 provider deadline the driver resolves from `--provider-limit` (FR-287) |

The request also holds in-process members beside the FR-331 projection:

- `transport_limits`: the other six FR-462 limits of `ProviderOptions.provider_limits`
  (`max_frame_bytes`, `max_total_bytes`, `grace_ms`, `max_stderr_bytes`,
  `max_memory_bytes`, `max_cpu_ms`), which the transport enforces on the
  plugin run and which a linked provider ignores.
- each item's checked claim target, including a `ValueTarget` when it
  checks a value or an exact owning model selection for a linked solver.
- each linked SMT item's admitted `SmtRunLimits` in request order. The
  existing FR-368 temporal limit members also project these settings where
  the wire carries a temporal item. Transport limits retain their separate
  ownership.

### The run-side entry

`run` routes items to providers too (FR-287, driver FR-006, FR-014). Its
entry is `fsl_command::command::run` over a `RunRequest` that holds the
providers (FR-961).
It runs the call the request names, routes and negotiates the call's
requirement items as analyze does, and settles the provider items through
the same seam, `fsl_analyze::provider::settle_items`, which builds each
`ProviderRequest` by the table above and then calls `ExternalProvider::settle`.
`options` is the run's `ProviderOptions` (FR-964). A call names its items'
backends through `call.requirements` (FR-960), an unnamed item is resolved by
FR-962, plain `command::run` settles the items with the linked engines alone
(FR-961), and FR-963 gives the outcome's item members. It returns the
run outcome, with each provider item's verdict as driver FR-006 and FR-014
require. `fsl run --provider-config` and `--provider-limit` call this entry.
There is no second provider path for `run`.

## Inputs

- The analysis view or admitted package of the analysed unit (FR-940).
- The routed and negotiated items of the run.
- `ProviderOptions.provider_limits`.
- The registered providers (FR-635 "One rule for every provider-routing entry").

## Outputs

One `ProviderRequest` per backend holding at least one `Supported` item,
and one provider answer per routed item, which FR-290 and FR-281 settle.

## Behavior

- When analysis has routed and negotiated every `AnalyzeItem`, FSL SHALL build
  one request per backend and call `settle` once per request.
- A linked SMT provider's temporal, refinement and two-run selections SHALL
  use the same batch as its value selections. FSL SHALL pair each provider
  index with the original checked occurrence, subject and relevant bounds.
  Temporal and refinement request items SHALL project the established
  FR-368 members. A two-run selection SHALL retain the checked clause and
  alias bindings on the native target and project only its existing FR-331
  item members. FSL SHALL settle solver evidence against the selected
  checked target under its owning requirement: FR-1065 for scalar items,
  FR-314 for applicable temporal and refinement certificates, and FR-182
  with FR-183 for HP-2 two-run checks and replay. Existing native replay
  checks counterexamples. Proofs retain their governing uncertified status
  when no applicable checker verifies them. An explicitly selected solver
  outside its declared capability or exact obligation form SHALL produce
  the named unsupported result.
- When a live answer reports alternate solver attribution, FSL SHALL admit
  it only from the first-party linked SMT provider selected for the exact
  item in its original batch. The provider SHALL associate the reported Z3
  name and version with an actual started query attempt for that item.
  The provider SHALL require that the version match both the selection and
  final probe observations for that attempt. FSL SHALL check the answer's
  batch, local index and capability
  association before preserving the attribution in the
  item's existing FSpec FR-331 `accounting.cross_check_tool`. FSL SHALL
  refuse an answer that claims this attribution without that association,
  including an answer from a process provider. Missing configuration,
  failed probes, pre-launch cancellation, or a refusal to launch SHALL
  supply no attribution when no query for that item started. A later
  caller deadline or backend expiry SHALL preserve earlier admitted
  attribution for the same item. Persisted readback follows FR-621.
- The request's package bytes SHALL be the admitted bytes (FR-940). A
  request's `package` decodes with the v2 reader to the package the run
  analysed.
- When `package` refuses to emit the checked package, an item routed to a
  process provider SHALL settle `unsupported`
  `unsupported_projection`/`unsupported-requested-capability`, as FSpec
  FR-331 "In-process providers" states, and no request SHALL be built or
  sent for it.
- `ProcessProvider` SHALL write the request it is given as the FR-462
  `request` frame body, byte-equal to the request's FR-331 serialization,
  and SHALL enforce the request's transport limits. It SHALL build, add or
  remove no request member.
- No driver code path SHALL build an FR-331 request item, read a package's
  bytes for a provider, or route an item. The earlier
  `run_configured_providers` pipeline does not exist, and no shim replaces it.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-950-AC-1 | Over FR-635-AC-1's request with a recording provider registered as a process provider, the provider's `settle` is called once, after negotiation, with a `ProviderRequest` whose `package` decodes with the v2 reader to the admitted package of the analysed unit, whose `items` hold exactly the `Even` item with its `request_index`, claim occurrence and candidate, whose `manifest` is the full registry snapshot, within which the item's `Disposition` names the provider's descriptor, and whose `request.deadline_ms` is FR-287's default 600000. | Test (TC-2660) |
| FR-950-AC-2 | The same run with `ProviderOptions.provider_limits` setting `deadline_ms` 250 and `max_frame_bytes` 1048576 gives a request whose `request.deadline_ms` is 250 and whose unserialized `transport_limits` hold `max_frame_bytes` 1048576 and FR-287's defaults for the other five; the request's FR-331 serialization, which holds no transport limit, is schema-valid against `urn:filament:backend-provider:v1` and equals the bytes the transport writes as the `request` frame body. | Test (TC-2660) |
| FR-950-AC-3 | Two items routed to one provider give one request holding both items in request order; an item that negotiates to `en-1` is in no provider request; no provider is called when no item settles `Supported` on it. | Test (TC-2660) |
| FR-950-AC-4 | Negative: an item routed to a process provider over a package that `package` refuses to emit (FR-185) settles `unsupported` `unsupported_projection`/`unsupported-requested-capability` naming the capability kind and the backend, and the provider's `settle` is never called. | Test (TC-2660) |
| FR-950-AC-5 | `fsl_command::run` over a run request whose call `Even(n)` holds a `value-validity` item named for the recording provider, with `options.provider_limits` setting `deadline_ms` 250, calls `provider::settle_items`, so the provider's `settle` receives one `ProviderRequest` built as AC-1 states with `request.deadline_ms` 250; the returned run outcome holds the call's result and the item's `proved` verdict naming the provider; the same request through `fsl_command::command::run` with no providers settles the item without calling the provider. | Test (TC-2664) |
| FR-950-AC-6 | An analyze request selecting admitted linked SMT value, temporal, refinement and two-run items dispatches one provider batch in request order. Its schema-valid FR-331 items retain checked occurrences, effective FR-368 subjects and solver limits where those members apply. The linked selections retain the exact checked targets and per-item run limits for encoders and checkers. Stale or mismatched evidence cannot settle an item as proved or refuted. A named linked SMT route refuses an unadvertised checked form with no query execution or alternative native verdict. | Test |
| FR-950-AC-7 | An eligible linked answer retains the checked Z3 version at the item's original request index when an actual same-item query attempt starts after both probes. A later caller deadline or backend expiry preserves it. Missing configuration, failed probes, an attempt that never starts and a foreign attempt supply no alternate tool. A stale batch, wrong item index, mismatched capability or process provider answer claiming the attribution refuses through FSL live provider admission. An independent item keeps its own accounting. | Test |

## Dependencies

- FR-635: the routing rule and the provider path this requirement completes.
- FR-287: `--provider-limit` and the driver's transport.
- FR-940: the admitted read-back the package bytes come from.
- FSpec FR-331, FR-462, FR-711: the request wire, its frame limits and the
  negotiation entry.
