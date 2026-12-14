---
id: FR-288
title: "Build the backend registry from provider manifests by one conversion"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-030
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/ADR-029
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-012
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-013
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-075
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-080
    type: depends_on
  - target: "ix://agent-ix/filament-specification/FR-331"
    type: depends_on
---
# FR-288: Build the backend registry from provider manifests by one conversion

## Description

The registry is the layer-R `fsl_route::Registry` value, and nothing else
registers backends (ADR-029 PV-1, FR-075, FR-080). It is built from two
sources: the compile-time providers linked into the binary, each giving its
FR-331 provider manifest, and the plugin processes the caller names, each
giving its manifest in its `hello` frame (FR-290). Layer R SHALL convert
every manifest into a `BackendDescriptor` by one conversion, whatever its
source. The registry reaches each consumer as an argument (ADR-012 §7.1).

A provider's `BackendId` is its backend identity alone, the identity
string its manifest states (ADR-013 O-19). A `proved` record names
the provider that produced it by its `BackendId` (FR-290).

`BackendId` is one type, defined in `fsl-foundation`, holding exactly that
identity. Every FSL crate that names a backend uses it: layer R's
registry and descriptors, and layer 6's replay envelopes and terminal
records. A `BackendDescriptor` holds the `BackendId` and the manifest's
advertised capabilities, and no other identity of the tool; the
manifest's `tool` member (FSpec FR-331) reaches it only through the manifest
descriptor value. A descriptor
also holds a `ProviderOrigin` (`Linked` or `Process`), a fact the host
supplies when it builds the descriptor and that no manifest member states.
A descriptor likewise holds a `ProviderParty` (`FirstParty` or `ThirdParty`),
the author of the code: `FirstParty` for an FSL engine or a provider the
producer runs as its own engine, linked or as a process, and `ThirdParty` for a
plugin (FSpec FR-305). The host's registration call states it and no manifest
member does. The origin decides transport, limits and failure handling only;
the party decides the certification of a provider's `proved` that no core
checker re-checked (FR-1052).

## Inputs

FR-331 provider manifests.

## Outputs

`BackendDescriptor` values, and the `Registry` built from them.

## Behavior

- Layer R shall convert an FR-331 provider manifest into a
  `BackendDescriptor` by one function, used for compile-time and plugin
  manifests alike.
- The conversion shall take the descriptor's `BackendId` from the
  manifest's backend identity, verbatim.
- Layer R and layer 6 shall name a backend by the one `fsl-foundation`
  `BackendId` type.
- Layer R shall give every `BackendDescriptor` a `ProviderOrigin`, `Linked` or
  `Process`, and shall hold the origin passed to `BackendDescriptor::new` or `descriptor_from_manifest`; no
  manifest input reaches it. Assigning `Linked` to a compile-time
  provider's manifest and `Process` to a plugin `hello` frame's manifest
  belongs to the driver's registry builder, which tests it (ADR-029 PV-1).
- If two registrations of one `BackendId` are made, whatever their members, origin
  included, then the registry shall withdraw both and record the
  identity once as `duplicate-backend`, keyed by the `BackendId`, whatever the order of
  registration; a registration equal in every member shall conflict as well.
- If a manifest fails the FR-331 manifest reader, then the conversion shall
  refuse it with the reader's typed cause, and the registry shall not hold
  it.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-288-AC-1 | Two descriptors built from one manifest's fields with different origins are equal in every member except origin. | Test (TC-772) |
| FR-288-AC-2 | A descriptor's `BackendId` equals the manifest's backend identity, verbatim; changing any one other member of the manifest (an advertised kind, a domain, an option, a bound) changes the descriptor's advertised capabilities and leaves its `BackendId` unchanged. | Test (TC-772) |
| FR-288-AC-3 | A manifest missing its advertised kinds is refused with the FR-331 reader's cause, and a registry built from it and one valid manifest holds only the valid one. | Test (TC-772) |
| FR-288-AC-4 | For an item routed to a provider and settled with a replayed counterexample, the `BackendId` the registry's descriptor holds, the one the replay envelope records and the one the terminal record names are equal values. | Test (TC-772) |
| FR-288-AC-5 | A descriptor holds the origin passed to `BackendDescriptor::new` or `descriptor_from_manifest`, whichever of `Linked` or `Process` it is, and the `BackendId` is the same for both; no manifest input reaches the origin. | Test (TC-772) |
| FR-288-AC-6 | Registering `Linked` and `Process` descriptors of one `BackendId`, in either order, withdraws both and records the identity once as `duplicate-backend`, keyed by the `BackendId`; a registration equal in every member, origin included, is refused the same way. | Test (TC-772) |

| FR-288-AC-7 | A descriptor holds the `ProviderParty` passed to `BackendDescriptor::new` or to any of the `descriptor_from_manifest` constructors, whichever of `FirstParty` or `ThirdParty` it is; no manifest input reaches it, and two descriptors built from one manifest that differ only in party are equal in every other member. | Test (TC-772) |

FR-288-AC-4 withdrawn clause: two manifests differing only in `tool.version` giving different manifests, retired because the descriptor holds no manifest copy.

## Dependencies

- ADR-029 PV-1: registration.
- ADR-012 §7.1: the registry as an argument.
- ADR-013 O-19: `BackendId`, the backend identity alone.
- [FR-075](FR-075-compute-candidates-from-registered-backends.md), [FR-080](FR-080-registry-evidence-and-gates.md): the registry.
- FSpec FR-331: the provider manifest.

## Overlap

The driver repository owns the `Provider` trait through which compile-time
providers give their manifests (ADR-029 PV-3).

## References

- QSL-393 (V1-A06): provider negotiation.
- FSpec FR-305, FR-462 (STD-141): the FSpec half.
- `fsl-foundation` holds the one `BackendId`, with no `fsl_route::BackendId`
  or `fsl_replay::identity::Backend`. `BackendDescriptor` already
  carries no tool identity.
