---
id: FR-661
title: "Publish the build inventory of editions, profiles, families and features"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-029
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-110
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-111
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-288
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-287
    type: references
  - target: ix://agent-ix/filament-specification/FR-560
    type: depends_on
---
# FR-661: Publish the build inventory of editions, profiles, families and features

## Description

A user who writes a header needs the exact edition and profile spellings the
build admits, and a consumer that reads a package's required-feature set
needs the exact capability ids the build knows (FSpec FR-132-AC-3). The
`fsl-replay` crate SHALL publish that inventory as one library operation,
`fsl_replay::build_inventory(&fsl_route::Registry) -> BuildInventory`, whose
`BuildInventory::to_bytes()` is exactly FSpec FR-560's
`filament.build-inventory/v1` document and whose `to_text()` is its text
form. The driver's `version` verb writes that document (FSpec FR-560); it
lists nothing of its own. The one operation a caller of the `version` verb
reaches is `fsl_command::command::version(&VersionRequest, &Registry)`,
which takes the registry from its caller and never builds one itself.

The inventory is read from the tables the compiler itself consults, never a
second list: the edition table S1 accepts in the `language ... edition`
header (`fsl_cst::EDITIONS`), the layer table E3 resolves header profiles
against (FR-110), the complete-V1 capability family table and the closed
capability inventory (`CapabilityId::complete_inventory`, FR-111, itself
built from the family table), and the linked providers of the registry the
caller passes (FR-288). A profile or feature therefore appears in the
inventory exactly when the build admits it. `features` is the known
vocabulary: an id the build can name, not a claim that every route implements
it.

## Inputs

The registry the caller built (FR-288); it supplies the `consumers` list. The
caller passes nothing else: the application identity is not a parameter.

## Outputs

`BuildInventory`: the application identity and the five lists FSpec FR-560
names (`editions`, `profiles`, `families`, `features`, `consumers`), each in
that requirement's order.

- `application` is FSL's build identity `{"name": "filament-spec-language",
  "version": APPLICATION_VERSION}`, built once as `Application::BUILD` from
  `fsl_foundation::APPLICATION_NAME` and `APPLICATION_VERSION`. FR-1015's
  export `generator` reads the same constant, so one build names itself one
  way everywhere.
- `profiles` is ascending by identity.
- `families` is a list of `{"family", "features"}`.
- `consumers` holds only the registry's descriptors whose origin is
  `ProviderOrigin::Linked`, each as `{"backend", "capabilities"}` with
  `capabilities` the advertised `{"kind", "mode"}` pairs, ordered by backend
  identity and then by (kind, mode). A listing is a descriptor, not an
  availability claim: whether a consumer can run now is decided by the
  operation that uses it and reported in that operation's outcome.
- `InventoryList` is the closed set of the five list names with
  `InventoryList::from_wire`; `BuildInventory::select(InventoryList)` writes
  the full document's serializer restricted to one list, with `format` first.

## Behavior

- `build_inventory` SHALL list every edition S1 accepts, every
  header-selectable profile identity of the layer table with its `requires`
  edges, every complete-V1 capability family with its feature ids, every
  capability id of `CapabilityId::complete_inventory()`, and every linked
  provider of the registry with its backend identity and advertised (kind,
  mode) pairs.
- `build_inventory` SHALL read no file, environment variable or clock, and
  two calls over the same registry SHALL give equal bytes.
- A profile identity the inventory lists SHALL resolve at E3 when a unit's
  header selects it, and `build_inventory` SHALL list every identity E3 resolves as a layer.
- A descriptor whose origin is `ProviderOrigin::Process` SHALL NOT be listed:
  it exists only after a provider's `hello`, and the `version` operation reads
  no file.
- The `version` operation (`fsl_command::command::version`) SHALL list, over
  `fsl_command::linked_registry()`, exactly the registrations of that registry,
  the same set `analyze` negotiates against when FSL runs alone.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-661-AC-1 | `build_inventory` over a registry with no provider returns a document whose `features` equal `CapabilityId::complete_inventory()` in order, whose `families` group exactly those ids by family in normative order, whose `editions` hold `1-draft`, whose `profiles` are strictly ascending by identity, whose `application` is `Application::BUILD`, and whose `consumers` is `[]`. | Test (TC-1742) |
| FR-661-AC-2 | For every identity in the document's `profiles`, a `1-draft` unit whose header selects it as `profile p = "<identity>";` with its `requires` profiles resolves at E3 with no `unknown_profile` refusal; no listed identity begins with `quire.`. | Test (TC-1742) |
| FR-661-AC-3 | Two calls of `build_inventory` over the same registry give equal bytes; a registry holding one linked provider adds exactly one `consumers` entry naming its backend identity and advertised pairs and changes no other list. | Test (TC-1742) |
| FR-661-AC-4 | A registry that holds a `ProviderOrigin::Process` descriptor gives the same inventory as one without it: the descriptor is not listed. | Test (TC-1742) |
| FR-661-AC-5 | `to_text()` writes one `application` line, then for each of the five lists in document order a heading line followed by one line per entry in document order, and two calls give equal bytes. | Test (TC-1742) |
| FR-661-AC-6 | `InventoryList::from_wire` accepts exactly the five list names; any other value, as `widgets`, is refused naming the given value and the five names. | Test (TC-1742) |
| FR-661-AC-7 | `command::version` over `linked_registry()` lists in `consumers` exactly the backend identities of that registry's registrations, the registrations `analyze` negotiates against. | Test (TC-1742) |
| FR-661-AC-8 | An analyze item whose (capability kind, mode) pair no consumer of the registry advertises is settled `unsupported` by negotiation over that registry, and the inventory over the same registry lists no consumer advertising that pair. | Test (TC-1742) |
| FR-661-AC-9 | A header selecting a profile identity absent from `profiles` is refused `unknown_profile` at the header's profile locus, and the identity does not appear in the inventory. | Test (TC-1742) |

## Dependencies

- [FR-110](FR-110-resolve-header-profile-selections-at-e3.md): the layer table.
- [FR-111](FR-111-link-a-complete-v1-definition-bundle.md): the capability inventory.
- [FR-288](FR-288-build-the-registry-from-provider-manifests.md): the registry.
- FSpec FR-560: the document form and the `version` verb that writes it.
