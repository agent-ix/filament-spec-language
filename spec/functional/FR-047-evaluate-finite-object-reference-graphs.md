---
id: FR-047
title: "Evaluate finite typed object-reference graphs"
type: FR
relationships:
  - { target: ix://agent-ix/filament-spec-language/US-002, type: implements }
  - { target: ix://agent-ix/filament-spec-language/US-003, type: implements }
  - { target: ix://agent-ix/filament-spec-language/FR-036, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-040, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-027, type: references }
  - { target: ix://agent-ix/filament-spec-language/FR-049, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-056, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/NFR-009, type: depends_on }
  - { target: ix://agent-ix/filament-specification/FR-038, type: depends_on }
  - { target: ix://agent-ix/filament-specification/FR-039, type: depends_on }
  - { target: ix://agent-ix/filament-specification/FR-043, type: depends_on }
  - { target: ix://agent-ix/filament-specification/FR-044, type: depends_on }
  - { target: ix://agent-ix/filament-specification/FR-045, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/ADR-009, type: references }
---
# FR-047: Evaluate finite typed object-reference graphs

## Description

When the selected graph profile supplies a complete finite typed environment,
the language pipeline SHALL preserve and evaluate exact object identity,
dereference and positive-length reachability without ambient lookup.

This requirement retrospectively scopes roadmap L4 under compiler
[#37](https://github.com/agent-ix/filament-spec-language/issues/37). It adopts the
finite-graph extension in the immutable composed-v1 baseline without changing
the historical ConfigVersion profile or inventing finite bounds for that model.

## Inputs

An admitted compiled value graph; exact domain-package model declarations
([FR-056](FR-056-admit-domain-package-model-declarations.md)), universe,
object-type, reference field and observation selections; immutable current, invocation-pre or
invocation-post anchors; a finite object arena keyed by the complete storage
identity `(observation occurrence, model, universe, object type, object
identifier)` and preserving reference occurrence order; explicit membership
and closure authority; and caller-configured finite evaluation limits admitted by
[FR-049](FR-049-admit-composed-evaluation-inputs.md).

The observation occurrence is the exact semantic anchor, snapshot identity,
optional window identity and record identity supplied by F under the selected
observation contract. Those identities remain opaque observation identities; they
are not compiled-protocol `ArtifactRef` values and do not reuse
any compiled-artifact reference.

An object identifier string, payload field, trace identifier, same-shaped model
or successful static type check is not a graph environment. The admitted domain
package declares object types, references, relationships and populations; F
supplies concrete object, relationship, population, snapshot and closure
inputs.

## Outputs

Exact typed identity or Boolean results with the selected observation, or a
typed incomplete, refused or resource-exhausted outcome with deterministic work
usage. Reachability returns no path witness. No failed traversal exposes a
partial Boolean or substitutes `false` for inability to decide. What a future
path witness would carry, if one is ever admitted, is an open question held by
[ADR-009](../decisions/ADR-009-graph-path-witness-content.md); this
requirement admits none today.

## Behavior

The compiler SHALL emit graph operations with their original value handles,
model/universe/object type, resolved edge field, source locus and observation
anchor.

The graph input validator SHALL reject duplicate complete storage identities.
It SHALL permit the same model/universe/object-type/object-identifier tuple
under distinct pre, post or current anchors, snapshots, windows or record
occurrences as separate storage entries.

If the selected membership and closure authorities declare the snapshot domain
complete, then the graph input validator SHALL refuse a reference whose exact
full-storage-key target is absent from that domain.

If required membership or closure authority is unavailable, then the graph
input validator SHALL return incomplete input without interpreting the supplied
subset as closed or classifying an absent offered target as dangling. A known
foreign model, universe, object type, reference field or observation remains a
typed refusal even when completeness is unavailable.

The evaluator SHALL resolve `deref` only through the reference's exact selected
model, universe, object type, identity and complete observation occurrence.

The evaluator SHALL compare object/reference identity by exact model, universe,
stable object type and object identifier. It SHALL project away only the
complete observation occurrence for an explicitly admitted cross-observation
identity comparison; field reads, dereference and traversal retain the complete
storage identity.

The evaluator SHALL require both endpoints of `reaches(a,b,edge)` to share the
selected model, universe, object type and snapshot.

The evaluator SHALL accept only an edge resolved on that type as `Ref(T)`,
`Option(Ref(T))` or ordered `Seq(Ref(T),N)` for this graph profile.

The evaluator SHALL interpret reachability as a path of one or more edges.

The evaluator SHALL perform deterministic depth-first search in supplied edge-
occurrence order and test each discovered endpoint before suppressing repeated
expansion.

The evaluator SHALL expand each complete object storage identity at most once
per reachability request while preserving and charging repeated edge
occurrences as input.

The evaluator SHALL return true for a self-loop or cycle that reaches its start
again. It SHALL return false only after deterministic traversal finds no target
in the selected declared-complete snapshot domain; an isolated start in such a
domain is false.

The evaluator SHALL use the caller's `filament.value.accounting/v1` meter and the
charge-before-work depth-first-search rules in
[NFR-009](../non-functional/NFR-009-bound-composed-evaluation.md), over an
explicit stack of entered storage keys rather than native recursion. Graph
expansion charges `accounting.value_occurrences`, each graph edge inspection
charges `accounting.work_units`, and the Boolean result uses
`accounting.result_units`, with settings and defaults owned by FR-255 and FSpec
FR-323. Endpoint testing is included in the edge charge; there is no separate
graph-comparison counter. If the next charge exceeds the caller's limit,
evaluation SHALL return the owning typed incomplete/resource-limit result
without a Boolean value.

The evaluator SHALL start a retry with fresh work accounting over the unchanged
admitted package and immutable graph input.

The pipeline SHALL preserve historical definitions and the original
ConfigVersion source/model identities without adding a guessed integer maximum,
parent relationship or graph authority.

Mutable graph execution, shortest-path selection, canonical path witnesses,
untyped heterogeneous traversal, network lookup, scalar-ID navigation and graph
repair remain outside this scope. Protocol relationships remain first-class
relationship declarations from the domain package; they do not become fields
merely to reuse `reaches`.

### Successor reference traversal checkpoints

Under `filament.value.accounting/v2`, the evaluator SHALL grant each
reached dereference, lookup, navigation hop and population occurrence in
checked traversal order. Reachability SHALL charge the first expansion of
each reached full storage identity and each examined adjacency in authored
order. An examined duplicate adjacency still pays. A reached identity
already scheduled or expanded is not expanded again. Before consuming
adjacency, the evaluator SHALL use shape information from funded input
admission or admit validation work under the selected policy's bounded
preparation schedule (FR-046 and FR-255). A first-edge denial or completion
does not fund a scan of the unvisited sequence. Reachability remains
positive-length. Admitting a growth allocation, a checked semantic size
or a retained result uses the respective capacity, size or retention gate
before its effect. A physical lookup cache may skip work only if it can
replay the reference events through the first denial or cancellation.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-047-AC-1 | **RETIRED in M-6d.** The former explicit anchor/snapshot/window/record identity chain is replaced by the admitted complete observation occurrence plus model/universe/type/object identity. TC-129's axis-mutation cases and same-object pre/post rows are the named spine successor; AC-2 and AC-3 retain those identity behaviors. | Test |
| FR-047-AC-2 | A duplicate full storage key and a dangling target in a declared-complete domain refuse, while the same logical object at distinct pre/post anchors is admitted. Foreign models/universes, wrong object/reference types, wrong edge owners and incompatible endpoint observations refuse; missing membership or closure is incomplete and cannot turn an absent offered target into a dangling or empty-graph judgment. | Test (TC-129, TC-131) |
| FR-047-AC-3 | Dereference reads only the exact qualified environment and retains pre/post observation identity across the returned object. | Test (TC-129) |
| FR-047-AC-4 | Reachability is positive-length: an isolated `a` does not reach itself, while `a→a` and `a→b→a` do; a direct or longer path to another target succeeds. | Test (TC-130) |
| FR-047-AC-5 | Deterministic depth-first search expands each full storage identity at most once, visits sibling edges in authored occurrence order and charges duplicate edges independently without changing Boolean reachability. | Test (TC-130) |
| FR-047-AC-6 | In the field-edge form `reaches(a, b, field)`, an absent optional slot and an empty edge sequence have no outgoing edge, and a sequence edge has one edge per element in order; only `Ref(T)`, `Option(Ref(T))` and ordered `Seq(Ref(T),N)` edges are admitted by this profile, and a set, bag, optional sequence or scalar edge refuses `ill_typed`/`operator-ineligible` at the `reaches`. | Test (TC-130) |
| FR-047-AC-7 | Zero, exact, one-step-insufficient and above-default requests under `filament.value.accounting/v1` exercise `accounting.value_occurrences` for graph expansion, `accounting.work_units` for edge inspection and `accounting.result_units` for the result, using FR-255's settings; they distinguish completed true/false results from the owning typed resource-limit outcome, and a sufficient retry starts fresh and returns the same Boolean with deterministic usage. | Test (TC-131) |
| FR-047-AC-8 | On the checked route, the ConfigVersion fixtures keep their original source and model identities, with no finite numeric maximum, replacement parent relation or graph selection added, and give the `parent` member no graph semantics: an update that keeps the child's `parent` evaluates true; an update that rewrites it is refused at admission with `frame_violation`, because the frame forbids the write; a `parent` naming no row is refused at admission with `dangling_reference`. Each refusal reports the stage `Admit` and the catalog code, gives no Boolean and is not an evaluation outcome. | Test (TC-131) |
| FR-047-AC-9 | With v2, a cyclic graph with repeated adjacencies checks each distinct reached expansion once and the reached adjacencies in checked order. Warm and cold runs under the same short allowance agree on the denied event and locus, with no partial result. | Test |

## Dependencies

[FR-036](FR-036-link-composed-native-packages.md) owns exact namespace and model
binding, [FR-040](FR-040-check-composed-values.md) owns static
type/definedness admission, and [FR-027](FR-027-export-compiled-native-package.md)
emits the checked-package/v2 artifact that carries the admitted model graph.
The graph evaluator depends on that package and the FR-056 domain declaration
identity, not on the retired native protocol-artifact path. [FR-049](FR-049-admit-composed-evaluation-inputs.md) owns
the immutable storage/input admission boundary and
[NFR-009](../non-functional/NFR-009-bound-composed-evaluation.md) owns the
versioned work identity, default limits and charge order. The immutable standard's
FR-043 supplies the selected graph meaning. Concrete object membership and
closure are independently supplied runtime inputs. This retrospective cycle under
[#66](https://github.com/agent-ix/filament-spec-language/issues/66) records that
earlier graph code and tests preceded this compiler-owned requirement.
[ADR-009](../decisions/ADR-009-graph-path-witness-content.md) holds, for
owner ruling, the open question of what a graph path witness carries; it does
not admit a witness and does not change this requirement's current scope.
