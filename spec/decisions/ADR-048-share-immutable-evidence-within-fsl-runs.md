---
id: ADR-048
org: agent-ix
title: "Share immutable evidence within FSL runs"
type: ADR
relationships:
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-018
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-126
    type: realizes_requirement
  - target: ix://agent-ix/filament-spec-language/FR-149
    type: realizes_requirement
  - target: ix://agent-ix/filament-spec-language/FR-226
    type: realizes_requirement
  - target: ix://agent-ix/filament-spec-language/FR-338
    type: realizes_requirement
---
# ADR-048: Share proof keys and move relation edges

## Status

Proposed, 2026-12-28. The ownership rules below may land only with exact-output,
failure-order, replay, and memory evidence on the QSL-5067 proof-key and
relation-edge cases. The proposal does not change any wire or certificate
schema.

## Context

The QSL-5067 profile found large peaks where one immutable proof key is copied
into several owners and where graph edges are cloned after the last fallible
certificate step. These values are evidence for one run: their owners need
independent references or move ownership, while their contents and ordering
remain the same.

The affected contracts already define the authoritative outputs and stops:
FR-338 for automaton key bytes and FR-126/FR-149 for certificates and
refinement results. Sharing is an in-memory ownership choice. It cannot weaken
a checker, alter a canonical byte, or change a refusal into a fallback.

## Decision

### D-1. Scope and identities

Share only immutable values whose complete identity is already defined by the
existing contract. Key equality remains equality of all canonical octets or
all structural fields. A hash, product-graph index, object address, or
enumeration position is never a proof identity. Sharing is scoped to one
translation or certificate build; no cache is shared with replay or another
run.

### D-2. Automaton keys and contexts

An `AutomatonStateKey` owns its canonical octets through shared immutable
storage. Cloning a key shares those octets; imported bytes still pass the same
context and body admission checks. A safety translation creates its constant
`Carried` key on first use and reuses it for the remaining closure rows of
that translation. Context trees are shared after their bounded admission.
Context envelopes, state bodies, and canonical output bytes remain unchanged.

### D-3. Liveness product references

Within one translated product graph, memoize an automaton key for each
run-local automaton state ID so distinct model states that reach the same
automaton state reuse its admitted canonical octets. The run-local ID is only
an index into that graph's translation; it is never retained in a product
reference or certificate.

During one component-certificate build, intern a `ProductStateRef` only after
constructing its complete model key and automaton key. Reuse references for
structurally equal states across bindings; do not intern by a partial key.
Release the interning index before fairness analysis and witness extraction.
Materialize the existing closure and component certificate fields in their
existing order and representation. The optimization does not change vertex
identity, edge order, SCC membership, witness choice, or certificate bytes.

The measurement records both occurrence count and distinct structural state
count. If the graph has too few repeated states to cover index and reference
overhead, stop retaining the interning index for that graph and record the
overlap ratio.

### D-4. Refinement edges

Complete all cancellable and fallible position, identity, and liveness work
before transferring successor vectors. Once the success path has crossed that
boundary, move each ordered edge vector into the certificate; do not clone it
or run another fallible operation after the move. A failure before the
boundary leaves the graph available for the same failure or counterexample
path as before. Initial-position order and each successor order remain
unchanged.

### D-5. Evidence gate

For each QSL-5067 safety, liveness, multi-instance, monitored, bounded,
rejected, fair, Rover, and Shop proof/refutation case, report distinct keys,
retained capacities, peak live bytes at handoff, and graph overlap. Compare
pre-change and candidate proof outputs byte for byte, including the first
witness and refusal. Replay certificates and retain the existing
mutation-rejection controls. For refinement, include the producer-to-checker
acceptance case and edge-removal, wrong-post, and wrong-Taken rejection cases.

Keep an index only when the evidence shows lower peak live bytes on its named
case and all exactness and failure-order controls pass. If distinct values
dominate, stop retaining the index for that graph and report the overlap.

## Consequences

The main benefit is fewer owned copies while a run is live; the output
representations remain stable. Shared references add index and reference-count
overhead, and may not help graphs with mostly distinct states. The measurement
gate decides whether the index remains enabled for its qualified case.

## Alternatives considered

- **Change certificate wire forms to use indexes or shared references.** This
  could remove final output copies but would change FR-126/FR-149's owned
  certificate representation and its serialized evidence. Reject for this
  block.
- **Keep every cache for the whole process.** This can retain values after
  their owning search or monitor call and make distinct-heavy workloads worse.
  Reject in favor of the operation-scoped lifetimes above.
