---
id: FR-1097
org: agent-ix
title: "Define exact product rows and visitor lifetimes"
type: FR
relationships:
  - { target: ix://agent-ix/filament-spec-language/FR-101, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-120, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-1070, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-126, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-127, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-1071, type: depends_on }
---
# FR-1097: Define exact product rows and visitor lifetimes

## Description

This requirement defines the shared borrowed visitor contract for EN-1
model and product data. It permits consumers to visit exact rows without
materializing a second owned copy of each model state or product. It does not
change FR-101 exploration semantics, FR-1070 native admission, or the
existing safety, liveness, refinement, protocol, and hyperproperty routes.
An implementation SHALL keep every request outside its separately qualified
profile on the exact generic route.

The contract has four distinct objects:

* A **ModelRow** is one owner-scoped, canonical concrete model state and its
  typed state view. Its identity is the owner's canonical model key; an
  allocator address, hash, or compact numeric ID alone is not identity.
* A **ProductRow** identifies one semantic product position that refers to a
  ModelRow and carries every additional component needed by that consumer.
  Product identity is the complete typed tuple, not the ModelRow identity.
* An **EdgeRange** is the complete, ordered range of retained transitions
  whose source is a ProductRow. It preserves transition labels and duplicate
  edge occurrences.
* A **visitor** borrows these objects for one synchronous visit. It cannot
  retain a borrowed row, edge, or view after the call returns.

`ModelRow` SHALL expose its owning model/layout identity, canonical model
key, and immutable typed or packed state view. `ProductRow` SHALL expose its
canonical product ordinal, ModelRow reference, product kind, and complete
typed product identity. `EdgeRange` SHALL expose its source product ordinal,
ordered length, and indexed or sequential borrowed edge access. These are
logical fields: an implementation may store them in parallel arrays or
interned tables, provided the borrowed view resolves the same values and
does not use backing addresses as identity.

## Product identity and observation contexts

Every ProductRow SHALL contain an owner-scoped ModelRow reference and the
consumer-specific identity below when applicable:

| Consumer | Required product components |
| --- | --- |
| Safety over a bounded horizon | Property/monitor state, ordered binding identity, horizon position, and any progress or terminal-completion state that affects the next observation. |
| Property, binding, and fairness | Property-machine state, full ordered binding tuple, fairness obligations and their current satisfaction/acceptance state. |
| Refinement | Concrete and abstract state references, refinement history, alignment/mapping identity, and the ordered hidden candidate set with occurrence identity. |
| Protocol | Full protocol configuration, participant and slot identities, and the protocol-step position, including steps that do not advance the counted model horizon. |
| Hyperproperty | Ordered trace tuple, alias partition, each per-trace property state, the full joint property-machine state, quantified witness-set configuration, and the alignment/observation position. |

Implementations MAY use an interned or packed representation, but equality
SHALL be equality of the complete typed product tuple. Equal concrete states
with unequal histories, obligations, aliases, or alignments SHALL remain
different ProductRows. A ProductRow SHALL not infer omitted components from a
ModelRow key.

An **observation context** is the complete immutable set of semantic inputs
that determines raw enabled transitions for a ModelRow: the admitted owner
and subject, selected operation occurrences and their canonical order,
semantic and layout versions, bindings and aliasing that affect guards or
writes, and the enabledness-relevant protocol configuration. Product-only
components SHALL also be included when they affect raw enabledness. An
expansion MAY be shared only when both its ModelRow identity and its complete
observation context are equal. Equality of packed state bytes alone is
insufficient. A cache hit SHALL confirm full key equality after any hash
match.

## Ordered transitions and enabledness

`EdgeRange` SHALL expose the complete retained transition sequence for its
source ProductRow in canonical reference order. Each edge SHALL expose its
source product ordinal, local edge ordinal, destination ProductRow identity,
and first-parent ordinal. Its typed transition identity SHALL distinguish a
checked transition occurrence from each synthetic terminal-stutter or
stutter-closure identity. A checked occurrence identity and a label identity
SHALL each be exposed independently where present; neither may be derived
from or replace the other. Synthetic identity remains available on edges
that also carry checked occurrence or label metadata.
The source product and the EdgeRange owner SHALL remain bound for the full
visit. The range is complete before it is published; a partial prefix SHALL
not be presented as a complete range.

The range SHALL preserve every edge occurrence required by EN-1 relation,
SCC, fairness, witness, and certificate consumers. Edges with equal source
and destination but distinct labels or occurrences remain distinct. Repeated
identical occurrences retain their multiplicity and canonical local order.
The first-parent ordinal SHALL record the earliest canonical parent that
discovered the destination and SHALL not change when worker scheduling,
range partitioning, or storage compaction changes.

The visitor SHALL distinguish the ordered **raw application enumeration**
from the **enabled application set**. Raw application enumeration is the
complete ordered stream of operation/receiver/argument applications before
effective-precondition evaluation; it preserves candidate positions and each
application's typed precondition outcome. For each application, the outcome
is `True` only when its effective precondition is true, `False` when the
effective precondition is false, or `Undecided` when the effective
precondition is undefined or refused. The latter two outcomes are not members
of the precondition-enabled application set. An undecided outcome retains the exact
FR-120 finding and source identity; a false precondition records no finding.
Clause order and short-circuit behavior remain those of FR-120.

Consumers that require raw enumeration MAY observe all application attempts,
including false and undecided applications, but SHALL preserve their typed
distinction. The contract distinguishes three stages: the precondition-enabled
application set; the model-transition set whose applications have an FR-120
successor (with existing protocol-cut rules); and the retained product edges
after product-state predicates are applied. EN-1 liveness, fairness, deadlock,
and reduction logic SHALL use the model-transition set before product-state
filtering, as FR-126 requires. A false or undecided precondition is outside the
precondition-enabled set. A true precondition whose postcondition rejects its
candidate stays precondition-enabled but has no model successor and therefore
is outside the model-transition set. A model successor rejected only by a
product-state predicate remains in the model-transition set, though it
contributes no retained product edge. The existing FR-101 terminal,
deadlock, stutter, and fairness rules remain authoritative.

## Visitor and allocation contract

The versioned visitor interface SHALL provide these operations with
synchronous borrowed callbacks:

1. Visit an explicitly ordered range of ModelRows.
2. Visit an explicitly ordered range of ProductRows, resolving each row's
   ModelRow reference under its owning layout.
3. Request raw enabledness for one complete observation context.
4. Visit the complete ordered EdgeRange for one ProductRow when the selected
   consumer requires retained edges.
5. Obtain a structural property view through the FSL facade for a checked
   occurrence and ordered binding tuple.

Each operation SHALL either deliver its complete specified sequence or
return the existing typed stop/failure before publishing an incomplete
sequence as complete. A visitor MAY request typed property views through the
FSL facade. Such a view SHALL preserve the checked property occurrence,
binding order, source identity, and the facade's existing definedness and
stop behavior. Consumers SHALL NOT decode or reinterpret structural property
data through a second private parser or bypass the FSL facade.

The new visitor path SHALL not require callers to own a materialized row or
edge vector. The visitor SHALL not retain references after return, expose
mutable access to owner storage, or mutate settlement, proof, or replay state.
Any owned result that must outlive the visit SHALL be explicitly copied or
encoded through the canonical owner API within the applicable size limits.

An expansion context SHALL be shared only by consumers with identical
observation and enabledness contexts. Different property obligations may
share raw expansion only when those exact inputs match; their ProductRows,
property outcomes, and retained evidence remain separate.

Every temporary allocation SHALL use fallible reservation and the existing
request budget and cancellation rules. Construction SHALL publish a row or
EdgeRange only after the complete object and its required ordering metadata
have been allocated and validated. Allocation failure SHALL drop all
partially constructed storage and leases, preserve the original typed
failure, and expose no partial complete range.

Raw expansion storage SHALL be released immediately after the last consumer
that can observe it has finished or retained the required edge information.
The owner SHALL track active consumers explicitly; release SHALL not depend
on a guessed traversal depth or on one consumer running last. Cancellation,
visitor failure, and failed allocation SHALL release every no-longer-needed
lease through the same ownership path. Required SCC and relation edges remain
retained until their final EN-1 consumer completes.

Worker scratch SHALL be bounded, request-local, worker-local, and disjoint
from canonical row storage and settlement state. A worker MAY reuse its
scratch across visits in the same request. It SHALL not retain semantic
results across requests, change canonical ordering, or cause one request's
budget, cancellation, or proof evidence to affect another request.

## Shared runtime contracts

The following interfaces SHALL share one checked model and one publication
owner. Immutable prepared data is safe to share across workers. Each worker
owns its scratch exclusively. A borrow ends before mutation or lease release.
Construction and growth are fallible. Boundary errors have stable typed codes
and retain their source. A reader SHALL reject unknown fields, invalid tags,
out-of-range ordinals and stale ownership before interpreting a payload.

### C1. Rows and values

The evaluator owns the semantic layout. Its lower kernel owns immutable row
segments, owner-scoped indices and borrowed row and value views. The layout
SHALL validate schema, length, alignment and zero padding before access.
Fixed words use little-endian order, least significant chunk first. Presence
is independent of payload, including nested options and absent fields.
Ranks retain their checked integer offset or enumeration declaration and
variant. Binary floats retain the exact representation required by their
domain. Variable text, bytes, Exact numbers, tuples, records, sequences,
maps, sets, bags and other compounds use canonical typed values with their
declared order, arity, multiplicities and equality. Interning SHALL confirm
semantic equality on collision. Preserve membership, dynamic variant, object
identity, reference targets and closure, origin shadows and required history.
Read inline, multiword and indirect values without decoding an entire state.
Across arenas compare compatible schemas and contents, never index numbers.
The layout constructor SHALL reject unsupported domains explicitly. Encoding
fills a caller-owned buffer. Each indirect field names a checked segment,
offset and length. Its value view borrows the immutable segment for the visit.
Resolve the declared tag before consuming variant data. An absent value has
a distinct presence bit and a zero-filled reserved payload. Empty collections
and present zero values retain their own codes. Interning SHALL return an
owner-scoped compact index without a per-handle lock. The arena releases
segments only after their last borrower and retained history owner finish.
No visit requires restoration from a donor object.

### C2. Discovery

The engine kernel SHALL look up a borrowed full key before any retained copy.
One owner publishes only the contiguous ready prefix in original root and
canonical parent and edge order. New insertion atomically publishes key,
stable product ID and immutable predecessor. A repeated key returns the same
ID and leaves its predecessor unchanged. A root records its original ordinal.
A child records parent ID, action occurrence, choice, origin delta and any
inverse permutation needed for a concrete witness. Dense, sparse and spilled
stores SHALL visit in discovery order, pin spilled data only during borrowed
access, and retain history through witness selection. Failure publishes no
partial entry. Approximate fingerprint completion cannot prove closure.

### C3. Actions

A prepared action SHALL select an interpreter or an injected compiler using
checked operation identity and typed capability assessment before execution.
Expand once from a borrowed parent and full observation context. Preserve
candidate ordinal independently of committed edge order, including equal
occurrences. Each step lends canonical post-state bytes, operation, receiver,
ordered arguments and ranks, selected result, frame choice, effects and
origin delta. A sink can probe those bytes before copying or decoding.
Complete parent findings precede admission of any successor of that parent.
Bound oversized parents with ordered continuations or spill, retaining
ordinal continuity. A disabled action emits no edge. An enabled self-loop
does. Preserve undefined, refusal, findings and provider failure separately.
Enforce actual candidate and search limits. Never invent a semantic finding
from a provider fault.

### C4. Predicates

Bind every applicable clause occurrence and conforming receiver in semantic
order. A direct, compiled or interpreted predicate SHALL receive the same
binding, phase, predecessor, candidate, result, choice, observation history,
clock selection and constraint context where applicable. Preserve exact
arithmetic, comparison domains, definedness and short-circuit precedence.
True, false, undefined and refusal are distinct readings. Execution failure
escapes separately. Cache a reading only under the complete observation key.

### C5. Products

The engine kernel SHALL admit zero, one or many ordered initial and successor
positions through borrowed visitors. A position combines its concrete row
with the entire consumer component defined above. Preserve branching,
duplicate edges and all applicable bindings, residuals, horizons, fairness,
ordered copies, aliasing, alignment, hidden candidates, scheduler choices,
objective state, exact weights, rewards, zones and clock history. Specialists
own their mathematics. TL consumes its own discrete input and imports no FSL.
FR-127 owns C6 settlement and witness reconstruction.

## Compatibility and fallback

Implementations SHALL agree on values, errors, verdicts, findings, canonical
order, value-size refusals and search-bound stops. They need not reproduce
dispatch counts, resource accounting, poll locations or operational stop
points. Before admission a typed capability decline selects the exact
interpreter for the affected action or predicate. Unsupported request
semantics retain their named disposition.
After visitor admission or visitor preparation begins, the route is fixed:
the provider SHALL return the existing typed result for any semantic stop,
finding, cancellation, deadline, physical allocation failure, or operational
failure. It SHALL NOT retry or switch to generic execution after any such
failure, nor after returning a partial result. A fallback selected before
admission SHALL preserve the generic route's first witness, search-bound stops,
and proof strength. FR-1070's exclusions remain in force until the relevant
profile has separate parity evidence and explicit admission.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-1097-AC-1 | For fixtures with equal concrete ModelRows but unequal refinement histories, fairness/property obligations, hyper aliases, alignments, joint property-machine states, or quantified witness-set configurations, the visitor and materialized adapters preserve distinct ProductRow identities and produce the same canonical result as the exact generic route. | Test (TC-3319) |
| FR-1097-AC-2 | For identical complete observation and enabledness contexts, shared raw application enumeration yields the same ordered attempts, typed precondition outcomes, model-transition set, and retained product edges as independent generic expansion. False and undecided preconditions are not precondition-enabled; changing any enabledness-relevant context prevents sharing. Postcondition rejection preserves a true-precondition outcome but contributes no model transition; product-predicate rejection preserves a model transition but contributes no product edge. Fairness/deadlock consumers receive the FR-120 model-transition set before product filtering, including existing protocol-cut rules. | Test (TC-3319) |
| FR-1097-AC-3 | EdgeRange preserves canonical order, checked occurrence and label identities independently where present, typed synthetic terminal-stutter and stutter-closure identities, duplicate multiplicity, destination identities, and stable first-parent ordinals across worker schedules and compaction. | Test (TC-3319) |
| FR-1097-AC-4 | An expansion lease is released after its last visitor completes, including cancellation and visitor failure. A forced allocation failure during row or edge construction leaves no published partial range and releases every acquired lease. Interleaved requests have isolated worker scratch: cancellation or budget exhaustion in one request leaves another request's canonical result equal to its isolated run. | Test (TC-3319) |
| FR-1097-AC-5 | Structural property views go through the FSL facade and retain checked occurrence, binding order, definedness, and stop behavior. Requests known to be outside the visitor profile before admission take the exact generic fallback and preserve its result, first witness, search-bound stops, and proof strength. Cancellation, physical allocation failure, and other failures after visitor admission return their typed outcome without retrying generic execution. | Test (TC-3319) |
| FR-1097-AC-6 | The old materialized adapter and new visitor adapter agree on the canonical ordered stream, diagnostics, findings, value-size refusals and search-bound stops for every qualified fixture; a visitor borrow cannot escape its owner or mutate owner state. | Test (TC-3319) |
| FR-1097-AC-7 | Borrow inline, multiword and indirect values. Reject foreign IDs and nonzero padding. Equal semantic values in distinct compatible arenas compare equal despite different indices. | Interface inspection and Rust compile controls |
| FR-1097-AC-8 | Forced collisions keep distinct keys. Duplicate roots, reordered worker completion and spill preserve first predecessor and discovery order. A failed insertion publishes nothing. | Interface inspection and Rust compile controls |
| FR-1097-AC-9 | Interpreter and compiler can emit the same ordered borrowed duplicate occurrences and parent findings. A disabled action, a self-loop and a provider fault have distinct dispositions. | Interface inspection and Rust compile controls |
| FR-1097-AC-10 | Each predicate route accepts the full observation and distinguishes all four readings from execution failure. Changing a relevant binding or phase prevents reuse. | Interface inspection and Rust compile controls |
| FR-1097-AC-11 | Ordered branching visitors can represent every specialist product. Equal rows with unequal relevant components stay distinct. No TL production dependency points at FSL. | Rust compile controls and dependency inspection |

## Dependencies

[FR-101](./FR-101-explore-finite-models-with-canonical-order-and-the-fspec-sampler.md)
owns EN-1 order, settlement, and evidence. [FR-120](./FR-120-simulate-a-checked-package-s-state-family.md)
owns model identity and transition behavior. [FR-1070](./FR-1070-explore-finite-models-with-a-packed-native-cpu-transition-kernel.md)
owns the current finite native profile and exclusions; this requirement
does not widen them. [FR-1071](./FR-1071-preserve-en-1-safety-settlement-on-a-gpu.md)
owns the existing narrow safety qualification. The FSL facade remains the
authority for checked structural property views.
